From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.NOIP.y2023.P9870 Require Import p9870_c_program.
From SimpleC.EE.LLM_bench.NOIP.y2023.P9870 Require Import p9870_c_program_spec.
Import p9870_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2023.P9870.p9870_lib.
Local Open Scope sac_scope.

(*----- Function extreme_position -----*)

Definition extreme_position_safety_wit_1 :=
forall (data: (@list Z)) (values: Z) (length: Z) (direction: Z)  (PreH1 : (1 <= length)) (PreH2 : (length <= 500000)) (PreH3 : ((direction * direction ) = 1)) (PreH4 : forall (index : Z), (((0 <= index) /\ (index < length)) -> ((0 <= ((@Znth Z) (index) (data) (0))) /\ (((@Znth Z) (index) (data) (0)) < 1000000000)))),
  ((( &( "selected" ) )) # Int  |->_)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "direction" ) )) # Int  |-> direction)
  **  (IntArray.full values length data )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition extreme_position_safety_wit_2 :=
forall (data: (@list Z)) (values: Z) (length: Z) (direction: Z)  (PreH1 : (1 <= length)) (PreH2 : (length <= 500000)) (PreH3 : ((direction * direction ) = 1)) (PreH4 : forall (index : Z), (((0 <= index) /\ (index < length)) -> ((0 <= ((@Znth Z) (index) (data) (0))) /\ (((@Znth Z) (index) (data) (0)) < 1000000000)))),
  ((( &( "index" ) )) # Int  |->_)
  **  ((( &( "selected" ) )) # Int  |-> 0)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "direction" ) )) # Int  |-> direction)
  **  (IntArray.full values length data )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition extreme_position_safety_wit_3 :=
(
forall (data: (@list Z)) (values: Z) (length: Z) (direction: Z) (index: Z) (selected: Z)  (PreH1 : (index < length)) (PreH2 : (1 <= index)) (PreH3 : (index <= length)) (PreH4 : (length <= 500000)) (PreH5 : (0 <= selected)) (PreH6 : (selected < index)) (PreH7 : ((direction * direction ) = 1)) (PreH8 : forall (index_2 : Z), (((0 <= index_2) /\ (index_2 < length)) -> ((0 <= ((@Znth Z) (index_2) (data) (0))) /\ (((@Znth Z) (index_2) (data) (0)) < 1000000000)))) (PreH9 : (DirectedExtremum data index direction selected )),
  (IntArray.full values length data )
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "direction" ) )) # Int  |-> direction)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "selected" ) )) # Int  |-> selected)
|--
  “ ((direction * ((Znth index data 0) - (Znth selected data 0) ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (direction * ((Znth index data 0) - (Znth selected data 0) ) )) ”
) \/
(
forall (data: (@list Z)) (values: Z) (length: Z) (direction: Z) (index: Z) (selected: Z)  (PreH1 : (index < length)) (PreH2 : (1 <= index)) (PreH3 : (index <= length)) (PreH4 : (length <= 500000)) (PreH5 : (0 <= selected)) (PreH6 : (selected < index)) (PreH7 : ((direction * direction ) = 1)) (PreH8 : forall (index_2 : Z), (((0 <= index_2) /\ (index_2 < length)) -> ((0 <= ((@Znth Z) (index_2) (data) (0))) /\ (((@Znth Z) (index_2) (data) (0)) < 1000000000)))) (PreH9 : (DirectedExtremum data index direction selected )),
  (IntArray.full values length data )
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "direction" ) )) # Int  |-> direction)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "selected" ) )) # Int  |-> selected)
|--
  “ ((direction * ((Znth index data 0) - (Znth selected data 0) ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (direction * ((Znth index data 0) - (Znth selected data 0) ) )) ”
).

Definition extreme_position_safety_wit_3_split_goal_1 :=
forall (data: (@list Z)) (values: Z) (length: Z) (direction: Z) (index: Z) (selected: Z)  (PreH1 : (index < length)) (PreH2 : (1 <= index)) (PreH3 : (index <= length)) (PreH4 : (length <= 500000)) (PreH5 : (0 <= selected)) (PreH6 : (selected < index)) (PreH7 : ((direction * direction ) = 1)) (PreH8 : forall (index_2 : Z), (((0 <= index_2) /\ (index_2 < length)) -> ((0 <= ((@Znth Z) (index_2) (data) (0))) /\ (((@Znth Z) (index_2) (data) (0)) < 1000000000)))) (PreH9 : (DirectedExtremum data index direction selected )),
  (IntArray.full values length data )
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "direction" ) )) # Int  |-> direction)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "selected" ) )) # Int  |-> selected)
|--
  “ ((direction * ((Znth index data 0) - (Znth selected data 0) ) ) <= INT_MAX) ”
.

Definition extreme_position_safety_wit_3_split_goal_2 :=
forall (data: (@list Z)) (values: Z) (length: Z) (direction: Z) (index: Z) (selected: Z)  (PreH1 : (index < length)) (PreH2 : (1 <= index)) (PreH3 : (index <= length)) (PreH4 : (length <= 500000)) (PreH5 : (0 <= selected)) (PreH6 : (selected < index)) (PreH7 : ((direction * direction ) = 1)) (PreH8 : forall (index_2 : Z), (((0 <= index_2) /\ (index_2 < length)) -> ((0 <= ((@Znth Z) (index_2) (data) (0))) /\ (((@Znth Z) (index_2) (data) (0)) < 1000000000)))) (PreH9 : (DirectedExtremum data index direction selected )),
  (IntArray.full values length data )
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "direction" ) )) # Int  |-> direction)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "selected" ) )) # Int  |-> selected)
|--
  “ ((INT_MIN) <= (direction * ((Znth index data 0) - (Znth selected data 0) ) )) ”
.

Definition extreme_position_safety_wit_4 :=
(
forall (data: (@list Z)) (values: Z) (length: Z) (direction: Z) (index: Z) (selected: Z)  (PreH1 : (index < length)) (PreH2 : (1 <= index)) (PreH3 : (index <= length)) (PreH4 : (length <= 500000)) (PreH5 : (0 <= selected)) (PreH6 : (selected < index)) (PreH7 : ((direction * direction ) = 1)) (PreH8 : forall (index_2 : Z), (((0 <= index_2) /\ (index_2 < length)) -> ((0 <= ((@Znth Z) (index_2) (data) (0))) /\ (((@Znth Z) (index_2) (data) (0)) < 1000000000)))) (PreH9 : (DirectedExtremum data index direction selected )),
  (IntArray.full values length data )
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "direction" ) )) # Int  |-> direction)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "selected" ) )) # Int  |-> selected)
|--
  “ (((Znth index data 0) - (Znth selected data 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth index data 0) - (Znth selected data 0) )) ”
) \/
(
forall (data: (@list Z)) (values: Z) (length: Z) (direction: Z) (index: Z) (selected: Z)  (PreH1 : (index < length)) (PreH2 : (1 <= index)) (PreH3 : (index <= length)) (PreH4 : (length <= 500000)) (PreH5 : (0 <= selected)) (PreH6 : (selected < index)) (PreH7 : ((direction * direction ) = 1)) (PreH8 : forall (index_2 : Z), (((0 <= index_2) /\ (index_2 < length)) -> ((0 <= ((@Znth Z) (index_2) (data) (0))) /\ (((@Znth Z) (index_2) (data) (0)) < 1000000000)))) (PreH9 : (DirectedExtremum data index direction selected )),
  (IntArray.full values length data )
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "direction" ) )) # Int  |-> direction)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "selected" ) )) # Int  |-> selected)
|--
  “ (((Znth index data 0) - (Znth selected data 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth index data 0) - (Znth selected data 0) )) ”
).

Definition extreme_position_safety_wit_4_split_goal_1 :=
forall (data: (@list Z)) (values: Z) (length: Z) (direction: Z) (index: Z) (selected: Z)  (PreH1 : (index < length)) (PreH2 : (1 <= index)) (PreH3 : (index <= length)) (PreH4 : (length <= 500000)) (PreH5 : (0 <= selected)) (PreH6 : (selected < index)) (PreH7 : ((direction * direction ) = 1)) (PreH8 : forall (index_2 : Z), (((0 <= index_2) /\ (index_2 < length)) -> ((0 <= ((@Znth Z) (index_2) (data) (0))) /\ (((@Znth Z) (index_2) (data) (0)) < 1000000000)))) (PreH9 : (DirectedExtremum data index direction selected )),
  (IntArray.full values length data )
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "direction" ) )) # Int  |-> direction)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "selected" ) )) # Int  |-> selected)
|--
  “ (((Znth index data 0) - (Znth selected data 0) ) <= INT_MAX) ”
.

Definition extreme_position_safety_wit_4_split_goal_2 :=
forall (data: (@list Z)) (values: Z) (length: Z) (direction: Z) (index: Z) (selected: Z)  (PreH1 : (index < length)) (PreH2 : (1 <= index)) (PreH3 : (index <= length)) (PreH4 : (length <= 500000)) (PreH5 : (0 <= selected)) (PreH6 : (selected < index)) (PreH7 : ((direction * direction ) = 1)) (PreH8 : forall (index_2 : Z), (((0 <= index_2) /\ (index_2 < length)) -> ((0 <= ((@Znth Z) (index_2) (data) (0))) /\ (((@Znth Z) (index_2) (data) (0)) < 1000000000)))) (PreH9 : (DirectedExtremum data index direction selected )),
  (IntArray.full values length data )
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "direction" ) )) # Int  |-> direction)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "selected" ) )) # Int  |-> selected)
|--
  “ ((INT_MIN) <= ((Znth index data 0) - (Znth selected data 0) )) ”
.

Definition extreme_position_safety_wit_5 :=
forall (data: (@list Z)) (values: Z) (length: Z) (direction: Z) (index: Z) (selected: Z)  (PreH1 : (index < length)) (PreH2 : (1 <= index)) (PreH3 : (index <= length)) (PreH4 : (length <= 500000)) (PreH5 : (0 <= selected)) (PreH6 : (selected < index)) (PreH7 : ((direction * direction ) = 1)) (PreH8 : forall (index_2 : Z), (((0 <= index_2) /\ (index_2 < length)) -> ((0 <= ((@Znth Z) (index_2) (data) (0))) /\ (((@Znth Z) (index_2) (data) (0)) < 1000000000)))) (PreH9 : (DirectedExtremum data index direction selected )),
  (IntArray.full values length data )
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "direction" ) )) # Int  |-> direction)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "selected" ) )) # Int  |-> selected)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition extreme_position_safety_wit_6 :=
forall (data: (@list Z)) (values: Z) (length: Z) (direction: Z) (index: Z) (selected: Z)  (PreH1 : ((direction * ((Znth index data 0) - (Znth selected data 0) ) ) > 0)) (PreH2 : (index < length)) (PreH3 : (1 <= index)) (PreH4 : (index <= length)) (PreH5 : (length <= 500000)) (PreH6 : (0 <= selected)) (PreH7 : (selected < index)) (PreH8 : ((direction * direction ) = 1)) (PreH9 : forall (index_2 : Z), (((0 <= index_2) /\ (index_2 < length)) -> ((0 <= ((@Znth Z) (index_2) (data) (0))) /\ (((@Znth Z) (index_2) (data) (0)) < 1000000000)))) (PreH10 : (DirectedExtremum data index direction selected )),
  (IntArray.full values length data )
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "direction" ) )) # Int  |-> direction)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "selected" ) )) # Int  |-> index)
|--
  “ ((index + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (index + 1 )) ”
.

Definition extreme_position_safety_wit_7 :=
forall (data: (@list Z)) (values: Z) (length: Z) (direction: Z) (index: Z) (selected: Z)  (PreH1 : ((direction * ((Znth index data 0) - (Znth selected data 0) ) ) > 0)) (PreH2 : (index < length)) (PreH3 : (1 <= index)) (PreH4 : (index <= length)) (PreH5 : (length <= 500000)) (PreH6 : (0 <= selected)) (PreH7 : (selected < index)) (PreH8 : ((direction * direction ) = 1)) (PreH9 : forall (index_2 : Z), (((0 <= index_2) /\ (index_2 < length)) -> ((0 <= ((@Znth Z) (index_2) (data) (0))) /\ (((@Znth Z) (index_2) (data) (0)) < 1000000000)))) (PreH10 : (DirectedExtremum data index direction selected )),
  (IntArray.full values length data )
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "direction" ) )) # Int  |-> direction)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "selected" ) )) # Int  |-> index)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition extreme_position_safety_wit_8 :=
forall (data: (@list Z)) (values: Z) (length: Z) (direction: Z) (index: Z) (selected: Z)  (PreH1 : ((direction * ((Znth index data 0) - (Znth selected data 0) ) ) <= 0)) (PreH2 : (index < length)) (PreH3 : (1 <= index)) (PreH4 : (index <= length)) (PreH5 : (length <= 500000)) (PreH6 : (0 <= selected)) (PreH7 : (selected < index)) (PreH8 : ((direction * direction ) = 1)) (PreH9 : forall (index_2 : Z), (((0 <= index_2) /\ (index_2 < length)) -> ((0 <= ((@Znth Z) (index_2) (data) (0))) /\ (((@Znth Z) (index_2) (data) (0)) < 1000000000)))) (PreH10 : (DirectedExtremum data index direction selected )),
  (IntArray.full values length data )
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "direction" ) )) # Int  |-> direction)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "selected" ) )) # Int  |-> selected)
|--
  “ ((index + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (index + 1 )) ”
.

Definition extreme_position_safety_wit_9 :=
forall (data: (@list Z)) (values: Z) (length: Z) (direction: Z) (index: Z) (selected: Z)  (PreH1 : ((direction * ((Znth index data 0) - (Znth selected data 0) ) ) <= 0)) (PreH2 : (index < length)) (PreH3 : (1 <= index)) (PreH4 : (index <= length)) (PreH5 : (length <= 500000)) (PreH6 : (0 <= selected)) (PreH7 : (selected < index)) (PreH8 : ((direction * direction ) = 1)) (PreH9 : forall (index_2 : Z), (((0 <= index_2) /\ (index_2 < length)) -> ((0 <= ((@Znth Z) (index_2) (data) (0))) /\ (((@Znth Z) (index_2) (data) (0)) < 1000000000)))) (PreH10 : (DirectedExtremum data index direction selected )),
  (IntArray.full values length data )
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "direction" ) )) # Int  |-> direction)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "selected" ) )) # Int  |-> selected)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition extreme_position_entail_wit_1 :=
(
forall (data: (@list Z)) (values: Z) (length: Z) (direction: Z)  (PreH1 : (1 <= length)) (PreH2 : (length <= 500000)) (PreH3 : ((direction * direction ) = 1)) (PreH4 : forall (index : Z), (((0 <= index) /\ (index < length)) -> ((0 <= ((@Znth Z) (index) (data) (0))) /\ (((@Znth Z) (index) (data) (0)) < 1000000000)))),
  (IntArray.full values length data )
|--
  “ (1 <= 1) ”
  &&  “ (1 <= length) ”
  &&  “ (length <= 500000) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 < 1) ”
  &&  “ ((direction * direction ) = 1) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < length)) -> ((0 <= ((@Znth Z) (index) (data) (0))) /\ (((@Znth Z) (index) (data) (0)) < 1000000000))) ”
  &&  “ (DirectedExtremum data 1 direction 0 ) ”
  &&  (IntArray.full values length data )
) \/
(
forall (data: (@list Z)) (length: Z) (direction: Z)  (PreH1 : (1 <= length)) (PreH2 : (length <= 500000)) (PreH3 : ((direction * direction ) = 1)) (PreH4 : forall (index : Z), (((0 <= index) /\ (index < length)) -> ((0 <= ((@Znth Z) (index) (data) (0))) /\ (((@Znth Z) (index) (data) (0)) < 1000000000)))),
  TT && emp 
|--
  “ (DirectedExtremum data 1 direction 0 ) ”
  &&  emp
).

Definition extreme_position_entail_wit_1_split_goal_1 :=
forall (data: (@list Z)) (length: Z) (direction: Z)  (PreH1 : (1 <= length)) (PreH2 : (length <= 500000)) (PreH3 : ((direction * direction ) = 1)) (PreH4 : forall (index : Z), (((0 <= index) /\ (index < length)) -> ((0 <= ((@Znth Z) (index) (data) (0))) /\ (((@Znth Z) (index) (data) (0)) < 1000000000)))),
  (DirectedExtremum data 1 direction 0 )
.

Definition extreme_position_entail_wit_2_1 :=
(
forall (data: (@list Z)) (values: Z) (length: Z) (direction: Z) (index: Z) (selected: Z)  (PreH1 : ((direction * ((Znth index data 0) - (Znth selected data 0) ) ) > 0)) (PreH2 : (index < length)) (PreH3 : (1 <= index)) (PreH4 : (index <= length)) (PreH5 : (length <= 500000)) (PreH6 : (0 <= selected)) (PreH7 : (selected < index)) (PreH8 : ((direction * direction ) = 1)) (PreH9 : forall (index_2 : Z), (((0 <= index_2) /\ (index_2 < length)) -> ((0 <= ((@Znth Z) (index_2) (data) (0))) /\ (((@Znth Z) (index_2) (data) (0)) < 1000000000)))) (PreH10 : (DirectedExtremum data index direction selected )),
  (IntArray.full values length data )
|--
  “ (1 <= (index + 1 )) ”
  &&  “ ((index + 1 ) <= length) ”
  &&  “ (length <= 500000) ”
  &&  “ (0 <= index) ”
  &&  “ (index < (index + 1 )) ”
  &&  “ ((direction * direction ) = 1) ”
  &&  “ forall (index_2 : Z), (((0 <= index_2) /\ (index_2 < length)) -> ((0 <= ((@Znth Z) (index_2) (data) (0))) /\ (((@Znth Z) (index_2) (data) (0)) < 1000000000))) ”
  &&  “ (DirectedExtremum data (index + 1 ) direction index ) ”
  &&  (IntArray.full values length data )
) \/
(
forall (data: (@list Z)) (length: Z) (direction: Z) (index: Z) (selected: Z)  (PreH1 : ((direction * ((Znth index data 0) - (Znth selected data 0) ) ) > 0)) (PreH2 : (index < length)) (PreH3 : (1 <= index)) (PreH4 : (index <= length)) (PreH5 : (length <= 500000)) (PreH6 : (0 <= selected)) (PreH7 : (selected < index)) (PreH8 : ((direction * direction ) = 1)) (PreH9 : forall (index_2 : Z), (((0 <= index_2) /\ (index_2 < length)) -> ((0 <= ((@Znth Z) (index_2) (data) (0))) /\ (((@Znth Z) (index_2) (data) (0)) < 1000000000)))) (PreH10 : (DirectedExtremum data index direction selected )),
  TT && emp 
|--
  “ (DirectedExtremum data (index + 1 ) direction index ) ”
  &&  emp
).

Definition extreme_position_entail_wit_2_1_split_goal_1 :=
forall (data: (@list Z)) (length: Z) (direction: Z) (index: Z) (selected: Z)  (PreH1 : ((direction * ((Znth index data 0) - (Znth selected data 0) ) ) > 0)) (PreH2 : (index < length)) (PreH3 : (1 <= index)) (PreH4 : (index <= length)) (PreH5 : (length <= 500000)) (PreH6 : (0 <= selected)) (PreH7 : (selected < index)) (PreH8 : ((direction * direction ) = 1)) (PreH9 : forall (index_2 : Z), (((0 <= index_2) /\ (index_2 < length)) -> ((0 <= ((@Znth Z) (index_2) (data) (0))) /\ (((@Znth Z) (index_2) (data) (0)) < 1000000000)))) (PreH10 : (DirectedExtremum data index direction selected )),
  (DirectedExtremum data (index + 1 ) direction index )
.

Definition extreme_position_entail_wit_2_2 :=
(
forall (data: (@list Z)) (values: Z) (length: Z) (direction: Z) (index: Z) (selected: Z)  (PreH1 : ((direction * ((Znth index data 0) - (Znth selected data 0) ) ) <= 0)) (PreH2 : (index < length)) (PreH3 : (1 <= index)) (PreH4 : (index <= length)) (PreH5 : (length <= 500000)) (PreH6 : (0 <= selected)) (PreH7 : (selected < index)) (PreH8 : ((direction * direction ) = 1)) (PreH9 : forall (index_2 : Z), (((0 <= index_2) /\ (index_2 < length)) -> ((0 <= ((@Znth Z) (index_2) (data) (0))) /\ (((@Znth Z) (index_2) (data) (0)) < 1000000000)))) (PreH10 : (DirectedExtremum data index direction selected )),
  (IntArray.full values length data )
|--
  “ (1 <= (index + 1 )) ”
  &&  “ ((index + 1 ) <= length) ”
  &&  “ (length <= 500000) ”
  &&  “ (0 <= selected) ”
  &&  “ (selected < (index + 1 )) ”
  &&  “ ((direction * direction ) = 1) ”
  &&  “ forall (index_2 : Z), (((0 <= index_2) /\ (index_2 < length)) -> ((0 <= ((@Znth Z) (index_2) (data) (0))) /\ (((@Znth Z) (index_2) (data) (0)) < 1000000000))) ”
  &&  “ (DirectedExtremum data (index + 1 ) direction selected ) ”
  &&  (IntArray.full values length data )
) \/
(
forall (data: (@list Z)) (length: Z) (direction: Z) (index: Z) (selected: Z)  (PreH1 : ((direction * ((Znth index data 0) - (Znth selected data 0) ) ) <= 0)) (PreH2 : (index < length)) (PreH3 : (1 <= index)) (PreH4 : (index <= length)) (PreH5 : (length <= 500000)) (PreH6 : (0 <= selected)) (PreH7 : (selected < index)) (PreH8 : ((direction * direction ) = 1)) (PreH9 : forall (index_2 : Z), (((0 <= index_2) /\ (index_2 < length)) -> ((0 <= ((@Znth Z) (index_2) (data) (0))) /\ (((@Znth Z) (index_2) (data) (0)) < 1000000000)))) (PreH10 : (DirectedExtremum data index direction selected )),
  TT && emp 
|--
  “ (DirectedExtremum data (index + 1 ) direction selected ) ”
  &&  emp
).

Definition extreme_position_entail_wit_2_2_split_goal_1 :=
forall (data: (@list Z)) (length: Z) (direction: Z) (index: Z) (selected: Z)  (PreH1 : ((direction * ((Znth index data 0) - (Znth selected data 0) ) ) <= 0)) (PreH2 : (index < length)) (PreH3 : (1 <= index)) (PreH4 : (index <= length)) (PreH5 : (length <= 500000)) (PreH6 : (0 <= selected)) (PreH7 : (selected < index)) (PreH8 : ((direction * direction ) = 1)) (PreH9 : forall (index_2 : Z), (((0 <= index_2) /\ (index_2 < length)) -> ((0 <= ((@Znth Z) (index_2) (data) (0))) /\ (((@Znth Z) (index_2) (data) (0)) < 1000000000)))) (PreH10 : (DirectedExtremum data index direction selected )),
  (DirectedExtremum data (index + 1 ) direction selected )
.

Definition extreme_position_return_wit_1 :=
(
forall (data: (@list Z)) (values: Z) (length: Z) (direction: Z) (index: Z) (selected: Z)  (PreH1 : (index >= length)) (PreH2 : (1 <= index)) (PreH3 : (index <= length)) (PreH4 : (length <= 500000)) (PreH5 : (0 <= selected)) (PreH6 : (selected < index)) (PreH7 : ((direction * direction ) = 1)) (PreH8 : forall (index_2 : Z), (((0 <= index_2) /\ (index_2 < length)) -> ((0 <= ((@Znth Z) (index_2) (data) (0))) /\ (((@Znth Z) (index_2) (data) (0)) < 1000000000)))) (PreH9 : (DirectedExtremum data index direction selected )),
  (IntArray.full values length data )
|--
  “ (0 <= selected) ”
  &&  “ (selected < length) ”
  &&  “ (DirectedExtremum data length direction selected ) ”
  &&  (IntArray.full values length data )
) \/
(
forall (data: (@list Z)) (length: Z) (direction: Z) (index: Z) (selected: Z)  (PreH1 : (index >= length)) (PreH2 : (1 <= index)) (PreH3 : (index <= length)) (PreH4 : (length <= 500000)) (PreH5 : (0 <= selected)) (PreH6 : (selected < index)) (PreH7 : ((direction * direction ) = 1)) (PreH8 : forall (index_2 : Z), (((0 <= index_2) /\ (index_2 < length)) -> ((0 <= ((@Znth Z) (index_2) (data) (0))) /\ (((@Znth Z) (index_2) (data) (0)) < 1000000000)))) (PreH9 : (DirectedExtremum data index direction selected )),
  TT && emp 
|--
  “ (DirectedExtremum data length direction selected ) ”
  &&  emp
).

Definition extreme_position_return_wit_1_split_goal_1 :=
forall (data: (@list Z)) (length: Z) (direction: Z) (index: Z) (selected: Z)  (PreH1 : (index >= length)) (PreH2 : (1 <= index)) (PreH3 : (index <= length)) (PreH4 : (length <= 500000)) (PreH5 : (0 <= selected)) (PreH6 : (selected < index)) (PreH7 : ((direction * direction ) = 1)) (PreH8 : forall (index_2 : Z), (((0 <= index_2) /\ (index_2 < length)) -> ((0 <= ((@Znth Z) (index_2) (data) (0))) /\ (((@Znth Z) (index_2) (data) (0)) < 1000000000)))) (PreH9 : (DirectedExtremum data index direction selected )),
  (DirectedExtremum data length direction selected )
.

Definition extreme_position_partial_solve_wit_1 :=
forall (data: (@list Z)) (values: Z) (length: Z) (direction: Z) (index: Z) (selected: Z)  (PreH1 : (index < length)) (PreH2 : (1 <= index)) (PreH3 : (index <= length)) (PreH4 : (length <= 500000)) (PreH5 : (0 <= selected)) (PreH6 : (selected < index)) (PreH7 : ((direction * direction ) = 1)) (PreH8 : forall (index_2 : Z), (((0 <= index_2) /\ (index_2 < length)) -> ((0 <= ((@Znth Z) (index_2) (data) (0))) /\ (((@Znth Z) (index_2) (data) (0)) < 1000000000)))) (PreH9 : (DirectedExtremum data index direction selected )),
  (IntArray.full values length data )
|--
  “ (index < length) ”
  &&  “ (1 <= index) ”
  &&  “ (index <= length) ”
  &&  “ (length <= 500000) ”
  &&  “ (0 <= selected) ”
  &&  “ (selected < index) ”
  &&  “ ((direction * direction ) = 1) ”
  &&  “ forall (index_2 : Z), (((0 <= index_2) /\ (index_2 < length)) -> ((0 <= ((@Znth Z) (index_2) (data) (0))) /\ (((@Znth Z) (index_2) (data) (0)) < 1000000000))) ”
  &&  “ (DirectedExtremum data index direction selected ) ”
  &&  (((values + (index * sizeof(INT)))) # Int  |-> (Znth index data 0))
  **  (IntArray.missing_i values index 0 length data )
.

Definition extreme_position_partial_solve_wit_2 :=
forall (data: (@list Z)) (values: Z) (length: Z) (direction: Z) (index: Z) (selected: Z)  (PreH1 : (index < length)) (PreH2 : (1 <= index)) (PreH3 : (index <= length)) (PreH4 : (length <= 500000)) (PreH5 : (0 <= selected)) (PreH6 : (selected < index)) (PreH7 : ((direction * direction ) = 1)) (PreH8 : forall (index_2 : Z), (((0 <= index_2) /\ (index_2 < length)) -> ((0 <= ((@Znth Z) (index_2) (data) (0))) /\ (((@Znth Z) (index_2) (data) (0)) < 1000000000)))) (PreH9 : (DirectedExtremum data index direction selected )),
  (IntArray.full values length data )
|--
  “ (index < length) ”
  &&  “ (1 <= index) ”
  &&  “ (index <= length) ”
  &&  “ (length <= 500000) ”
  &&  “ (0 <= selected) ”
  &&  “ (selected < index) ”
  &&  “ ((direction * direction ) = 1) ”
  &&  “ forall (index_2 : Z), (((0 <= index_2) /\ (index_2 < length)) -> ((0 <= ((@Znth Z) (index_2) (data) (0))) /\ (((@Znth Z) (index_2) (data) (0)) < 1000000000))) ”
  &&  “ (DirectedExtremum data index direction selected ) ”
  &&  (((values + (selected * sizeof(INT)))) # Int  |-> (Znth selected data 0))
  **  (IntArray.missing_i values selected 0 length data )
.

(*----- Function scan_less_path -----*)

Definition scan_less_path_safety_wit_1 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller: Z) (larger: Z) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z)  (PreH1 : (1 <= smaller_length)) (PreH2 : (smaller_length <= 500000)) (PreH3 : (1 <= larger_length)) (PreH4 : (larger_length <= 500000)) (PreH5 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH6 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH7 : (0 <= first_row)) (PreH8 : (first_row < smaller_length)) (PreH9 : (0 <= last_row)) (PreH10 : (last_row < smaller_length)) (PreH11 : (0 <= first_column)) (PreH12 : (first_column < larger_length)) (PreH13 : (0 <= last_column)) (PreH14 : (last_column < larger_length)) (PreH15 : ((step * step ) = 1)) (PreH16 : (0 <= (step * (last_row - first_row ) ))) (PreH17 : (0 <= (step * (last_column - first_column ) ))) (PreH18 : (DirectedExtremum xs smaller_length (-1) last_row )),
  ((( &( "row_minimum" ) )) # Int  |->_)
  **  ((( &( "column" ) )) # Int  |-> first_column)
  **  ((( &( "row" ) )) # Int  |-> first_row)
  **  ((( &( "smaller" ) )) # Ptr  |-> smaller)
  **  ((( &( "larger" ) )) # Ptr  |-> larger)
  **  ((( &( "smaller_length" ) )) # Int  |-> smaller_length)
  **  ((( &( "larger_length" ) )) # Int  |-> larger_length)
  **  ((( &( "first_row" ) )) # Int  |-> first_row)
  **  ((( &( "first_column" ) )) # Int  |-> first_column)
  **  ((( &( "last_row" ) )) # Int  |-> last_row)
  **  ((( &( "last_column" ) )) # Int  |-> last_column)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
|--
  “ (1000000000 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1000000000) ”
.

Definition scan_less_path_safety_wit_2 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller: Z) (larger: Z) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z)  (PreH1 : (1 <= smaller_length)) (PreH2 : (smaller_length <= 500000)) (PreH3 : (1 <= larger_length)) (PreH4 : (larger_length <= 500000)) (PreH5 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH6 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH7 : (0 <= first_row)) (PreH8 : (first_row < smaller_length)) (PreH9 : (0 <= last_row)) (PreH10 : (last_row < smaller_length)) (PreH11 : (0 <= first_column)) (PreH12 : (first_column < larger_length)) (PreH13 : (0 <= last_column)) (PreH14 : (last_column < larger_length)) (PreH15 : ((step * step ) = 1)) (PreH16 : (0 <= (step * (last_row - first_row ) ))) (PreH17 : (0 <= (step * (last_column - first_column ) ))) (PreH18 : (DirectedExtremum xs smaller_length (-1) last_row )),
  ((( &( "column_maximum" ) )) # Int  |->_)
  **  ((( &( "row_minimum" ) )) # Int  |-> 1000000000)
  **  ((( &( "column" ) )) # Int  |-> first_column)
  **  ((( &( "row" ) )) # Int  |-> first_row)
  **  ((( &( "smaller" ) )) # Ptr  |-> smaller)
  **  ((( &( "larger" ) )) # Ptr  |-> larger)
  **  ((( &( "smaller_length" ) )) # Int  |-> smaller_length)
  **  ((( &( "larger_length" ) )) # Int  |-> larger_length)
  **  ((( &( "first_row" ) )) # Int  |-> first_row)
  **  ((( &( "first_column" ) )) # Int  |-> first_column)
  **  ((( &( "last_row" ) )) # Int  |-> last_row)
  **  ((( &( "last_column" ) )) # Int  |-> last_column)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition scan_less_path_safety_wit_3 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller: Z) (larger: Z) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z)  (PreH1 : (1 <= smaller_length)) (PreH2 : (smaller_length <= 500000)) (PreH3 : (1 <= larger_length)) (PreH4 : (larger_length <= 500000)) (PreH5 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH6 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH7 : (0 <= first_row)) (PreH8 : (first_row < smaller_length)) (PreH9 : (0 <= last_row)) (PreH10 : (last_row < smaller_length)) (PreH11 : (0 <= first_column)) (PreH12 : (first_column < larger_length)) (PreH13 : (0 <= last_column)) (PreH14 : (last_column < larger_length)) (PreH15 : ((step * step ) = 1)) (PreH16 : (0 <= (step * (last_row - first_row ) ))) (PreH17 : (0 <= (step * (last_column - first_column ) ))) (PreH18 : (DirectedExtremum xs smaller_length (-1) last_row )),
  ((( &( "column_maximum" ) )) # Int  |->_)
  **  ((( &( "row_minimum" ) )) # Int  |-> 1000000000)
  **  ((( &( "column" ) )) # Int  |-> first_column)
  **  ((( &( "row" ) )) # Int  |-> first_row)
  **  ((( &( "smaller" ) )) # Ptr  |-> smaller)
  **  ((( &( "larger" ) )) # Ptr  |-> larger)
  **  ((( &( "smaller_length" ) )) # Int  |-> smaller_length)
  **  ((( &( "larger_length" ) )) # Int  |-> larger_length)
  **  ((( &( "first_row" ) )) # Int  |-> first_row)
  **  ((( &( "first_column" ) )) # Int  |-> first_column)
  **  ((( &( "last_row" ) )) # Int  |-> last_row)
  **  ((( &( "last_column" ) )) # Int  |-> last_column)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition scan_less_path_safety_wit_4 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller: Z) (larger: Z) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (column_maximum: Z)  (PreH1 : (1 <= smaller_length)) (PreH2 : (smaller_length <= 500000)) (PreH3 : (1 <= larger_length)) (PreH4 : (larger_length <= 500000)) (PreH5 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH6 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH7 : (0 <= first_row)) (PreH8 : (first_row < smaller_length)) (PreH9 : (0 <= last_row)) (PreH10 : (last_row < smaller_length)) (PreH11 : (0 <= first_column)) (PreH12 : (first_column < larger_length)) (PreH13 : (0 <= last_column)) (PreH14 : (last_column < larger_length)) (PreH15 : ((step * step ) = 1)) (PreH16 : (0 <= (step * (last_row - first_row ) ))) (PreH17 : (0 <= (step * (last_column - first_column ) ))) (PreH18 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH19 : ((-1) <= row)) (PreH20 : (row <= smaller_length)) (PreH21 : ((-1) <= column)) (PreH22 : (column <= larger_length)) (PreH23 : (step = 1)) (PreH24 : (first_row <= row)) (PreH25 : (row <= (last_row + 1 ))) (PreH26 : (first_column <= column)) (PreH27 : (column <= (last_column + 1 ))) (PreH28 : (0 <= row_minimum)) (PreH29 : (row_minimum <= 1000000000)) (PreH30 : ((-1) <= column_maximum)) (PreH31 : (column_maximum < 1000000000)) (PreH32 : (column <> first_column)) (PreH33 : (column = (last_column + step ))) (PreH34 : (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum )),
  ((( &( "smaller" ) )) # Ptr  |-> smaller)
  **  ((( &( "larger" ) )) # Ptr  |-> larger)
  **  ((( &( "smaller_length" ) )) # Int  |-> smaller_length)
  **  ((( &( "larger_length" ) )) # Int  |-> larger_length)
  **  ((( &( "first_row" ) )) # Int  |-> first_row)
  **  ((( &( "first_column" ) )) # Int  |-> first_column)
  **  ((( &( "last_row" ) )) # Int  |-> last_row)
  **  ((( &( "last_column" ) )) # Int  |-> last_column)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "row_minimum" ) )) # Int  |-> row_minimum)
  **  ((( &( "column_maximum" ) )) # Int  |-> column_maximum)
  **  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
|--
  “ ((last_row + step ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (last_row + step )) ”
.

Definition scan_less_path_safety_wit_5 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller: Z) (larger: Z) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (column_maximum: Z)  (PreH1 : (1 <= smaller_length)) (PreH2 : (smaller_length <= 500000)) (PreH3 : (1 <= larger_length)) (PreH4 : (larger_length <= 500000)) (PreH5 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH6 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH7 : (0 <= first_row)) (PreH8 : (first_row < smaller_length)) (PreH9 : (0 <= last_row)) (PreH10 : (last_row < smaller_length)) (PreH11 : (0 <= first_column)) (PreH12 : (first_column < larger_length)) (PreH13 : (0 <= last_column)) (PreH14 : (last_column < larger_length)) (PreH15 : ((step * step ) = 1)) (PreH16 : (0 <= (step * (last_row - first_row ) ))) (PreH17 : (0 <= (step * (last_column - first_column ) ))) (PreH18 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH19 : ((-1) <= row)) (PreH20 : (row <= smaller_length)) (PreH21 : ((-1) <= column)) (PreH22 : (column <= larger_length)) (PreH23 : (step = 1)) (PreH24 : (first_row <= row)) (PreH25 : (row <= (last_row + 1 ))) (PreH26 : (first_column <= column)) (PreH27 : (column <= (last_column + 1 ))) (PreH28 : (0 <= row_minimum)) (PreH29 : (row_minimum <= 1000000000)) (PreH30 : ((-1) <= column_maximum)) (PreH31 : (column_maximum < 1000000000)) (PreH32 : (column <> first_column)) (PreH33 : (((@Znth Z) (column) (ys) (0)) <= row_minimum)) (PreH34 : (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum )),
  ((( &( "smaller" ) )) # Ptr  |-> smaller)
  **  ((( &( "larger" ) )) # Ptr  |-> larger)
  **  ((( &( "smaller_length" ) )) # Int  |-> smaller_length)
  **  ((( &( "larger_length" ) )) # Int  |-> larger_length)
  **  ((( &( "first_row" ) )) # Int  |-> first_row)
  **  ((( &( "first_column" ) )) # Int  |-> first_column)
  **  ((( &( "last_row" ) )) # Int  |-> last_row)
  **  ((( &( "last_column" ) )) # Int  |-> last_column)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "row_minimum" ) )) # Int  |-> row_minimum)
  **  ((( &( "column_maximum" ) )) # Int  |-> column_maximum)
  **  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
|--
  “ ((last_row + step ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (last_row + step )) ”
.

Definition scan_less_path_safety_wit_6 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller: Z) (larger: Z) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (column_maximum: Z)  (PreH1 : (1 <= smaller_length)) (PreH2 : (smaller_length <= 500000)) (PreH3 : (1 <= larger_length)) (PreH4 : (larger_length <= 500000)) (PreH5 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH6 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH7 : (0 <= first_row)) (PreH8 : (first_row < smaller_length)) (PreH9 : (0 <= last_row)) (PreH10 : (last_row < smaller_length)) (PreH11 : (0 <= first_column)) (PreH12 : (first_column < larger_length)) (PreH13 : (0 <= last_column)) (PreH14 : (last_column < larger_length)) (PreH15 : ((step * step ) = 1)) (PreH16 : (0 <= (step * (last_row - first_row ) ))) (PreH17 : (0 <= (step * (last_column - first_column ) ))) (PreH18 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH19 : ((-1) <= row)) (PreH20 : (row <= smaller_length)) (PreH21 : ((-1) <= column)) (PreH22 : (column <= larger_length)) (PreH23 : (step = 1)) (PreH24 : (first_row <= row)) (PreH25 : (row <= (last_row + 1 ))) (PreH26 : (first_column <= column)) (PreH27 : (column <= (last_column + 1 ))) (PreH28 : (0 <= row_minimum)) (PreH29 : (row_minimum <= 1000000000)) (PreH30 : ((-1) <= column_maximum)) (PreH31 : (column_maximum < 1000000000)) (PreH32 : (row = first_row)) (PreH33 : (column = (last_column + step ))) (PreH34 : (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum )),
  ((( &( "smaller" ) )) # Ptr  |-> smaller)
  **  ((( &( "larger" ) )) # Ptr  |-> larger)
  **  ((( &( "smaller_length" ) )) # Int  |-> smaller_length)
  **  ((( &( "larger_length" ) )) # Int  |-> larger_length)
  **  ((( &( "first_row" ) )) # Int  |-> first_row)
  **  ((( &( "first_column" ) )) # Int  |-> first_column)
  **  ((( &( "last_row" ) )) # Int  |-> last_row)
  **  ((( &( "last_column" ) )) # Int  |-> last_column)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "row_minimum" ) )) # Int  |-> row_minimum)
  **  ((( &( "column_maximum" ) )) # Int  |-> column_maximum)
  **  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
|--
  “ ((last_row + step ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (last_row + step )) ”
.

Definition scan_less_path_safety_wit_7 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller: Z) (larger: Z) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (column_maximum: Z)  (PreH1 : (1 <= smaller_length)) (PreH2 : (smaller_length <= 500000)) (PreH3 : (1 <= larger_length)) (PreH4 : (larger_length <= 500000)) (PreH5 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH6 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH7 : (0 <= first_row)) (PreH8 : (first_row < smaller_length)) (PreH9 : (0 <= last_row)) (PreH10 : (last_row < smaller_length)) (PreH11 : (0 <= first_column)) (PreH12 : (first_column < larger_length)) (PreH13 : (0 <= last_column)) (PreH14 : (last_column < larger_length)) (PreH15 : ((step * step ) = 1)) (PreH16 : (0 <= (step * (last_row - first_row ) ))) (PreH17 : (0 <= (step * (last_column - first_column ) ))) (PreH18 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH19 : ((-1) <= row)) (PreH20 : (row <= smaller_length)) (PreH21 : ((-1) <= column)) (PreH22 : (column <= larger_length)) (PreH23 : (step = 1)) (PreH24 : (first_row <= row)) (PreH25 : (row <= (last_row + 1 ))) (PreH26 : (first_column <= column)) (PreH27 : (column <= (last_column + 1 ))) (PreH28 : (0 <= row_minimum)) (PreH29 : (row_minimum <= 1000000000)) (PreH30 : ((-1) <= column_maximum)) (PreH31 : (column_maximum < 1000000000)) (PreH32 : (row = first_row)) (PreH33 : (((@Znth Z) (column) (ys) (0)) <= row_minimum)) (PreH34 : (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum )),
  ((( &( "smaller" ) )) # Ptr  |-> smaller)
  **  ((( &( "larger" ) )) # Ptr  |-> larger)
  **  ((( &( "smaller_length" ) )) # Int  |-> smaller_length)
  **  ((( &( "larger_length" ) )) # Int  |-> larger_length)
  **  ((( &( "first_row" ) )) # Int  |-> first_row)
  **  ((( &( "first_column" ) )) # Int  |-> first_column)
  **  ((( &( "last_row" ) )) # Int  |-> last_row)
  **  ((( &( "last_column" ) )) # Int  |-> last_column)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "row_minimum" ) )) # Int  |-> row_minimum)
  **  ((( &( "column_maximum" ) )) # Int  |-> column_maximum)
  **  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
|--
  “ ((last_row + step ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (last_row + step )) ”
.

Definition scan_less_path_safety_wit_8 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller: Z) (larger: Z) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (column_maximum: Z)  (PreH1 : (1 <= smaller_length)) (PreH2 : (smaller_length <= 500000)) (PreH3 : (1 <= larger_length)) (PreH4 : (larger_length <= 500000)) (PreH5 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH6 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH7 : (0 <= first_row)) (PreH8 : (first_row < smaller_length)) (PreH9 : (0 <= last_row)) (PreH10 : (last_row < smaller_length)) (PreH11 : (0 <= first_column)) (PreH12 : (first_column < larger_length)) (PreH13 : (0 <= last_column)) (PreH14 : (last_column < larger_length)) (PreH15 : ((step * step ) = 1)) (PreH16 : (0 <= (step * (last_row - first_row ) ))) (PreH17 : (0 <= (step * (last_column - first_column ) ))) (PreH18 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH19 : ((-1) <= row)) (PreH20 : (row <= smaller_length)) (PreH21 : ((-1) <= column)) (PreH22 : (column <= larger_length)) (PreH23 : (step = (-1))) (PreH24 : (first_row >= row)) (PreH25 : (row >= (last_row - 1 ))) (PreH26 : (first_column >= column)) (PreH27 : (column >= (last_column - 1 ))) (PreH28 : (0 <= row_minimum)) (PreH29 : (row_minimum <= 1000000000)) (PreH30 : ((-1) <= column_maximum)) (PreH31 : (column_maximum < 1000000000)) (PreH32 : (column <> first_column)) (PreH33 : (column = (last_column + step ))) (PreH34 : (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum )),
  ((( &( "smaller" ) )) # Ptr  |-> smaller)
  **  ((( &( "larger" ) )) # Ptr  |-> larger)
  **  ((( &( "smaller_length" ) )) # Int  |-> smaller_length)
  **  ((( &( "larger_length" ) )) # Int  |-> larger_length)
  **  ((( &( "first_row" ) )) # Int  |-> first_row)
  **  ((( &( "first_column" ) )) # Int  |-> first_column)
  **  ((( &( "last_row" ) )) # Int  |-> last_row)
  **  ((( &( "last_column" ) )) # Int  |-> last_column)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "row_minimum" ) )) # Int  |-> row_minimum)
  **  ((( &( "column_maximum" ) )) # Int  |-> column_maximum)
  **  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
|--
  “ ((last_row + step ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (last_row + step )) ”
.

Definition scan_less_path_safety_wit_9 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller: Z) (larger: Z) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (column_maximum: Z)  (PreH1 : (1 <= smaller_length)) (PreH2 : (smaller_length <= 500000)) (PreH3 : (1 <= larger_length)) (PreH4 : (larger_length <= 500000)) (PreH5 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH6 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH7 : (0 <= first_row)) (PreH8 : (first_row < smaller_length)) (PreH9 : (0 <= last_row)) (PreH10 : (last_row < smaller_length)) (PreH11 : (0 <= first_column)) (PreH12 : (first_column < larger_length)) (PreH13 : (0 <= last_column)) (PreH14 : (last_column < larger_length)) (PreH15 : ((step * step ) = 1)) (PreH16 : (0 <= (step * (last_row - first_row ) ))) (PreH17 : (0 <= (step * (last_column - first_column ) ))) (PreH18 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH19 : ((-1) <= row)) (PreH20 : (row <= smaller_length)) (PreH21 : ((-1) <= column)) (PreH22 : (column <= larger_length)) (PreH23 : (step = (-1))) (PreH24 : (first_row >= row)) (PreH25 : (row >= (last_row - 1 ))) (PreH26 : (first_column >= column)) (PreH27 : (column >= (last_column - 1 ))) (PreH28 : (0 <= row_minimum)) (PreH29 : (row_minimum <= 1000000000)) (PreH30 : ((-1) <= column_maximum)) (PreH31 : (column_maximum < 1000000000)) (PreH32 : (column <> first_column)) (PreH33 : (((@Znth Z) (column) (ys) (0)) <= row_minimum)) (PreH34 : (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum )),
  ((( &( "smaller" ) )) # Ptr  |-> smaller)
  **  ((( &( "larger" ) )) # Ptr  |-> larger)
  **  ((( &( "smaller_length" ) )) # Int  |-> smaller_length)
  **  ((( &( "larger_length" ) )) # Int  |-> larger_length)
  **  ((( &( "first_row" ) )) # Int  |-> first_row)
  **  ((( &( "first_column" ) )) # Int  |-> first_column)
  **  ((( &( "last_row" ) )) # Int  |-> last_row)
  **  ((( &( "last_column" ) )) # Int  |-> last_column)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "row_minimum" ) )) # Int  |-> row_minimum)
  **  ((( &( "column_maximum" ) )) # Int  |-> column_maximum)
  **  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
|--
  “ ((last_row + step ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (last_row + step )) ”
.

Definition scan_less_path_safety_wit_10 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller: Z) (larger: Z) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (column_maximum: Z)  (PreH1 : (1 <= smaller_length)) (PreH2 : (smaller_length <= 500000)) (PreH3 : (1 <= larger_length)) (PreH4 : (larger_length <= 500000)) (PreH5 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH6 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH7 : (0 <= first_row)) (PreH8 : (first_row < smaller_length)) (PreH9 : (0 <= last_row)) (PreH10 : (last_row < smaller_length)) (PreH11 : (0 <= first_column)) (PreH12 : (first_column < larger_length)) (PreH13 : (0 <= last_column)) (PreH14 : (last_column < larger_length)) (PreH15 : ((step * step ) = 1)) (PreH16 : (0 <= (step * (last_row - first_row ) ))) (PreH17 : (0 <= (step * (last_column - first_column ) ))) (PreH18 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH19 : ((-1) <= row)) (PreH20 : (row <= smaller_length)) (PreH21 : ((-1) <= column)) (PreH22 : (column <= larger_length)) (PreH23 : (step = (-1))) (PreH24 : (first_row >= row)) (PreH25 : (row >= (last_row - 1 ))) (PreH26 : (first_column >= column)) (PreH27 : (column >= (last_column - 1 ))) (PreH28 : (0 <= row_minimum)) (PreH29 : (row_minimum <= 1000000000)) (PreH30 : ((-1) <= column_maximum)) (PreH31 : (column_maximum < 1000000000)) (PreH32 : (row = first_row)) (PreH33 : (column = (last_column + step ))) (PreH34 : (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum )),
  ((( &( "smaller" ) )) # Ptr  |-> smaller)
  **  ((( &( "larger" ) )) # Ptr  |-> larger)
  **  ((( &( "smaller_length" ) )) # Int  |-> smaller_length)
  **  ((( &( "larger_length" ) )) # Int  |-> larger_length)
  **  ((( &( "first_row" ) )) # Int  |-> first_row)
  **  ((( &( "first_column" ) )) # Int  |-> first_column)
  **  ((( &( "last_row" ) )) # Int  |-> last_row)
  **  ((( &( "last_column" ) )) # Int  |-> last_column)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "row_minimum" ) )) # Int  |-> row_minimum)
  **  ((( &( "column_maximum" ) )) # Int  |-> column_maximum)
  **  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
|--
  “ ((last_row + step ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (last_row + step )) ”
.

Definition scan_less_path_safety_wit_11 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller: Z) (larger: Z) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (column_maximum: Z)  (PreH1 : (1 <= smaller_length)) (PreH2 : (smaller_length <= 500000)) (PreH3 : (1 <= larger_length)) (PreH4 : (larger_length <= 500000)) (PreH5 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH6 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH7 : (0 <= first_row)) (PreH8 : (first_row < smaller_length)) (PreH9 : (0 <= last_row)) (PreH10 : (last_row < smaller_length)) (PreH11 : (0 <= first_column)) (PreH12 : (first_column < larger_length)) (PreH13 : (0 <= last_column)) (PreH14 : (last_column < larger_length)) (PreH15 : ((step * step ) = 1)) (PreH16 : (0 <= (step * (last_row - first_row ) ))) (PreH17 : (0 <= (step * (last_column - first_column ) ))) (PreH18 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH19 : ((-1) <= row)) (PreH20 : (row <= smaller_length)) (PreH21 : ((-1) <= column)) (PreH22 : (column <= larger_length)) (PreH23 : (step = (-1))) (PreH24 : (first_row >= row)) (PreH25 : (row >= (last_row - 1 ))) (PreH26 : (first_column >= column)) (PreH27 : (column >= (last_column - 1 ))) (PreH28 : (0 <= row_minimum)) (PreH29 : (row_minimum <= 1000000000)) (PreH30 : ((-1) <= column_maximum)) (PreH31 : (column_maximum < 1000000000)) (PreH32 : (row = first_row)) (PreH33 : (((@Znth Z) (column) (ys) (0)) <= row_minimum)) (PreH34 : (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum )),
  ((( &( "smaller" ) )) # Ptr  |-> smaller)
  **  ((( &( "larger" ) )) # Ptr  |-> larger)
  **  ((( &( "smaller_length" ) )) # Int  |-> smaller_length)
  **  ((( &( "larger_length" ) )) # Int  |-> larger_length)
  **  ((( &( "first_row" ) )) # Int  |-> first_row)
  **  ((( &( "first_column" ) )) # Int  |-> first_column)
  **  ((( &( "last_row" ) )) # Int  |-> last_row)
  **  ((( &( "last_column" ) )) # Int  |-> last_column)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "row_minimum" ) )) # Int  |-> row_minimum)
  **  ((( &( "column_maximum" ) )) # Int  |-> column_maximum)
  **  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
|--
  “ ((last_row + step ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (last_row + step )) ”
.

Definition scan_less_path_safety_wit_12 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller: Z) (larger: Z) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (column_maximum: Z)  (PreH1 : (row = (last_row + step ))) (PreH2 : (1 <= smaller_length)) (PreH3 : (smaller_length <= 500000)) (PreH4 : (1 <= larger_length)) (PreH5 : (larger_length <= 500000)) (PreH6 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH7 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH8 : (0 <= first_row)) (PreH9 : (first_row < smaller_length)) (PreH10 : (0 <= last_row)) (PreH11 : (last_row < smaller_length)) (PreH12 : (0 <= first_column)) (PreH13 : (first_column < larger_length)) (PreH14 : (0 <= last_column)) (PreH15 : (last_column < larger_length)) (PreH16 : ((step * step ) = 1)) (PreH17 : (0 <= (step * (last_row - first_row ) ))) (PreH18 : (0 <= (step * (last_column - first_column ) ))) (PreH19 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH20 : ((-1) <= row)) (PreH21 : (row <= smaller_length)) (PreH22 : ((-1) <= column)) (PreH23 : (column <= larger_length)) (PreH24 : (step = 1)) (PreH25 : (first_row <= row)) (PreH26 : (row <= (last_row + 1 ))) (PreH27 : (first_column <= column)) (PreH28 : (column <= (last_column + 1 ))) (PreH29 : (0 <= row_minimum)) (PreH30 : (row_minimum <= 1000000000)) (PreH31 : ((-1) <= column_maximum)) (PreH32 : (column_maximum < 1000000000)) (PreH33 : (row = first_row)) (PreH34 : (((@Znth Z) (column) (ys) (0)) <= row_minimum)) (PreH35 : (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum )),
  ((( &( "smaller" ) )) # Ptr  |-> smaller)
  **  ((( &( "larger" ) )) # Ptr  |-> larger)
  **  ((( &( "smaller_length" ) )) # Int  |-> smaller_length)
  **  ((( &( "larger_length" ) )) # Int  |-> larger_length)
  **  ((( &( "first_row" ) )) # Int  |-> first_row)
  **  ((( &( "first_column" ) )) # Int  |-> first_column)
  **  ((( &( "last_row" ) )) # Int  |-> last_row)
  **  ((( &( "last_column" ) )) # Int  |-> last_column)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "row_minimum" ) )) # Int  |-> row_minimum)
  **  ((( &( "column_maximum" ) )) # Int  |-> column_maximum)
  **  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
|--
  “ False ”
.

Definition scan_less_path_safety_wit_13 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller: Z) (larger: Z) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (column_maximum: Z)  (PreH1 : (row = (last_row + step ))) (PreH2 : (1 <= smaller_length)) (PreH3 : (smaller_length <= 500000)) (PreH4 : (1 <= larger_length)) (PreH5 : (larger_length <= 500000)) (PreH6 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH7 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH8 : (0 <= first_row)) (PreH9 : (first_row < smaller_length)) (PreH10 : (0 <= last_row)) (PreH11 : (last_row < smaller_length)) (PreH12 : (0 <= first_column)) (PreH13 : (first_column < larger_length)) (PreH14 : (0 <= last_column)) (PreH15 : (last_column < larger_length)) (PreH16 : ((step * step ) = 1)) (PreH17 : (0 <= (step * (last_row - first_row ) ))) (PreH18 : (0 <= (step * (last_column - first_column ) ))) (PreH19 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH20 : ((-1) <= row)) (PreH21 : (row <= smaller_length)) (PreH22 : ((-1) <= column)) (PreH23 : (column <= larger_length)) (PreH24 : (step = 1)) (PreH25 : (first_row <= row)) (PreH26 : (row <= (last_row + 1 ))) (PreH27 : (first_column <= column)) (PreH28 : (column <= (last_column + 1 ))) (PreH29 : (0 <= row_minimum)) (PreH30 : (row_minimum <= 1000000000)) (PreH31 : ((-1) <= column_maximum)) (PreH32 : (column_maximum < 1000000000)) (PreH33 : (row = first_row)) (PreH34 : (column = (last_column + step ))) (PreH35 : (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum )),
  ((( &( "smaller" ) )) # Ptr  |-> smaller)
  **  ((( &( "larger" ) )) # Ptr  |-> larger)
  **  ((( &( "smaller_length" ) )) # Int  |-> smaller_length)
  **  ((( &( "larger_length" ) )) # Int  |-> larger_length)
  **  ((( &( "first_row" ) )) # Int  |-> first_row)
  **  ((( &( "first_column" ) )) # Int  |-> first_column)
  **  ((( &( "last_row" ) )) # Int  |-> last_row)
  **  ((( &( "last_column" ) )) # Int  |-> last_column)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "row_minimum" ) )) # Int  |-> row_minimum)
  **  ((( &( "column_maximum" ) )) # Int  |-> column_maximum)
  **  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
|--
  “ False ”
.

Definition scan_less_path_safety_wit_14 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller: Z) (larger: Z) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (current: Z) (column_maximum: Z)  (PreH1 : (1 <= smaller_length)) (PreH2 : (smaller_length <= 500000)) (PreH3 : (1 <= larger_length)) (PreH4 : (larger_length <= 500000)) (PreH5 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH6 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH7 : (0 <= first_row)) (PreH8 : (first_row < smaller_length)) (PreH9 : (0 <= last_row)) (PreH10 : (last_row < smaller_length)) (PreH11 : (0 <= first_column)) (PreH12 : (first_column < larger_length)) (PreH13 : (0 <= last_column)) (PreH14 : (last_column < larger_length)) (PreH15 : ((step * step ) = 1)) (PreH16 : (0 <= (step * (last_row - first_row ) ))) (PreH17 : (0 <= (step * (last_column - first_column ) ))) (PreH18 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH19 : ((-1) <= row)) (PreH20 : (row <= smaller_length)) (PreH21 : ((-1) <= column)) (PreH22 : (column <= larger_length)) (PreH23 : (step = (-1))) (PreH24 : (first_row >= row)) (PreH25 : (row >= last_row)) (PreH26 : (first_column >= column)) (PreH27 : (column >= (last_column - 1 ))) (PreH28 : (0 <= row)) (PreH29 : (row < smaller_length)) (PreH30 : (row_minimum = current)) (PreH31 : (current = ((@Znth Z) (row) (xs) (0)))) (PreH32 : (0 <= current)) (PreH33 : (current < 1000000000)) (PreH34 : ((column = first_column) -> (row = first_row))) (PreH35 : ((-1) <= column_maximum)) (PreH36 : (column_maximum < 1000000000)) (PreH37 : (AlignmentFrontier xs ys first_row first_column (row + step ) column step row_minimum column_maximum )),
  ((( &( "smaller" ) )) # Ptr  |-> smaller)
  **  ((( &( "larger" ) )) # Ptr  |-> larger)
  **  ((( &( "smaller_length" ) )) # Int  |-> smaller_length)
  **  ((( &( "larger_length" ) )) # Int  |-> larger_length)
  **  ((( &( "first_row" ) )) # Int  |-> first_row)
  **  ((( &( "first_column" ) )) # Int  |-> first_column)
  **  ((( &( "last_row" ) )) # Int  |-> last_row)
  **  ((( &( "last_column" ) )) # Int  |-> last_column)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "row_minimum" ) )) # Int  |-> row_minimum)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "column_maximum" ) )) # Int  |-> column_maximum)
  **  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
|--
  “ ((last_column + step ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (last_column + step )) ”
.

Definition scan_less_path_safety_wit_15 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller: Z) (larger: Z) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (current: Z) (column_maximum: Z)  (PreH1 : (1 <= smaller_length)) (PreH2 : (smaller_length <= 500000)) (PreH3 : (1 <= larger_length)) (PreH4 : (larger_length <= 500000)) (PreH5 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH6 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH7 : (0 <= first_row)) (PreH8 : (first_row < smaller_length)) (PreH9 : (0 <= last_row)) (PreH10 : (last_row < smaller_length)) (PreH11 : (0 <= first_column)) (PreH12 : (first_column < larger_length)) (PreH13 : (0 <= last_column)) (PreH14 : (last_column < larger_length)) (PreH15 : ((step * step ) = 1)) (PreH16 : (0 <= (step * (last_row - first_row ) ))) (PreH17 : (0 <= (step * (last_column - first_column ) ))) (PreH18 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH19 : ((-1) <= row)) (PreH20 : (row <= smaller_length)) (PreH21 : ((-1) <= column)) (PreH22 : (column <= larger_length)) (PreH23 : (step = 1)) (PreH24 : (first_row <= row)) (PreH25 : (row <= last_row)) (PreH26 : (first_column <= column)) (PreH27 : (column <= (last_column + 1 ))) (PreH28 : (0 <= row)) (PreH29 : (row < smaller_length)) (PreH30 : (row_minimum = current)) (PreH31 : (current = ((@Znth Z) (row) (xs) (0)))) (PreH32 : (0 <= current)) (PreH33 : (current < 1000000000)) (PreH34 : ((column = first_column) -> (row = first_row))) (PreH35 : ((-1) <= column_maximum)) (PreH36 : (column_maximum < 1000000000)) (PreH37 : (AlignmentFrontier xs ys first_row first_column (row + step ) column step row_minimum column_maximum )),
  ((( &( "smaller" ) )) # Ptr  |-> smaller)
  **  ((( &( "larger" ) )) # Ptr  |-> larger)
  **  ((( &( "smaller_length" ) )) # Int  |-> smaller_length)
  **  ((( &( "larger_length" ) )) # Int  |-> larger_length)
  **  ((( &( "first_row" ) )) # Int  |-> first_row)
  **  ((( &( "first_column" ) )) # Int  |-> first_column)
  **  ((( &( "last_row" ) )) # Int  |-> last_row)
  **  ((( &( "last_column" ) )) # Int  |-> last_column)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "row_minimum" ) )) # Int  |-> row_minimum)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "column_maximum" ) )) # Int  |-> column_maximum)
  **  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
|--
  “ ((last_column + step ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (last_column + step )) ”
.

Definition scan_less_path_safety_wit_16 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller: Z) (larger: Z) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (current: Z) (column_maximum: Z)  (PreH1 : ((Znth column ys 0) > column_maximum)) (PreH2 : ((Znth column ys 0) > row_minimum)) (PreH3 : (column <> (last_column + step ))) (PreH4 : (1 <= smaller_length)) (PreH5 : (smaller_length <= 500000)) (PreH6 : (1 <= larger_length)) (PreH7 : (larger_length <= 500000)) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH9 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH10 : (0 <= first_row)) (PreH11 : (first_row < smaller_length)) (PreH12 : (0 <= last_row)) (PreH13 : (last_row < smaller_length)) (PreH14 : (0 <= first_column)) (PreH15 : (first_column < larger_length)) (PreH16 : (0 <= last_column)) (PreH17 : (last_column < larger_length)) (PreH18 : ((step * step ) = 1)) (PreH19 : (0 <= (step * (last_row - first_row ) ))) (PreH20 : (0 <= (step * (last_column - first_column ) ))) (PreH21 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH22 : ((-1) <= row)) (PreH23 : (row <= smaller_length)) (PreH24 : ((-1) <= column)) (PreH25 : (column <= larger_length)) (PreH26 : (step = 1)) (PreH27 : (first_row <= row)) (PreH28 : (row <= last_row)) (PreH29 : (first_column <= column)) (PreH30 : (column <= (last_column + 1 ))) (PreH31 : (0 <= row)) (PreH32 : (row < smaller_length)) (PreH33 : (row_minimum = current)) (PreH34 : (current = ((@Znth Z) (row) (xs) (0)))) (PreH35 : (0 <= current)) (PreH36 : (current < 1000000000)) (PreH37 : ((column = first_column) -> (row = first_row))) (PreH38 : ((-1) <= column_maximum)) (PreH39 : (column_maximum < 1000000000)) (PreH40 : (AlignmentFrontier xs ys first_row first_column (row + step ) column step row_minimum column_maximum )),
  (IntArray.full larger larger_length ys )
  **  ((( &( "candidate" ) )) # Int  |-> (Znth column ys 0))
  **  ((( &( "smaller" ) )) # Ptr  |-> smaller)
  **  ((( &( "larger" ) )) # Ptr  |-> larger)
  **  ((( &( "smaller_length" ) )) # Int  |-> smaller_length)
  **  ((( &( "larger_length" ) )) # Int  |-> larger_length)
  **  ((( &( "first_row" ) )) # Int  |-> first_row)
  **  ((( &( "first_column" ) )) # Int  |-> first_column)
  **  ((( &( "last_row" ) )) # Int  |-> last_row)
  **  ((( &( "last_column" ) )) # Int  |-> last_column)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "row_minimum" ) )) # Int  |-> row_minimum)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "column_maximum" ) )) # Int  |-> (Znth column ys 0))
  **  (IntArray.full smaller smaller_length xs )
|--
  “ ((column + step ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (column + step )) ”
.

Definition scan_less_path_safety_wit_17 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller: Z) (larger: Z) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (current: Z) (column_maximum: Z)  (PreH1 : ((Znth column ys 0) > column_maximum)) (PreH2 : ((Znth column ys 0) > row_minimum)) (PreH3 : (column <> (last_column + step ))) (PreH4 : (1 <= smaller_length)) (PreH5 : (smaller_length <= 500000)) (PreH6 : (1 <= larger_length)) (PreH7 : (larger_length <= 500000)) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH9 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH10 : (0 <= first_row)) (PreH11 : (first_row < smaller_length)) (PreH12 : (0 <= last_row)) (PreH13 : (last_row < smaller_length)) (PreH14 : (0 <= first_column)) (PreH15 : (first_column < larger_length)) (PreH16 : (0 <= last_column)) (PreH17 : (last_column < larger_length)) (PreH18 : ((step * step ) = 1)) (PreH19 : (0 <= (step * (last_row - first_row ) ))) (PreH20 : (0 <= (step * (last_column - first_column ) ))) (PreH21 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH22 : ((-1) <= row)) (PreH23 : (row <= smaller_length)) (PreH24 : ((-1) <= column)) (PreH25 : (column <= larger_length)) (PreH26 : (step = (-1))) (PreH27 : (first_row >= row)) (PreH28 : (row >= last_row)) (PreH29 : (first_column >= column)) (PreH30 : (column >= (last_column - 1 ))) (PreH31 : (0 <= row)) (PreH32 : (row < smaller_length)) (PreH33 : (row_minimum = current)) (PreH34 : (current = ((@Znth Z) (row) (xs) (0)))) (PreH35 : (0 <= current)) (PreH36 : (current < 1000000000)) (PreH37 : ((column = first_column) -> (row = first_row))) (PreH38 : ((-1) <= column_maximum)) (PreH39 : (column_maximum < 1000000000)) (PreH40 : (AlignmentFrontier xs ys first_row first_column (row + step ) column step row_minimum column_maximum )),
  (IntArray.full larger larger_length ys )
  **  ((( &( "candidate" ) )) # Int  |-> (Znth column ys 0))
  **  ((( &( "smaller" ) )) # Ptr  |-> smaller)
  **  ((( &( "larger" ) )) # Ptr  |-> larger)
  **  ((( &( "smaller_length" ) )) # Int  |-> smaller_length)
  **  ((( &( "larger_length" ) )) # Int  |-> larger_length)
  **  ((( &( "first_row" ) )) # Int  |-> first_row)
  **  ((( &( "first_column" ) )) # Int  |-> first_column)
  **  ((( &( "last_row" ) )) # Int  |-> last_row)
  **  ((( &( "last_column" ) )) # Int  |-> last_column)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "row_minimum" ) )) # Int  |-> row_minimum)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "column_maximum" ) )) # Int  |-> (Znth column ys 0))
  **  (IntArray.full smaller smaller_length xs )
|--
  “ ((column + step ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (column + step )) ”
.

Definition scan_less_path_safety_wit_18 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller: Z) (larger: Z) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (current: Z) (column_maximum: Z)  (PreH1 : ((Znth column ys 0) <= column_maximum)) (PreH2 : ((Znth column ys 0) > row_minimum)) (PreH3 : (column <> (last_column + step ))) (PreH4 : (1 <= smaller_length)) (PreH5 : (smaller_length <= 500000)) (PreH6 : (1 <= larger_length)) (PreH7 : (larger_length <= 500000)) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH9 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH10 : (0 <= first_row)) (PreH11 : (first_row < smaller_length)) (PreH12 : (0 <= last_row)) (PreH13 : (last_row < smaller_length)) (PreH14 : (0 <= first_column)) (PreH15 : (first_column < larger_length)) (PreH16 : (0 <= last_column)) (PreH17 : (last_column < larger_length)) (PreH18 : ((step * step ) = 1)) (PreH19 : (0 <= (step * (last_row - first_row ) ))) (PreH20 : (0 <= (step * (last_column - first_column ) ))) (PreH21 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH22 : ((-1) <= row)) (PreH23 : (row <= smaller_length)) (PreH24 : ((-1) <= column)) (PreH25 : (column <= larger_length)) (PreH26 : (step = 1)) (PreH27 : (first_row <= row)) (PreH28 : (row <= last_row)) (PreH29 : (first_column <= column)) (PreH30 : (column <= (last_column + 1 ))) (PreH31 : (0 <= row)) (PreH32 : (row < smaller_length)) (PreH33 : (row_minimum = current)) (PreH34 : (current = ((@Znth Z) (row) (xs) (0)))) (PreH35 : (0 <= current)) (PreH36 : (current < 1000000000)) (PreH37 : ((column = first_column) -> (row = first_row))) (PreH38 : ((-1) <= column_maximum)) (PreH39 : (column_maximum < 1000000000)) (PreH40 : (AlignmentFrontier xs ys first_row first_column (row + step ) column step row_minimum column_maximum )),
  (IntArray.full larger larger_length ys )
  **  ((( &( "candidate" ) )) # Int  |-> (Znth column ys 0))
  **  ((( &( "smaller" ) )) # Ptr  |-> smaller)
  **  ((( &( "larger" ) )) # Ptr  |-> larger)
  **  ((( &( "smaller_length" ) )) # Int  |-> smaller_length)
  **  ((( &( "larger_length" ) )) # Int  |-> larger_length)
  **  ((( &( "first_row" ) )) # Int  |-> first_row)
  **  ((( &( "first_column" ) )) # Int  |-> first_column)
  **  ((( &( "last_row" ) )) # Int  |-> last_row)
  **  ((( &( "last_column" ) )) # Int  |-> last_column)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "row_minimum" ) )) # Int  |-> row_minimum)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "column_maximum" ) )) # Int  |-> column_maximum)
  **  (IntArray.full smaller smaller_length xs )
|--
  “ ((column + step ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (column + step )) ”
.

Definition scan_less_path_safety_wit_19 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller: Z) (larger: Z) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (current: Z) (column_maximum: Z)  (PreH1 : ((Znth column ys 0) <= column_maximum)) (PreH2 : ((Znth column ys 0) > row_minimum)) (PreH3 : (column <> (last_column + step ))) (PreH4 : (1 <= smaller_length)) (PreH5 : (smaller_length <= 500000)) (PreH6 : (1 <= larger_length)) (PreH7 : (larger_length <= 500000)) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH9 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH10 : (0 <= first_row)) (PreH11 : (first_row < smaller_length)) (PreH12 : (0 <= last_row)) (PreH13 : (last_row < smaller_length)) (PreH14 : (0 <= first_column)) (PreH15 : (first_column < larger_length)) (PreH16 : (0 <= last_column)) (PreH17 : (last_column < larger_length)) (PreH18 : ((step * step ) = 1)) (PreH19 : (0 <= (step * (last_row - first_row ) ))) (PreH20 : (0 <= (step * (last_column - first_column ) ))) (PreH21 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH22 : ((-1) <= row)) (PreH23 : (row <= smaller_length)) (PreH24 : ((-1) <= column)) (PreH25 : (column <= larger_length)) (PreH26 : (step = (-1))) (PreH27 : (first_row >= row)) (PreH28 : (row >= last_row)) (PreH29 : (first_column >= column)) (PreH30 : (column >= (last_column - 1 ))) (PreH31 : (0 <= row)) (PreH32 : (row < smaller_length)) (PreH33 : (row_minimum = current)) (PreH34 : (current = ((@Znth Z) (row) (xs) (0)))) (PreH35 : (0 <= current)) (PreH36 : (current < 1000000000)) (PreH37 : ((column = first_column) -> (row = first_row))) (PreH38 : ((-1) <= column_maximum)) (PreH39 : (column_maximum < 1000000000)) (PreH40 : (AlignmentFrontier xs ys first_row first_column (row + step ) column step row_minimum column_maximum )),
  (IntArray.full larger larger_length ys )
  **  ((( &( "candidate" ) )) # Int  |-> (Znth column ys 0))
  **  ((( &( "smaller" ) )) # Ptr  |-> smaller)
  **  ((( &( "larger" ) )) # Ptr  |-> larger)
  **  ((( &( "smaller_length" ) )) # Int  |-> smaller_length)
  **  ((( &( "larger_length" ) )) # Int  |-> larger_length)
  **  ((( &( "first_row" ) )) # Int  |-> first_row)
  **  ((( &( "first_column" ) )) # Int  |-> first_column)
  **  ((( &( "last_row" ) )) # Int  |-> last_row)
  **  ((( &( "last_column" ) )) # Int  |-> last_column)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "row_minimum" ) )) # Int  |-> row_minimum)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "column_maximum" ) )) # Int  |-> column_maximum)
  **  (IntArray.full smaller smaller_length xs )
|--
  “ ((column + step ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (column + step )) ”
.

Definition scan_less_path_safety_wit_20 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller: Z) (larger: Z) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (current: Z) (column_maximum: Z)  (PreH1 : (current >= column_maximum)) (PreH2 : (column = (last_column + step ))) (PreH3 : (1 <= smaller_length)) (PreH4 : (smaller_length <= 500000)) (PreH5 : (1 <= larger_length)) (PreH6 : (larger_length <= 500000)) (PreH7 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH9 : (0 <= first_row)) (PreH10 : (first_row < smaller_length)) (PreH11 : (0 <= last_row)) (PreH12 : (last_row < smaller_length)) (PreH13 : (0 <= first_column)) (PreH14 : (first_column < larger_length)) (PreH15 : (0 <= last_column)) (PreH16 : (last_column < larger_length)) (PreH17 : ((step * step ) = 1)) (PreH18 : (0 <= (step * (last_row - first_row ) ))) (PreH19 : (0 <= (step * (last_column - first_column ) ))) (PreH20 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH21 : ((-1) <= row)) (PreH22 : (row <= smaller_length)) (PreH23 : ((-1) <= column)) (PreH24 : (column <= larger_length)) (PreH25 : (step = (-1))) (PreH26 : (first_row >= row)) (PreH27 : (row >= last_row)) (PreH28 : (first_column >= column)) (PreH29 : (column >= (last_column - 1 ))) (PreH30 : (0 <= row)) (PreH31 : (row < smaller_length)) (PreH32 : (row_minimum = current)) (PreH33 : (current = ((@Znth Z) (row) (xs) (0)))) (PreH34 : (0 <= current)) (PreH35 : (current < 1000000000)) (PreH36 : ((column = first_column) -> (row = first_row))) (PreH37 : ((-1) <= column_maximum)) (PreH38 : (column_maximum < 1000000000)) (PreH39 : (AlignmentFrontier xs ys first_row first_column (row + step ) column step row_minimum column_maximum )),
  ((( &( "smaller" ) )) # Ptr  |-> smaller)
  **  ((( &( "larger" ) )) # Ptr  |-> larger)
  **  ((( &( "smaller_length" ) )) # Int  |-> smaller_length)
  **  ((( &( "larger_length" ) )) # Int  |-> larger_length)
  **  ((( &( "first_row" ) )) # Int  |-> first_row)
  **  ((( &( "first_column" ) )) # Int  |-> first_column)
  **  ((( &( "last_row" ) )) # Int  |-> last_row)
  **  ((( &( "last_column" ) )) # Int  |-> last_column)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "row_minimum" ) )) # Int  |-> row_minimum)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "column_maximum" ) )) # Int  |-> column_maximum)
  **  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition scan_less_path_safety_wit_21 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller: Z) (larger: Z) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (current: Z) (column_maximum: Z)  (PreH1 : (current >= column_maximum)) (PreH2 : (column = (last_column + step ))) (PreH3 : (1 <= smaller_length)) (PreH4 : (smaller_length <= 500000)) (PreH5 : (1 <= larger_length)) (PreH6 : (larger_length <= 500000)) (PreH7 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH9 : (0 <= first_row)) (PreH10 : (first_row < smaller_length)) (PreH11 : (0 <= last_row)) (PreH12 : (last_row < smaller_length)) (PreH13 : (0 <= first_column)) (PreH14 : (first_column < larger_length)) (PreH15 : (0 <= last_column)) (PreH16 : (last_column < larger_length)) (PreH17 : ((step * step ) = 1)) (PreH18 : (0 <= (step * (last_row - first_row ) ))) (PreH19 : (0 <= (step * (last_column - first_column ) ))) (PreH20 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH21 : ((-1) <= row)) (PreH22 : (row <= smaller_length)) (PreH23 : ((-1) <= column)) (PreH24 : (column <= larger_length)) (PreH25 : (step = 1)) (PreH26 : (first_row <= row)) (PreH27 : (row <= last_row)) (PreH28 : (first_column <= column)) (PreH29 : (column <= (last_column + 1 ))) (PreH30 : (0 <= row)) (PreH31 : (row < smaller_length)) (PreH32 : (row_minimum = current)) (PreH33 : (current = ((@Znth Z) (row) (xs) (0)))) (PreH34 : (0 <= current)) (PreH35 : (current < 1000000000)) (PreH36 : ((column = first_column) -> (row = first_row))) (PreH37 : ((-1) <= column_maximum)) (PreH38 : (column_maximum < 1000000000)) (PreH39 : (AlignmentFrontier xs ys first_row first_column (row + step ) column step row_minimum column_maximum )),
  ((( &( "smaller" ) )) # Ptr  |-> smaller)
  **  ((( &( "larger" ) )) # Ptr  |-> larger)
  **  ((( &( "smaller_length" ) )) # Int  |-> smaller_length)
  **  ((( &( "larger_length" ) )) # Int  |-> larger_length)
  **  ((( &( "first_row" ) )) # Int  |-> first_row)
  **  ((( &( "first_column" ) )) # Int  |-> first_column)
  **  ((( &( "last_row" ) )) # Int  |-> last_row)
  **  ((( &( "last_column" ) )) # Int  |-> last_column)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "row_minimum" ) )) # Int  |-> row_minimum)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "column_maximum" ) )) # Int  |-> column_maximum)
  **  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition scan_less_path_safety_wit_22 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller: Z) (larger: Z) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (current: Z) (column_maximum: Z)  (PreH1 : (current >= column_maximum)) (PreH2 : ((Znth column ys 0) <= row_minimum)) (PreH3 : (column <> (last_column + step ))) (PreH4 : (1 <= smaller_length)) (PreH5 : (smaller_length <= 500000)) (PreH6 : (1 <= larger_length)) (PreH7 : (larger_length <= 500000)) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH9 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH10 : (0 <= first_row)) (PreH11 : (first_row < smaller_length)) (PreH12 : (0 <= last_row)) (PreH13 : (last_row < smaller_length)) (PreH14 : (0 <= first_column)) (PreH15 : (first_column < larger_length)) (PreH16 : (0 <= last_column)) (PreH17 : (last_column < larger_length)) (PreH18 : ((step * step ) = 1)) (PreH19 : (0 <= (step * (last_row - first_row ) ))) (PreH20 : (0 <= (step * (last_column - first_column ) ))) (PreH21 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH22 : ((-1) <= row)) (PreH23 : (row <= smaller_length)) (PreH24 : ((-1) <= column)) (PreH25 : (column <= larger_length)) (PreH26 : (step = 1)) (PreH27 : (first_row <= row)) (PreH28 : (row <= last_row)) (PreH29 : (first_column <= column)) (PreH30 : (column <= (last_column + 1 ))) (PreH31 : (0 <= row)) (PreH32 : (row < smaller_length)) (PreH33 : (row_minimum = current)) (PreH34 : (current = ((@Znth Z) (row) (xs) (0)))) (PreH35 : (0 <= current)) (PreH36 : (current < 1000000000)) (PreH37 : ((column = first_column) -> (row = first_row))) (PreH38 : ((-1) <= column_maximum)) (PreH39 : (column_maximum < 1000000000)) (PreH40 : (AlignmentFrontier xs ys first_row first_column (row + step ) column step row_minimum column_maximum )),
  (IntArray.full larger larger_length ys )
  **  ((( &( "smaller" ) )) # Ptr  |-> smaller)
  **  ((( &( "larger" ) )) # Ptr  |-> larger)
  **  ((( &( "smaller_length" ) )) # Int  |-> smaller_length)
  **  ((( &( "larger_length" ) )) # Int  |-> larger_length)
  **  ((( &( "first_row" ) )) # Int  |-> first_row)
  **  ((( &( "first_column" ) )) # Int  |-> first_column)
  **  ((( &( "last_row" ) )) # Int  |-> last_row)
  **  ((( &( "last_column" ) )) # Int  |-> last_column)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "row_minimum" ) )) # Int  |-> row_minimum)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "column_maximum" ) )) # Int  |-> column_maximum)
  **  (IntArray.full smaller smaller_length xs )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition scan_less_path_safety_wit_23 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller: Z) (larger: Z) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (current: Z) (column_maximum: Z)  (PreH1 : (current >= column_maximum)) (PreH2 : ((Znth column ys 0) <= row_minimum)) (PreH3 : (column <> (last_column + step ))) (PreH4 : (1 <= smaller_length)) (PreH5 : (smaller_length <= 500000)) (PreH6 : (1 <= larger_length)) (PreH7 : (larger_length <= 500000)) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH9 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH10 : (0 <= first_row)) (PreH11 : (first_row < smaller_length)) (PreH12 : (0 <= last_row)) (PreH13 : (last_row < smaller_length)) (PreH14 : (0 <= first_column)) (PreH15 : (first_column < larger_length)) (PreH16 : (0 <= last_column)) (PreH17 : (last_column < larger_length)) (PreH18 : ((step * step ) = 1)) (PreH19 : (0 <= (step * (last_row - first_row ) ))) (PreH20 : (0 <= (step * (last_column - first_column ) ))) (PreH21 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH22 : ((-1) <= row)) (PreH23 : (row <= smaller_length)) (PreH24 : ((-1) <= column)) (PreH25 : (column <= larger_length)) (PreH26 : (step = (-1))) (PreH27 : (first_row >= row)) (PreH28 : (row >= last_row)) (PreH29 : (first_column >= column)) (PreH30 : (column >= (last_column - 1 ))) (PreH31 : (0 <= row)) (PreH32 : (row < smaller_length)) (PreH33 : (row_minimum = current)) (PreH34 : (current = ((@Znth Z) (row) (xs) (0)))) (PreH35 : (0 <= current)) (PreH36 : (current < 1000000000)) (PreH37 : ((column = first_column) -> (row = first_row))) (PreH38 : ((-1) <= column_maximum)) (PreH39 : (column_maximum < 1000000000)) (PreH40 : (AlignmentFrontier xs ys first_row first_column (row + step ) column step row_minimum column_maximum )),
  (IntArray.full larger larger_length ys )
  **  ((( &( "smaller" ) )) # Ptr  |-> smaller)
  **  ((( &( "larger" ) )) # Ptr  |-> larger)
  **  ((( &( "smaller_length" ) )) # Int  |-> smaller_length)
  **  ((( &( "larger_length" ) )) # Int  |-> larger_length)
  **  ((( &( "first_row" ) )) # Int  |-> first_row)
  **  ((( &( "first_column" ) )) # Int  |-> first_column)
  **  ((( &( "last_row" ) )) # Int  |-> last_row)
  **  ((( &( "last_column" ) )) # Int  |-> last_column)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "row_minimum" ) )) # Int  |-> row_minimum)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "column_maximum" ) )) # Int  |-> column_maximum)
  **  (IntArray.full smaller smaller_length xs )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition scan_less_path_safety_wit_24 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller: Z) (larger: Z) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (column_maximum: Z)  (PreH1 : ((Znth row xs 0) >= column_maximum)) (PreH2 : ((Znth row xs 0) >= row_minimum)) (PreH3 : (row <> (last_row + step ))) (PreH4 : (1 <= smaller_length)) (PreH5 : (smaller_length <= 500000)) (PreH6 : (1 <= larger_length)) (PreH7 : (larger_length <= 500000)) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH9 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH10 : (0 <= first_row)) (PreH11 : (first_row < smaller_length)) (PreH12 : (0 <= last_row)) (PreH13 : (last_row < smaller_length)) (PreH14 : (0 <= first_column)) (PreH15 : (first_column < larger_length)) (PreH16 : (0 <= last_column)) (PreH17 : (last_column < larger_length)) (PreH18 : ((step * step ) = 1)) (PreH19 : (0 <= (step * (last_row - first_row ) ))) (PreH20 : (0 <= (step * (last_column - first_column ) ))) (PreH21 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH22 : ((-1) <= row)) (PreH23 : (row <= smaller_length)) (PreH24 : ((-1) <= column)) (PreH25 : (column <= larger_length)) (PreH26 : (step = (-1))) (PreH27 : (first_row >= row)) (PreH28 : (row >= (last_row - 1 ))) (PreH29 : (first_column >= column)) (PreH30 : (column >= (last_column - 1 ))) (PreH31 : (0 <= row_minimum)) (PreH32 : (row_minimum <= 1000000000)) (PreH33 : ((-1) <= column_maximum)) (PreH34 : (column_maximum < 1000000000)) (PreH35 : (row = first_row)) (PreH36 : (((@Znth Z) (column) (ys) (0)) <= row_minimum)) (PreH37 : (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum )),
  (IntArray.full smaller smaller_length xs )
  **  ((( &( "current" ) )) # Int  |-> (Znth row xs 0))
  **  ((( &( "smaller" ) )) # Ptr  |-> smaller)
  **  ((( &( "larger" ) )) # Ptr  |-> larger)
  **  ((( &( "smaller_length" ) )) # Int  |-> smaller_length)
  **  ((( &( "larger_length" ) )) # Int  |-> larger_length)
  **  ((( &( "first_row" ) )) # Int  |-> first_row)
  **  ((( &( "first_column" ) )) # Int  |-> first_column)
  **  ((( &( "last_row" ) )) # Int  |-> last_row)
  **  ((( &( "last_column" ) )) # Int  |-> last_column)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "row_minimum" ) )) # Int  |-> row_minimum)
  **  ((( &( "column_maximum" ) )) # Int  |-> column_maximum)
  **  (IntArray.full larger larger_length ys )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition scan_less_path_safety_wit_25 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller: Z) (larger: Z) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (column_maximum: Z)  (PreH1 : ((Znth row xs 0) >= column_maximum)) (PreH2 : ((Znth row xs 0) >= row_minimum)) (PreH3 : (row <> (last_row + step ))) (PreH4 : (1 <= smaller_length)) (PreH5 : (smaller_length <= 500000)) (PreH6 : (1 <= larger_length)) (PreH7 : (larger_length <= 500000)) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH9 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH10 : (0 <= first_row)) (PreH11 : (first_row < smaller_length)) (PreH12 : (0 <= last_row)) (PreH13 : (last_row < smaller_length)) (PreH14 : (0 <= first_column)) (PreH15 : (first_column < larger_length)) (PreH16 : (0 <= last_column)) (PreH17 : (last_column < larger_length)) (PreH18 : ((step * step ) = 1)) (PreH19 : (0 <= (step * (last_row - first_row ) ))) (PreH20 : (0 <= (step * (last_column - first_column ) ))) (PreH21 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH22 : ((-1) <= row)) (PreH23 : (row <= smaller_length)) (PreH24 : ((-1) <= column)) (PreH25 : (column <= larger_length)) (PreH26 : (step = (-1))) (PreH27 : (first_row >= row)) (PreH28 : (row >= (last_row - 1 ))) (PreH29 : (first_column >= column)) (PreH30 : (column >= (last_column - 1 ))) (PreH31 : (0 <= row_minimum)) (PreH32 : (row_minimum <= 1000000000)) (PreH33 : ((-1) <= column_maximum)) (PreH34 : (column_maximum < 1000000000)) (PreH35 : (row = first_row)) (PreH36 : (column = (last_column + step ))) (PreH37 : (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum )),
  (IntArray.full smaller smaller_length xs )
  **  ((( &( "current" ) )) # Int  |-> (Znth row xs 0))
  **  ((( &( "smaller" ) )) # Ptr  |-> smaller)
  **  ((( &( "larger" ) )) # Ptr  |-> larger)
  **  ((( &( "smaller_length" ) )) # Int  |-> smaller_length)
  **  ((( &( "larger_length" ) )) # Int  |-> larger_length)
  **  ((( &( "first_row" ) )) # Int  |-> first_row)
  **  ((( &( "first_column" ) )) # Int  |-> first_column)
  **  ((( &( "last_row" ) )) # Int  |-> last_row)
  **  ((( &( "last_column" ) )) # Int  |-> last_column)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "row_minimum" ) )) # Int  |-> row_minimum)
  **  ((( &( "column_maximum" ) )) # Int  |-> column_maximum)
  **  (IntArray.full larger larger_length ys )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition scan_less_path_safety_wit_26 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller: Z) (larger: Z) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (column_maximum: Z)  (PreH1 : ((Znth row xs 0) >= column_maximum)) (PreH2 : ((Znth row xs 0) >= row_minimum)) (PreH3 : (row <> (last_row + step ))) (PreH4 : (1 <= smaller_length)) (PreH5 : (smaller_length <= 500000)) (PreH6 : (1 <= larger_length)) (PreH7 : (larger_length <= 500000)) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH9 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH10 : (0 <= first_row)) (PreH11 : (first_row < smaller_length)) (PreH12 : (0 <= last_row)) (PreH13 : (last_row < smaller_length)) (PreH14 : (0 <= first_column)) (PreH15 : (first_column < larger_length)) (PreH16 : (0 <= last_column)) (PreH17 : (last_column < larger_length)) (PreH18 : ((step * step ) = 1)) (PreH19 : (0 <= (step * (last_row - first_row ) ))) (PreH20 : (0 <= (step * (last_column - first_column ) ))) (PreH21 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH22 : ((-1) <= row)) (PreH23 : (row <= smaller_length)) (PreH24 : ((-1) <= column)) (PreH25 : (column <= larger_length)) (PreH26 : (step = (-1))) (PreH27 : (first_row >= row)) (PreH28 : (row >= (last_row - 1 ))) (PreH29 : (first_column >= column)) (PreH30 : (column >= (last_column - 1 ))) (PreH31 : (0 <= row_minimum)) (PreH32 : (row_minimum <= 1000000000)) (PreH33 : ((-1) <= column_maximum)) (PreH34 : (column_maximum < 1000000000)) (PreH35 : (column <> first_column)) (PreH36 : (((@Znth Z) (column) (ys) (0)) <= row_minimum)) (PreH37 : (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum )),
  (IntArray.full smaller smaller_length xs )
  **  ((( &( "current" ) )) # Int  |-> (Znth row xs 0))
  **  ((( &( "smaller" ) )) # Ptr  |-> smaller)
  **  ((( &( "larger" ) )) # Ptr  |-> larger)
  **  ((( &( "smaller_length" ) )) # Int  |-> smaller_length)
  **  ((( &( "larger_length" ) )) # Int  |-> larger_length)
  **  ((( &( "first_row" ) )) # Int  |-> first_row)
  **  ((( &( "first_column" ) )) # Int  |-> first_column)
  **  ((( &( "last_row" ) )) # Int  |-> last_row)
  **  ((( &( "last_column" ) )) # Int  |-> last_column)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "row_minimum" ) )) # Int  |-> row_minimum)
  **  ((( &( "column_maximum" ) )) # Int  |-> column_maximum)
  **  (IntArray.full larger larger_length ys )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition scan_less_path_safety_wit_27 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller: Z) (larger: Z) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (column_maximum: Z)  (PreH1 : ((Znth row xs 0) >= column_maximum)) (PreH2 : ((Znth row xs 0) >= row_minimum)) (PreH3 : (row <> (last_row + step ))) (PreH4 : (1 <= smaller_length)) (PreH5 : (smaller_length <= 500000)) (PreH6 : (1 <= larger_length)) (PreH7 : (larger_length <= 500000)) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH9 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH10 : (0 <= first_row)) (PreH11 : (first_row < smaller_length)) (PreH12 : (0 <= last_row)) (PreH13 : (last_row < smaller_length)) (PreH14 : (0 <= first_column)) (PreH15 : (first_column < larger_length)) (PreH16 : (0 <= last_column)) (PreH17 : (last_column < larger_length)) (PreH18 : ((step * step ) = 1)) (PreH19 : (0 <= (step * (last_row - first_row ) ))) (PreH20 : (0 <= (step * (last_column - first_column ) ))) (PreH21 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH22 : ((-1) <= row)) (PreH23 : (row <= smaller_length)) (PreH24 : ((-1) <= column)) (PreH25 : (column <= larger_length)) (PreH26 : (step = (-1))) (PreH27 : (first_row >= row)) (PreH28 : (row >= (last_row - 1 ))) (PreH29 : (first_column >= column)) (PreH30 : (column >= (last_column - 1 ))) (PreH31 : (0 <= row_minimum)) (PreH32 : (row_minimum <= 1000000000)) (PreH33 : ((-1) <= column_maximum)) (PreH34 : (column_maximum < 1000000000)) (PreH35 : (column <> first_column)) (PreH36 : (column = (last_column + step ))) (PreH37 : (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum )),
  (IntArray.full smaller smaller_length xs )
  **  ((( &( "current" ) )) # Int  |-> (Znth row xs 0))
  **  ((( &( "smaller" ) )) # Ptr  |-> smaller)
  **  ((( &( "larger" ) )) # Ptr  |-> larger)
  **  ((( &( "smaller_length" ) )) # Int  |-> smaller_length)
  **  ((( &( "larger_length" ) )) # Int  |-> larger_length)
  **  ((( &( "first_row" ) )) # Int  |-> first_row)
  **  ((( &( "first_column" ) )) # Int  |-> first_column)
  **  ((( &( "last_row" ) )) # Int  |-> last_row)
  **  ((( &( "last_column" ) )) # Int  |-> last_column)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "row_minimum" ) )) # Int  |-> row_minimum)
  **  ((( &( "column_maximum" ) )) # Int  |-> column_maximum)
  **  (IntArray.full larger larger_length ys )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition scan_less_path_safety_wit_28 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller: Z) (larger: Z) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (column_maximum: Z)  (PreH1 : ((Znth row xs 0) >= column_maximum)) (PreH2 : ((Znth row xs 0) >= row_minimum)) (PreH3 : (row <> (last_row + step ))) (PreH4 : (1 <= smaller_length)) (PreH5 : (smaller_length <= 500000)) (PreH6 : (1 <= larger_length)) (PreH7 : (larger_length <= 500000)) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH9 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH10 : (0 <= first_row)) (PreH11 : (first_row < smaller_length)) (PreH12 : (0 <= last_row)) (PreH13 : (last_row < smaller_length)) (PreH14 : (0 <= first_column)) (PreH15 : (first_column < larger_length)) (PreH16 : (0 <= last_column)) (PreH17 : (last_column < larger_length)) (PreH18 : ((step * step ) = 1)) (PreH19 : (0 <= (step * (last_row - first_row ) ))) (PreH20 : (0 <= (step * (last_column - first_column ) ))) (PreH21 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH22 : ((-1) <= row)) (PreH23 : (row <= smaller_length)) (PreH24 : ((-1) <= column)) (PreH25 : (column <= larger_length)) (PreH26 : (step = 1)) (PreH27 : (first_row <= row)) (PreH28 : (row <= (last_row + 1 ))) (PreH29 : (first_column <= column)) (PreH30 : (column <= (last_column + 1 ))) (PreH31 : (0 <= row_minimum)) (PreH32 : (row_minimum <= 1000000000)) (PreH33 : ((-1) <= column_maximum)) (PreH34 : (column_maximum < 1000000000)) (PreH35 : (row = first_row)) (PreH36 : (((@Znth Z) (column) (ys) (0)) <= row_minimum)) (PreH37 : (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum )),
  (IntArray.full smaller smaller_length xs )
  **  ((( &( "current" ) )) # Int  |-> (Znth row xs 0))
  **  ((( &( "smaller" ) )) # Ptr  |-> smaller)
  **  ((( &( "larger" ) )) # Ptr  |-> larger)
  **  ((( &( "smaller_length" ) )) # Int  |-> smaller_length)
  **  ((( &( "larger_length" ) )) # Int  |-> larger_length)
  **  ((( &( "first_row" ) )) # Int  |-> first_row)
  **  ((( &( "first_column" ) )) # Int  |-> first_column)
  **  ((( &( "last_row" ) )) # Int  |-> last_row)
  **  ((( &( "last_column" ) )) # Int  |-> last_column)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "row_minimum" ) )) # Int  |-> row_minimum)
  **  ((( &( "column_maximum" ) )) # Int  |-> column_maximum)
  **  (IntArray.full larger larger_length ys )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition scan_less_path_safety_wit_29 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller: Z) (larger: Z) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (column_maximum: Z)  (PreH1 : ((Znth row xs 0) >= column_maximum)) (PreH2 : ((Znth row xs 0) >= row_minimum)) (PreH3 : (row <> (last_row + step ))) (PreH4 : (1 <= smaller_length)) (PreH5 : (smaller_length <= 500000)) (PreH6 : (1 <= larger_length)) (PreH7 : (larger_length <= 500000)) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH9 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH10 : (0 <= first_row)) (PreH11 : (first_row < smaller_length)) (PreH12 : (0 <= last_row)) (PreH13 : (last_row < smaller_length)) (PreH14 : (0 <= first_column)) (PreH15 : (first_column < larger_length)) (PreH16 : (0 <= last_column)) (PreH17 : (last_column < larger_length)) (PreH18 : ((step * step ) = 1)) (PreH19 : (0 <= (step * (last_row - first_row ) ))) (PreH20 : (0 <= (step * (last_column - first_column ) ))) (PreH21 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH22 : ((-1) <= row)) (PreH23 : (row <= smaller_length)) (PreH24 : ((-1) <= column)) (PreH25 : (column <= larger_length)) (PreH26 : (step = 1)) (PreH27 : (first_row <= row)) (PreH28 : (row <= (last_row + 1 ))) (PreH29 : (first_column <= column)) (PreH30 : (column <= (last_column + 1 ))) (PreH31 : (0 <= row_minimum)) (PreH32 : (row_minimum <= 1000000000)) (PreH33 : ((-1) <= column_maximum)) (PreH34 : (column_maximum < 1000000000)) (PreH35 : (row = first_row)) (PreH36 : (column = (last_column + step ))) (PreH37 : (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum )),
  (IntArray.full smaller smaller_length xs )
  **  ((( &( "current" ) )) # Int  |-> (Znth row xs 0))
  **  ((( &( "smaller" ) )) # Ptr  |-> smaller)
  **  ((( &( "larger" ) )) # Ptr  |-> larger)
  **  ((( &( "smaller_length" ) )) # Int  |-> smaller_length)
  **  ((( &( "larger_length" ) )) # Int  |-> larger_length)
  **  ((( &( "first_row" ) )) # Int  |-> first_row)
  **  ((( &( "first_column" ) )) # Int  |-> first_column)
  **  ((( &( "last_row" ) )) # Int  |-> last_row)
  **  ((( &( "last_column" ) )) # Int  |-> last_column)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "row_minimum" ) )) # Int  |-> row_minimum)
  **  ((( &( "column_maximum" ) )) # Int  |-> column_maximum)
  **  (IntArray.full larger larger_length ys )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition scan_less_path_safety_wit_30 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller: Z) (larger: Z) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (column_maximum: Z)  (PreH1 : ((Znth row xs 0) >= column_maximum)) (PreH2 : ((Znth row xs 0) >= row_minimum)) (PreH3 : (row <> (last_row + step ))) (PreH4 : (1 <= smaller_length)) (PreH5 : (smaller_length <= 500000)) (PreH6 : (1 <= larger_length)) (PreH7 : (larger_length <= 500000)) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH9 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH10 : (0 <= first_row)) (PreH11 : (first_row < smaller_length)) (PreH12 : (0 <= last_row)) (PreH13 : (last_row < smaller_length)) (PreH14 : (0 <= first_column)) (PreH15 : (first_column < larger_length)) (PreH16 : (0 <= last_column)) (PreH17 : (last_column < larger_length)) (PreH18 : ((step * step ) = 1)) (PreH19 : (0 <= (step * (last_row - first_row ) ))) (PreH20 : (0 <= (step * (last_column - first_column ) ))) (PreH21 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH22 : ((-1) <= row)) (PreH23 : (row <= smaller_length)) (PreH24 : ((-1) <= column)) (PreH25 : (column <= larger_length)) (PreH26 : (step = 1)) (PreH27 : (first_row <= row)) (PreH28 : (row <= (last_row + 1 ))) (PreH29 : (first_column <= column)) (PreH30 : (column <= (last_column + 1 ))) (PreH31 : (0 <= row_minimum)) (PreH32 : (row_minimum <= 1000000000)) (PreH33 : ((-1) <= column_maximum)) (PreH34 : (column_maximum < 1000000000)) (PreH35 : (column <> first_column)) (PreH36 : (((@Znth Z) (column) (ys) (0)) <= row_minimum)) (PreH37 : (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum )),
  (IntArray.full smaller smaller_length xs )
  **  ((( &( "current" ) )) # Int  |-> (Znth row xs 0))
  **  ((( &( "smaller" ) )) # Ptr  |-> smaller)
  **  ((( &( "larger" ) )) # Ptr  |-> larger)
  **  ((( &( "smaller_length" ) )) # Int  |-> smaller_length)
  **  ((( &( "larger_length" ) )) # Int  |-> larger_length)
  **  ((( &( "first_row" ) )) # Int  |-> first_row)
  **  ((( &( "first_column" ) )) # Int  |-> first_column)
  **  ((( &( "last_row" ) )) # Int  |-> last_row)
  **  ((( &( "last_column" ) )) # Int  |-> last_column)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "row_minimum" ) )) # Int  |-> row_minimum)
  **  ((( &( "column_maximum" ) )) # Int  |-> column_maximum)
  **  (IntArray.full larger larger_length ys )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition scan_less_path_safety_wit_31 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller: Z) (larger: Z) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (column_maximum: Z)  (PreH1 : ((Znth row xs 0) >= column_maximum)) (PreH2 : ((Znth row xs 0) >= row_minimum)) (PreH3 : (row <> (last_row + step ))) (PreH4 : (1 <= smaller_length)) (PreH5 : (smaller_length <= 500000)) (PreH6 : (1 <= larger_length)) (PreH7 : (larger_length <= 500000)) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH9 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH10 : (0 <= first_row)) (PreH11 : (first_row < smaller_length)) (PreH12 : (0 <= last_row)) (PreH13 : (last_row < smaller_length)) (PreH14 : (0 <= first_column)) (PreH15 : (first_column < larger_length)) (PreH16 : (0 <= last_column)) (PreH17 : (last_column < larger_length)) (PreH18 : ((step * step ) = 1)) (PreH19 : (0 <= (step * (last_row - first_row ) ))) (PreH20 : (0 <= (step * (last_column - first_column ) ))) (PreH21 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH22 : ((-1) <= row)) (PreH23 : (row <= smaller_length)) (PreH24 : ((-1) <= column)) (PreH25 : (column <= larger_length)) (PreH26 : (step = 1)) (PreH27 : (first_row <= row)) (PreH28 : (row <= (last_row + 1 ))) (PreH29 : (first_column <= column)) (PreH30 : (column <= (last_column + 1 ))) (PreH31 : (0 <= row_minimum)) (PreH32 : (row_minimum <= 1000000000)) (PreH33 : ((-1) <= column_maximum)) (PreH34 : (column_maximum < 1000000000)) (PreH35 : (column <> first_column)) (PreH36 : (column = (last_column + step ))) (PreH37 : (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum )),
  (IntArray.full smaller smaller_length xs )
  **  ((( &( "current" ) )) # Int  |-> (Znth row xs 0))
  **  ((( &( "smaller" ) )) # Ptr  |-> smaller)
  **  ((( &( "larger" ) )) # Ptr  |-> larger)
  **  ((( &( "smaller_length" ) )) # Int  |-> smaller_length)
  **  ((( &( "larger_length" ) )) # Int  |-> larger_length)
  **  ((( &( "first_row" ) )) # Int  |-> first_row)
  **  ((( &( "first_column" ) )) # Int  |-> first_column)
  **  ((( &( "last_row" ) )) # Int  |-> last_row)
  **  ((( &( "last_column" ) )) # Int  |-> last_column)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "row_minimum" ) )) # Int  |-> row_minimum)
  **  ((( &( "column_maximum" ) )) # Int  |-> column_maximum)
  **  (IntArray.full larger larger_length ys )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition scan_less_path_safety_wit_32 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller: Z) (larger: Z) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (current: Z) (column_maximum: Z)  (PreH1 : (current < column_maximum)) (PreH2 : (column = (last_column + step ))) (PreH3 : (1 <= smaller_length)) (PreH4 : (smaller_length <= 500000)) (PreH5 : (1 <= larger_length)) (PreH6 : (larger_length <= 500000)) (PreH7 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH9 : (0 <= first_row)) (PreH10 : (first_row < smaller_length)) (PreH11 : (0 <= last_row)) (PreH12 : (last_row < smaller_length)) (PreH13 : (0 <= first_column)) (PreH14 : (first_column < larger_length)) (PreH15 : (0 <= last_column)) (PreH16 : (last_column < larger_length)) (PreH17 : ((step * step ) = 1)) (PreH18 : (0 <= (step * (last_row - first_row ) ))) (PreH19 : (0 <= (step * (last_column - first_column ) ))) (PreH20 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH21 : ((-1) <= row)) (PreH22 : (row <= smaller_length)) (PreH23 : ((-1) <= column)) (PreH24 : (column <= larger_length)) (PreH25 : (step = (-1))) (PreH26 : (first_row >= row)) (PreH27 : (row >= last_row)) (PreH28 : (first_column >= column)) (PreH29 : (column >= (last_column - 1 ))) (PreH30 : (0 <= row)) (PreH31 : (row < smaller_length)) (PreH32 : (row_minimum = current)) (PreH33 : (current = ((@Znth Z) (row) (xs) (0)))) (PreH34 : (0 <= current)) (PreH35 : (current < 1000000000)) (PreH36 : ((column = first_column) -> (row = first_row))) (PreH37 : ((-1) <= column_maximum)) (PreH38 : (column_maximum < 1000000000)) (PreH39 : (AlignmentFrontier xs ys first_row first_column (row + step ) column step row_minimum column_maximum )),
  ((( &( "smaller" ) )) # Ptr  |-> smaller)
  **  ((( &( "larger" ) )) # Ptr  |-> larger)
  **  ((( &( "smaller_length" ) )) # Int  |-> smaller_length)
  **  ((( &( "larger_length" ) )) # Int  |-> larger_length)
  **  ((( &( "first_row" ) )) # Int  |-> first_row)
  **  ((( &( "first_column" ) )) # Int  |-> first_column)
  **  ((( &( "last_row" ) )) # Int  |-> last_row)
  **  ((( &( "last_column" ) )) # Int  |-> last_column)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "row_minimum" ) )) # Int  |-> row_minimum)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "column_maximum" ) )) # Int  |-> column_maximum)
  **  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
|--
  “ ((row + step ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (row + step )) ”
.

Definition scan_less_path_safety_wit_33 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller: Z) (larger: Z) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (current: Z) (column_maximum: Z)  (PreH1 : (current < column_maximum)) (PreH2 : (column = (last_column + step ))) (PreH3 : (1 <= smaller_length)) (PreH4 : (smaller_length <= 500000)) (PreH5 : (1 <= larger_length)) (PreH6 : (larger_length <= 500000)) (PreH7 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH9 : (0 <= first_row)) (PreH10 : (first_row < smaller_length)) (PreH11 : (0 <= last_row)) (PreH12 : (last_row < smaller_length)) (PreH13 : (0 <= first_column)) (PreH14 : (first_column < larger_length)) (PreH15 : (0 <= last_column)) (PreH16 : (last_column < larger_length)) (PreH17 : ((step * step ) = 1)) (PreH18 : (0 <= (step * (last_row - first_row ) ))) (PreH19 : (0 <= (step * (last_column - first_column ) ))) (PreH20 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH21 : ((-1) <= row)) (PreH22 : (row <= smaller_length)) (PreH23 : ((-1) <= column)) (PreH24 : (column <= larger_length)) (PreH25 : (step = 1)) (PreH26 : (first_row <= row)) (PreH27 : (row <= last_row)) (PreH28 : (first_column <= column)) (PreH29 : (column <= (last_column + 1 ))) (PreH30 : (0 <= row)) (PreH31 : (row < smaller_length)) (PreH32 : (row_minimum = current)) (PreH33 : (current = ((@Znth Z) (row) (xs) (0)))) (PreH34 : (0 <= current)) (PreH35 : (current < 1000000000)) (PreH36 : ((column = first_column) -> (row = first_row))) (PreH37 : ((-1) <= column_maximum)) (PreH38 : (column_maximum < 1000000000)) (PreH39 : (AlignmentFrontier xs ys first_row first_column (row + step ) column step row_minimum column_maximum )),
  ((( &( "smaller" ) )) # Ptr  |-> smaller)
  **  ((( &( "larger" ) )) # Ptr  |-> larger)
  **  ((( &( "smaller_length" ) )) # Int  |-> smaller_length)
  **  ((( &( "larger_length" ) )) # Int  |-> larger_length)
  **  ((( &( "first_row" ) )) # Int  |-> first_row)
  **  ((( &( "first_column" ) )) # Int  |-> first_column)
  **  ((( &( "last_row" ) )) # Int  |-> last_row)
  **  ((( &( "last_column" ) )) # Int  |-> last_column)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "row_minimum" ) )) # Int  |-> row_minimum)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "column_maximum" ) )) # Int  |-> column_maximum)
  **  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
|--
  “ ((row + step ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (row + step )) ”
.

Definition scan_less_path_safety_wit_34 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller: Z) (larger: Z) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (current: Z) (column_maximum: Z)  (PreH1 : (current < column_maximum)) (PreH2 : ((Znth column ys 0) <= row_minimum)) (PreH3 : (column <> (last_column + step ))) (PreH4 : (1 <= smaller_length)) (PreH5 : (smaller_length <= 500000)) (PreH6 : (1 <= larger_length)) (PreH7 : (larger_length <= 500000)) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH9 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH10 : (0 <= first_row)) (PreH11 : (first_row < smaller_length)) (PreH12 : (0 <= last_row)) (PreH13 : (last_row < smaller_length)) (PreH14 : (0 <= first_column)) (PreH15 : (first_column < larger_length)) (PreH16 : (0 <= last_column)) (PreH17 : (last_column < larger_length)) (PreH18 : ((step * step ) = 1)) (PreH19 : (0 <= (step * (last_row - first_row ) ))) (PreH20 : (0 <= (step * (last_column - first_column ) ))) (PreH21 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH22 : ((-1) <= row)) (PreH23 : (row <= smaller_length)) (PreH24 : ((-1) <= column)) (PreH25 : (column <= larger_length)) (PreH26 : (step = 1)) (PreH27 : (first_row <= row)) (PreH28 : (row <= last_row)) (PreH29 : (first_column <= column)) (PreH30 : (column <= (last_column + 1 ))) (PreH31 : (0 <= row)) (PreH32 : (row < smaller_length)) (PreH33 : (row_minimum = current)) (PreH34 : (current = ((@Znth Z) (row) (xs) (0)))) (PreH35 : (0 <= current)) (PreH36 : (current < 1000000000)) (PreH37 : ((column = first_column) -> (row = first_row))) (PreH38 : ((-1) <= column_maximum)) (PreH39 : (column_maximum < 1000000000)) (PreH40 : (AlignmentFrontier xs ys first_row first_column (row + step ) column step row_minimum column_maximum )),
  (IntArray.full larger larger_length ys )
  **  ((( &( "smaller" ) )) # Ptr  |-> smaller)
  **  ((( &( "larger" ) )) # Ptr  |-> larger)
  **  ((( &( "smaller_length" ) )) # Int  |-> smaller_length)
  **  ((( &( "larger_length" ) )) # Int  |-> larger_length)
  **  ((( &( "first_row" ) )) # Int  |-> first_row)
  **  ((( &( "first_column" ) )) # Int  |-> first_column)
  **  ((( &( "last_row" ) )) # Int  |-> last_row)
  **  ((( &( "last_column" ) )) # Int  |-> last_column)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "row_minimum" ) )) # Int  |-> row_minimum)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "column_maximum" ) )) # Int  |-> column_maximum)
  **  (IntArray.full smaller smaller_length xs )
|--
  “ ((row + step ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (row + step )) ”
.

Definition scan_less_path_safety_wit_35 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller: Z) (larger: Z) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (current: Z) (column_maximum: Z)  (PreH1 : (current < column_maximum)) (PreH2 : ((Znth column ys 0) <= row_minimum)) (PreH3 : (column <> (last_column + step ))) (PreH4 : (1 <= smaller_length)) (PreH5 : (smaller_length <= 500000)) (PreH6 : (1 <= larger_length)) (PreH7 : (larger_length <= 500000)) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH9 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH10 : (0 <= first_row)) (PreH11 : (first_row < smaller_length)) (PreH12 : (0 <= last_row)) (PreH13 : (last_row < smaller_length)) (PreH14 : (0 <= first_column)) (PreH15 : (first_column < larger_length)) (PreH16 : (0 <= last_column)) (PreH17 : (last_column < larger_length)) (PreH18 : ((step * step ) = 1)) (PreH19 : (0 <= (step * (last_row - first_row ) ))) (PreH20 : (0 <= (step * (last_column - first_column ) ))) (PreH21 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH22 : ((-1) <= row)) (PreH23 : (row <= smaller_length)) (PreH24 : ((-1) <= column)) (PreH25 : (column <= larger_length)) (PreH26 : (step = (-1))) (PreH27 : (first_row >= row)) (PreH28 : (row >= last_row)) (PreH29 : (first_column >= column)) (PreH30 : (column >= (last_column - 1 ))) (PreH31 : (0 <= row)) (PreH32 : (row < smaller_length)) (PreH33 : (row_minimum = current)) (PreH34 : (current = ((@Znth Z) (row) (xs) (0)))) (PreH35 : (0 <= current)) (PreH36 : (current < 1000000000)) (PreH37 : ((column = first_column) -> (row = first_row))) (PreH38 : ((-1) <= column_maximum)) (PreH39 : (column_maximum < 1000000000)) (PreH40 : (AlignmentFrontier xs ys first_row first_column (row + step ) column step row_minimum column_maximum )),
  (IntArray.full larger larger_length ys )
  **  ((( &( "smaller" ) )) # Ptr  |-> smaller)
  **  ((( &( "larger" ) )) # Ptr  |-> larger)
  **  ((( &( "smaller_length" ) )) # Int  |-> smaller_length)
  **  ((( &( "larger_length" ) )) # Int  |-> larger_length)
  **  ((( &( "first_row" ) )) # Int  |-> first_row)
  **  ((( &( "first_column" ) )) # Int  |-> first_column)
  **  ((( &( "last_row" ) )) # Int  |-> last_row)
  **  ((( &( "last_column" ) )) # Int  |-> last_column)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "row_minimum" ) )) # Int  |-> row_minimum)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "column_maximum" ) )) # Int  |-> column_maximum)
  **  (IntArray.full smaller smaller_length xs )
|--
  “ ((row + step ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (row + step )) ”
.

Definition scan_less_path_safety_wit_36 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller: Z) (larger: Z) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (column_maximum: Z)  (PreH1 : ((Znth row xs 0) < column_maximum)) (PreH2 : ((Znth row xs 0) >= row_minimum)) (PreH3 : (row <> (last_row + step ))) (PreH4 : (1 <= smaller_length)) (PreH5 : (smaller_length <= 500000)) (PreH6 : (1 <= larger_length)) (PreH7 : (larger_length <= 500000)) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH9 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH10 : (0 <= first_row)) (PreH11 : (first_row < smaller_length)) (PreH12 : (0 <= last_row)) (PreH13 : (last_row < smaller_length)) (PreH14 : (0 <= first_column)) (PreH15 : (first_column < larger_length)) (PreH16 : (0 <= last_column)) (PreH17 : (last_column < larger_length)) (PreH18 : ((step * step ) = 1)) (PreH19 : (0 <= (step * (last_row - first_row ) ))) (PreH20 : (0 <= (step * (last_column - first_column ) ))) (PreH21 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH22 : ((-1) <= row)) (PreH23 : (row <= smaller_length)) (PreH24 : ((-1) <= column)) (PreH25 : (column <= larger_length)) (PreH26 : (step = (-1))) (PreH27 : (first_row >= row)) (PreH28 : (row >= (last_row - 1 ))) (PreH29 : (first_column >= column)) (PreH30 : (column >= (last_column - 1 ))) (PreH31 : (0 <= row_minimum)) (PreH32 : (row_minimum <= 1000000000)) (PreH33 : ((-1) <= column_maximum)) (PreH34 : (column_maximum < 1000000000)) (PreH35 : (row = first_row)) (PreH36 : (((@Znth Z) (column) (ys) (0)) <= row_minimum)) (PreH37 : (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum )),
  (IntArray.full smaller smaller_length xs )
  **  ((( &( "current" ) )) # Int  |-> (Znth row xs 0))
  **  ((( &( "smaller" ) )) # Ptr  |-> smaller)
  **  ((( &( "larger" ) )) # Ptr  |-> larger)
  **  ((( &( "smaller_length" ) )) # Int  |-> smaller_length)
  **  ((( &( "larger_length" ) )) # Int  |-> larger_length)
  **  ((( &( "first_row" ) )) # Int  |-> first_row)
  **  ((( &( "first_column" ) )) # Int  |-> first_column)
  **  ((( &( "last_row" ) )) # Int  |-> last_row)
  **  ((( &( "last_column" ) )) # Int  |-> last_column)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "row_minimum" ) )) # Int  |-> row_minimum)
  **  ((( &( "column_maximum" ) )) # Int  |-> column_maximum)
  **  (IntArray.full larger larger_length ys )
|--
  “ ((row + step ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (row + step )) ”
.

Definition scan_less_path_safety_wit_37 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller: Z) (larger: Z) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (column_maximum: Z)  (PreH1 : ((Znth row xs 0) < column_maximum)) (PreH2 : ((Znth row xs 0) >= row_minimum)) (PreH3 : (row <> (last_row + step ))) (PreH4 : (1 <= smaller_length)) (PreH5 : (smaller_length <= 500000)) (PreH6 : (1 <= larger_length)) (PreH7 : (larger_length <= 500000)) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH9 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH10 : (0 <= first_row)) (PreH11 : (first_row < smaller_length)) (PreH12 : (0 <= last_row)) (PreH13 : (last_row < smaller_length)) (PreH14 : (0 <= first_column)) (PreH15 : (first_column < larger_length)) (PreH16 : (0 <= last_column)) (PreH17 : (last_column < larger_length)) (PreH18 : ((step * step ) = 1)) (PreH19 : (0 <= (step * (last_row - first_row ) ))) (PreH20 : (0 <= (step * (last_column - first_column ) ))) (PreH21 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH22 : ((-1) <= row)) (PreH23 : (row <= smaller_length)) (PreH24 : ((-1) <= column)) (PreH25 : (column <= larger_length)) (PreH26 : (step = (-1))) (PreH27 : (first_row >= row)) (PreH28 : (row >= (last_row - 1 ))) (PreH29 : (first_column >= column)) (PreH30 : (column >= (last_column - 1 ))) (PreH31 : (0 <= row_minimum)) (PreH32 : (row_minimum <= 1000000000)) (PreH33 : ((-1) <= column_maximum)) (PreH34 : (column_maximum < 1000000000)) (PreH35 : (row = first_row)) (PreH36 : (column = (last_column + step ))) (PreH37 : (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum )),
  (IntArray.full smaller smaller_length xs )
  **  ((( &( "current" ) )) # Int  |-> (Znth row xs 0))
  **  ((( &( "smaller" ) )) # Ptr  |-> smaller)
  **  ((( &( "larger" ) )) # Ptr  |-> larger)
  **  ((( &( "smaller_length" ) )) # Int  |-> smaller_length)
  **  ((( &( "larger_length" ) )) # Int  |-> larger_length)
  **  ((( &( "first_row" ) )) # Int  |-> first_row)
  **  ((( &( "first_column" ) )) # Int  |-> first_column)
  **  ((( &( "last_row" ) )) # Int  |-> last_row)
  **  ((( &( "last_column" ) )) # Int  |-> last_column)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "row_minimum" ) )) # Int  |-> row_minimum)
  **  ((( &( "column_maximum" ) )) # Int  |-> column_maximum)
  **  (IntArray.full larger larger_length ys )
|--
  “ ((row + step ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (row + step )) ”
.

Definition scan_less_path_safety_wit_38 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller: Z) (larger: Z) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (column_maximum: Z)  (PreH1 : ((Znth row xs 0) < column_maximum)) (PreH2 : ((Znth row xs 0) >= row_minimum)) (PreH3 : (row <> (last_row + step ))) (PreH4 : (1 <= smaller_length)) (PreH5 : (smaller_length <= 500000)) (PreH6 : (1 <= larger_length)) (PreH7 : (larger_length <= 500000)) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH9 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH10 : (0 <= first_row)) (PreH11 : (first_row < smaller_length)) (PreH12 : (0 <= last_row)) (PreH13 : (last_row < smaller_length)) (PreH14 : (0 <= first_column)) (PreH15 : (first_column < larger_length)) (PreH16 : (0 <= last_column)) (PreH17 : (last_column < larger_length)) (PreH18 : ((step * step ) = 1)) (PreH19 : (0 <= (step * (last_row - first_row ) ))) (PreH20 : (0 <= (step * (last_column - first_column ) ))) (PreH21 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH22 : ((-1) <= row)) (PreH23 : (row <= smaller_length)) (PreH24 : ((-1) <= column)) (PreH25 : (column <= larger_length)) (PreH26 : (step = (-1))) (PreH27 : (first_row >= row)) (PreH28 : (row >= (last_row - 1 ))) (PreH29 : (first_column >= column)) (PreH30 : (column >= (last_column - 1 ))) (PreH31 : (0 <= row_minimum)) (PreH32 : (row_minimum <= 1000000000)) (PreH33 : ((-1) <= column_maximum)) (PreH34 : (column_maximum < 1000000000)) (PreH35 : (column <> first_column)) (PreH36 : (((@Znth Z) (column) (ys) (0)) <= row_minimum)) (PreH37 : (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum )),
  (IntArray.full smaller smaller_length xs )
  **  ((( &( "current" ) )) # Int  |-> (Znth row xs 0))
  **  ((( &( "smaller" ) )) # Ptr  |-> smaller)
  **  ((( &( "larger" ) )) # Ptr  |-> larger)
  **  ((( &( "smaller_length" ) )) # Int  |-> smaller_length)
  **  ((( &( "larger_length" ) )) # Int  |-> larger_length)
  **  ((( &( "first_row" ) )) # Int  |-> first_row)
  **  ((( &( "first_column" ) )) # Int  |-> first_column)
  **  ((( &( "last_row" ) )) # Int  |-> last_row)
  **  ((( &( "last_column" ) )) # Int  |-> last_column)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "row_minimum" ) )) # Int  |-> row_minimum)
  **  ((( &( "column_maximum" ) )) # Int  |-> column_maximum)
  **  (IntArray.full larger larger_length ys )
|--
  “ ((row + step ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (row + step )) ”
.

Definition scan_less_path_safety_wit_39 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller: Z) (larger: Z) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (column_maximum: Z)  (PreH1 : ((Znth row xs 0) < column_maximum)) (PreH2 : ((Znth row xs 0) >= row_minimum)) (PreH3 : (row <> (last_row + step ))) (PreH4 : (1 <= smaller_length)) (PreH5 : (smaller_length <= 500000)) (PreH6 : (1 <= larger_length)) (PreH7 : (larger_length <= 500000)) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH9 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH10 : (0 <= first_row)) (PreH11 : (first_row < smaller_length)) (PreH12 : (0 <= last_row)) (PreH13 : (last_row < smaller_length)) (PreH14 : (0 <= first_column)) (PreH15 : (first_column < larger_length)) (PreH16 : (0 <= last_column)) (PreH17 : (last_column < larger_length)) (PreH18 : ((step * step ) = 1)) (PreH19 : (0 <= (step * (last_row - first_row ) ))) (PreH20 : (0 <= (step * (last_column - first_column ) ))) (PreH21 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH22 : ((-1) <= row)) (PreH23 : (row <= smaller_length)) (PreH24 : ((-1) <= column)) (PreH25 : (column <= larger_length)) (PreH26 : (step = (-1))) (PreH27 : (first_row >= row)) (PreH28 : (row >= (last_row - 1 ))) (PreH29 : (first_column >= column)) (PreH30 : (column >= (last_column - 1 ))) (PreH31 : (0 <= row_minimum)) (PreH32 : (row_minimum <= 1000000000)) (PreH33 : ((-1) <= column_maximum)) (PreH34 : (column_maximum < 1000000000)) (PreH35 : (column <> first_column)) (PreH36 : (column = (last_column + step ))) (PreH37 : (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum )),
  (IntArray.full smaller smaller_length xs )
  **  ((( &( "current" ) )) # Int  |-> (Znth row xs 0))
  **  ((( &( "smaller" ) )) # Ptr  |-> smaller)
  **  ((( &( "larger" ) )) # Ptr  |-> larger)
  **  ((( &( "smaller_length" ) )) # Int  |-> smaller_length)
  **  ((( &( "larger_length" ) )) # Int  |-> larger_length)
  **  ((( &( "first_row" ) )) # Int  |-> first_row)
  **  ((( &( "first_column" ) )) # Int  |-> first_column)
  **  ((( &( "last_row" ) )) # Int  |-> last_row)
  **  ((( &( "last_column" ) )) # Int  |-> last_column)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "row_minimum" ) )) # Int  |-> row_minimum)
  **  ((( &( "column_maximum" ) )) # Int  |-> column_maximum)
  **  (IntArray.full larger larger_length ys )
|--
  “ ((row + step ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (row + step )) ”
.

Definition scan_less_path_safety_wit_40 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller: Z) (larger: Z) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (column_maximum: Z)  (PreH1 : ((Znth row xs 0) < column_maximum)) (PreH2 : ((Znth row xs 0) >= row_minimum)) (PreH3 : (row <> (last_row + step ))) (PreH4 : (1 <= smaller_length)) (PreH5 : (smaller_length <= 500000)) (PreH6 : (1 <= larger_length)) (PreH7 : (larger_length <= 500000)) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH9 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH10 : (0 <= first_row)) (PreH11 : (first_row < smaller_length)) (PreH12 : (0 <= last_row)) (PreH13 : (last_row < smaller_length)) (PreH14 : (0 <= first_column)) (PreH15 : (first_column < larger_length)) (PreH16 : (0 <= last_column)) (PreH17 : (last_column < larger_length)) (PreH18 : ((step * step ) = 1)) (PreH19 : (0 <= (step * (last_row - first_row ) ))) (PreH20 : (0 <= (step * (last_column - first_column ) ))) (PreH21 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH22 : ((-1) <= row)) (PreH23 : (row <= smaller_length)) (PreH24 : ((-1) <= column)) (PreH25 : (column <= larger_length)) (PreH26 : (step = 1)) (PreH27 : (first_row <= row)) (PreH28 : (row <= (last_row + 1 ))) (PreH29 : (first_column <= column)) (PreH30 : (column <= (last_column + 1 ))) (PreH31 : (0 <= row_minimum)) (PreH32 : (row_minimum <= 1000000000)) (PreH33 : ((-1) <= column_maximum)) (PreH34 : (column_maximum < 1000000000)) (PreH35 : (row = first_row)) (PreH36 : (((@Znth Z) (column) (ys) (0)) <= row_minimum)) (PreH37 : (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum )),
  (IntArray.full smaller smaller_length xs )
  **  ((( &( "current" ) )) # Int  |-> (Znth row xs 0))
  **  ((( &( "smaller" ) )) # Ptr  |-> smaller)
  **  ((( &( "larger" ) )) # Ptr  |-> larger)
  **  ((( &( "smaller_length" ) )) # Int  |-> smaller_length)
  **  ((( &( "larger_length" ) )) # Int  |-> larger_length)
  **  ((( &( "first_row" ) )) # Int  |-> first_row)
  **  ((( &( "first_column" ) )) # Int  |-> first_column)
  **  ((( &( "last_row" ) )) # Int  |-> last_row)
  **  ((( &( "last_column" ) )) # Int  |-> last_column)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "row_minimum" ) )) # Int  |-> row_minimum)
  **  ((( &( "column_maximum" ) )) # Int  |-> column_maximum)
  **  (IntArray.full larger larger_length ys )
|--
  “ ((row + step ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (row + step )) ”
.

Definition scan_less_path_safety_wit_41 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller: Z) (larger: Z) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (column_maximum: Z)  (PreH1 : ((Znth row xs 0) < column_maximum)) (PreH2 : ((Znth row xs 0) >= row_minimum)) (PreH3 : (row <> (last_row + step ))) (PreH4 : (1 <= smaller_length)) (PreH5 : (smaller_length <= 500000)) (PreH6 : (1 <= larger_length)) (PreH7 : (larger_length <= 500000)) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH9 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH10 : (0 <= first_row)) (PreH11 : (first_row < smaller_length)) (PreH12 : (0 <= last_row)) (PreH13 : (last_row < smaller_length)) (PreH14 : (0 <= first_column)) (PreH15 : (first_column < larger_length)) (PreH16 : (0 <= last_column)) (PreH17 : (last_column < larger_length)) (PreH18 : ((step * step ) = 1)) (PreH19 : (0 <= (step * (last_row - first_row ) ))) (PreH20 : (0 <= (step * (last_column - first_column ) ))) (PreH21 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH22 : ((-1) <= row)) (PreH23 : (row <= smaller_length)) (PreH24 : ((-1) <= column)) (PreH25 : (column <= larger_length)) (PreH26 : (step = 1)) (PreH27 : (first_row <= row)) (PreH28 : (row <= (last_row + 1 ))) (PreH29 : (first_column <= column)) (PreH30 : (column <= (last_column + 1 ))) (PreH31 : (0 <= row_minimum)) (PreH32 : (row_minimum <= 1000000000)) (PreH33 : ((-1) <= column_maximum)) (PreH34 : (column_maximum < 1000000000)) (PreH35 : (row = first_row)) (PreH36 : (column = (last_column + step ))) (PreH37 : (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum )),
  (IntArray.full smaller smaller_length xs )
  **  ((( &( "current" ) )) # Int  |-> (Znth row xs 0))
  **  ((( &( "smaller" ) )) # Ptr  |-> smaller)
  **  ((( &( "larger" ) )) # Ptr  |-> larger)
  **  ((( &( "smaller_length" ) )) # Int  |-> smaller_length)
  **  ((( &( "larger_length" ) )) # Int  |-> larger_length)
  **  ((( &( "first_row" ) )) # Int  |-> first_row)
  **  ((( &( "first_column" ) )) # Int  |-> first_column)
  **  ((( &( "last_row" ) )) # Int  |-> last_row)
  **  ((( &( "last_column" ) )) # Int  |-> last_column)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "row_minimum" ) )) # Int  |-> row_minimum)
  **  ((( &( "column_maximum" ) )) # Int  |-> column_maximum)
  **  (IntArray.full larger larger_length ys )
|--
  “ ((row + step ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (row + step )) ”
.

Definition scan_less_path_safety_wit_42 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller: Z) (larger: Z) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (column_maximum: Z)  (PreH1 : ((Znth row xs 0) < column_maximum)) (PreH2 : ((Znth row xs 0) >= row_minimum)) (PreH3 : (row <> (last_row + step ))) (PreH4 : (1 <= smaller_length)) (PreH5 : (smaller_length <= 500000)) (PreH6 : (1 <= larger_length)) (PreH7 : (larger_length <= 500000)) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH9 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH10 : (0 <= first_row)) (PreH11 : (first_row < smaller_length)) (PreH12 : (0 <= last_row)) (PreH13 : (last_row < smaller_length)) (PreH14 : (0 <= first_column)) (PreH15 : (first_column < larger_length)) (PreH16 : (0 <= last_column)) (PreH17 : (last_column < larger_length)) (PreH18 : ((step * step ) = 1)) (PreH19 : (0 <= (step * (last_row - first_row ) ))) (PreH20 : (0 <= (step * (last_column - first_column ) ))) (PreH21 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH22 : ((-1) <= row)) (PreH23 : (row <= smaller_length)) (PreH24 : ((-1) <= column)) (PreH25 : (column <= larger_length)) (PreH26 : (step = 1)) (PreH27 : (first_row <= row)) (PreH28 : (row <= (last_row + 1 ))) (PreH29 : (first_column <= column)) (PreH30 : (column <= (last_column + 1 ))) (PreH31 : (0 <= row_minimum)) (PreH32 : (row_minimum <= 1000000000)) (PreH33 : ((-1) <= column_maximum)) (PreH34 : (column_maximum < 1000000000)) (PreH35 : (column <> first_column)) (PreH36 : (((@Znth Z) (column) (ys) (0)) <= row_minimum)) (PreH37 : (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum )),
  (IntArray.full smaller smaller_length xs )
  **  ((( &( "current" ) )) # Int  |-> (Znth row xs 0))
  **  ((( &( "smaller" ) )) # Ptr  |-> smaller)
  **  ((( &( "larger" ) )) # Ptr  |-> larger)
  **  ((( &( "smaller_length" ) )) # Int  |-> smaller_length)
  **  ((( &( "larger_length" ) )) # Int  |-> larger_length)
  **  ((( &( "first_row" ) )) # Int  |-> first_row)
  **  ((( &( "first_column" ) )) # Int  |-> first_column)
  **  ((( &( "last_row" ) )) # Int  |-> last_row)
  **  ((( &( "last_column" ) )) # Int  |-> last_column)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "row_minimum" ) )) # Int  |-> row_minimum)
  **  ((( &( "column_maximum" ) )) # Int  |-> column_maximum)
  **  (IntArray.full larger larger_length ys )
|--
  “ ((row + step ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (row + step )) ”
.

Definition scan_less_path_safety_wit_43 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller: Z) (larger: Z) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (column_maximum: Z)  (PreH1 : ((Znth row xs 0) < column_maximum)) (PreH2 : ((Znth row xs 0) >= row_minimum)) (PreH3 : (row <> (last_row + step ))) (PreH4 : (1 <= smaller_length)) (PreH5 : (smaller_length <= 500000)) (PreH6 : (1 <= larger_length)) (PreH7 : (larger_length <= 500000)) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH9 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH10 : (0 <= first_row)) (PreH11 : (first_row < smaller_length)) (PreH12 : (0 <= last_row)) (PreH13 : (last_row < smaller_length)) (PreH14 : (0 <= first_column)) (PreH15 : (first_column < larger_length)) (PreH16 : (0 <= last_column)) (PreH17 : (last_column < larger_length)) (PreH18 : ((step * step ) = 1)) (PreH19 : (0 <= (step * (last_row - first_row ) ))) (PreH20 : (0 <= (step * (last_column - first_column ) ))) (PreH21 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH22 : ((-1) <= row)) (PreH23 : (row <= smaller_length)) (PreH24 : ((-1) <= column)) (PreH25 : (column <= larger_length)) (PreH26 : (step = 1)) (PreH27 : (first_row <= row)) (PreH28 : (row <= (last_row + 1 ))) (PreH29 : (first_column <= column)) (PreH30 : (column <= (last_column + 1 ))) (PreH31 : (0 <= row_minimum)) (PreH32 : (row_minimum <= 1000000000)) (PreH33 : ((-1) <= column_maximum)) (PreH34 : (column_maximum < 1000000000)) (PreH35 : (column <> first_column)) (PreH36 : (column = (last_column + step ))) (PreH37 : (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum )),
  (IntArray.full smaller smaller_length xs )
  **  ((( &( "current" ) )) # Int  |-> (Znth row xs 0))
  **  ((( &( "smaller" ) )) # Ptr  |-> smaller)
  **  ((( &( "larger" ) )) # Ptr  |-> larger)
  **  ((( &( "smaller_length" ) )) # Int  |-> smaller_length)
  **  ((( &( "larger_length" ) )) # Int  |-> larger_length)
  **  ((( &( "first_row" ) )) # Int  |-> first_row)
  **  ((( &( "first_column" ) )) # Int  |-> first_column)
  **  ((( &( "last_row" ) )) # Int  |-> last_row)
  **  ((( &( "last_column" ) )) # Int  |-> last_column)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "row_minimum" ) )) # Int  |-> row_minimum)
  **  ((( &( "column_maximum" ) )) # Int  |-> column_maximum)
  **  (IntArray.full larger larger_length ys )
|--
  “ ((row + step ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (row + step )) ”
.

Definition scan_less_path_safety_wit_44 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller: Z) (larger: Z) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (column_maximum: Z)  (PreH1 : (row = (last_row + step ))) (PreH2 : (1 <= smaller_length)) (PreH3 : (smaller_length <= 500000)) (PreH4 : (1 <= larger_length)) (PreH5 : (larger_length <= 500000)) (PreH6 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH7 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH8 : (0 <= first_row)) (PreH9 : (first_row < smaller_length)) (PreH10 : (0 <= last_row)) (PreH11 : (last_row < smaller_length)) (PreH12 : (0 <= first_column)) (PreH13 : (first_column < larger_length)) (PreH14 : (0 <= last_column)) (PreH15 : (last_column < larger_length)) (PreH16 : ((step * step ) = 1)) (PreH17 : (0 <= (step * (last_row - first_row ) ))) (PreH18 : (0 <= (step * (last_column - first_column ) ))) (PreH19 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH20 : ((-1) <= row)) (PreH21 : (row <= smaller_length)) (PreH22 : ((-1) <= column)) (PreH23 : (column <= larger_length)) (PreH24 : (step = 1)) (PreH25 : (first_row <= row)) (PreH26 : (row <= (last_row + 1 ))) (PreH27 : (first_column <= column)) (PreH28 : (column <= (last_column + 1 ))) (PreH29 : (0 <= row_minimum)) (PreH30 : (row_minimum <= 1000000000)) (PreH31 : ((-1) <= column_maximum)) (PreH32 : (column_maximum < 1000000000)) (PreH33 : (column <> first_column)) (PreH34 : (column = (last_column + step ))) (PreH35 : (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum )),
  ((( &( "smaller" ) )) # Ptr  |-> smaller)
  **  ((( &( "larger" ) )) # Ptr  |-> larger)
  **  ((( &( "smaller_length" ) )) # Int  |-> smaller_length)
  **  ((( &( "larger_length" ) )) # Int  |-> larger_length)
  **  ((( &( "first_row" ) )) # Int  |-> first_row)
  **  ((( &( "first_column" ) )) # Int  |-> first_column)
  **  ((( &( "last_row" ) )) # Int  |-> last_row)
  **  ((( &( "last_column" ) )) # Int  |-> last_column)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "row_minimum" ) )) # Int  |-> row_minimum)
  **  ((( &( "column_maximum" ) )) # Int  |-> column_maximum)
  **  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
|--
  “ ((last_column + step ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (last_column + step )) ”
.

Definition scan_less_path_safety_wit_45 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller: Z) (larger: Z) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (column_maximum: Z)  (PreH1 : (row = (last_row + step ))) (PreH2 : (1 <= smaller_length)) (PreH3 : (smaller_length <= 500000)) (PreH4 : (1 <= larger_length)) (PreH5 : (larger_length <= 500000)) (PreH6 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH7 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH8 : (0 <= first_row)) (PreH9 : (first_row < smaller_length)) (PreH10 : (0 <= last_row)) (PreH11 : (last_row < smaller_length)) (PreH12 : (0 <= first_column)) (PreH13 : (first_column < larger_length)) (PreH14 : (0 <= last_column)) (PreH15 : (last_column < larger_length)) (PreH16 : ((step * step ) = 1)) (PreH17 : (0 <= (step * (last_row - first_row ) ))) (PreH18 : (0 <= (step * (last_column - first_column ) ))) (PreH19 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH20 : ((-1) <= row)) (PreH21 : (row <= smaller_length)) (PreH22 : ((-1) <= column)) (PreH23 : (column <= larger_length)) (PreH24 : (step = 1)) (PreH25 : (first_row <= row)) (PreH26 : (row <= (last_row + 1 ))) (PreH27 : (first_column <= column)) (PreH28 : (column <= (last_column + 1 ))) (PreH29 : (0 <= row_minimum)) (PreH30 : (row_minimum <= 1000000000)) (PreH31 : ((-1) <= column_maximum)) (PreH32 : (column_maximum < 1000000000)) (PreH33 : (column <> first_column)) (PreH34 : (((@Znth Z) (column) (ys) (0)) <= row_minimum)) (PreH35 : (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum )),
  ((( &( "smaller" ) )) # Ptr  |-> smaller)
  **  ((( &( "larger" ) )) # Ptr  |-> larger)
  **  ((( &( "smaller_length" ) )) # Int  |-> smaller_length)
  **  ((( &( "larger_length" ) )) # Int  |-> larger_length)
  **  ((( &( "first_row" ) )) # Int  |-> first_row)
  **  ((( &( "first_column" ) )) # Int  |-> first_column)
  **  ((( &( "last_row" ) )) # Int  |-> last_row)
  **  ((( &( "last_column" ) )) # Int  |-> last_column)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "row_minimum" ) )) # Int  |-> row_minimum)
  **  ((( &( "column_maximum" ) )) # Int  |-> column_maximum)
  **  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
|--
  “ ((last_column + step ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (last_column + step )) ”
.

Definition scan_less_path_safety_wit_46 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller: Z) (larger: Z) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (column_maximum: Z)  (PreH1 : (row = (last_row + step ))) (PreH2 : (1 <= smaller_length)) (PreH3 : (smaller_length <= 500000)) (PreH4 : (1 <= larger_length)) (PreH5 : (larger_length <= 500000)) (PreH6 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH7 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH8 : (0 <= first_row)) (PreH9 : (first_row < smaller_length)) (PreH10 : (0 <= last_row)) (PreH11 : (last_row < smaller_length)) (PreH12 : (0 <= first_column)) (PreH13 : (first_column < larger_length)) (PreH14 : (0 <= last_column)) (PreH15 : (last_column < larger_length)) (PreH16 : ((step * step ) = 1)) (PreH17 : (0 <= (step * (last_row - first_row ) ))) (PreH18 : (0 <= (step * (last_column - first_column ) ))) (PreH19 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH20 : ((-1) <= row)) (PreH21 : (row <= smaller_length)) (PreH22 : ((-1) <= column)) (PreH23 : (column <= larger_length)) (PreH24 : (step = (-1))) (PreH25 : (first_row >= row)) (PreH26 : (row >= (last_row - 1 ))) (PreH27 : (first_column >= column)) (PreH28 : (column >= (last_column - 1 ))) (PreH29 : (0 <= row_minimum)) (PreH30 : (row_minimum <= 1000000000)) (PreH31 : ((-1) <= column_maximum)) (PreH32 : (column_maximum < 1000000000)) (PreH33 : (column <> first_column)) (PreH34 : (column = (last_column + step ))) (PreH35 : (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum )),
  ((( &( "smaller" ) )) # Ptr  |-> smaller)
  **  ((( &( "larger" ) )) # Ptr  |-> larger)
  **  ((( &( "smaller_length" ) )) # Int  |-> smaller_length)
  **  ((( &( "larger_length" ) )) # Int  |-> larger_length)
  **  ((( &( "first_row" ) )) # Int  |-> first_row)
  **  ((( &( "first_column" ) )) # Int  |-> first_column)
  **  ((( &( "last_row" ) )) # Int  |-> last_row)
  **  ((( &( "last_column" ) )) # Int  |-> last_column)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "row_minimum" ) )) # Int  |-> row_minimum)
  **  ((( &( "column_maximum" ) )) # Int  |-> column_maximum)
  **  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
|--
  “ ((last_column + step ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (last_column + step )) ”
.

Definition scan_less_path_safety_wit_47 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller: Z) (larger: Z) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (column_maximum: Z)  (PreH1 : (row = (last_row + step ))) (PreH2 : (1 <= smaller_length)) (PreH3 : (smaller_length <= 500000)) (PreH4 : (1 <= larger_length)) (PreH5 : (larger_length <= 500000)) (PreH6 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH7 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH8 : (0 <= first_row)) (PreH9 : (first_row < smaller_length)) (PreH10 : (0 <= last_row)) (PreH11 : (last_row < smaller_length)) (PreH12 : (0 <= first_column)) (PreH13 : (first_column < larger_length)) (PreH14 : (0 <= last_column)) (PreH15 : (last_column < larger_length)) (PreH16 : ((step * step ) = 1)) (PreH17 : (0 <= (step * (last_row - first_row ) ))) (PreH18 : (0 <= (step * (last_column - first_column ) ))) (PreH19 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH20 : ((-1) <= row)) (PreH21 : (row <= smaller_length)) (PreH22 : ((-1) <= column)) (PreH23 : (column <= larger_length)) (PreH24 : (step = (-1))) (PreH25 : (first_row >= row)) (PreH26 : (row >= (last_row - 1 ))) (PreH27 : (first_column >= column)) (PreH28 : (column >= (last_column - 1 ))) (PreH29 : (0 <= row_minimum)) (PreH30 : (row_minimum <= 1000000000)) (PreH31 : ((-1) <= column_maximum)) (PreH32 : (column_maximum < 1000000000)) (PreH33 : (column <> first_column)) (PreH34 : (((@Znth Z) (column) (ys) (0)) <= row_minimum)) (PreH35 : (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum )),
  ((( &( "smaller" ) )) # Ptr  |-> smaller)
  **  ((( &( "larger" ) )) # Ptr  |-> larger)
  **  ((( &( "smaller_length" ) )) # Int  |-> smaller_length)
  **  ((( &( "larger_length" ) )) # Int  |-> larger_length)
  **  ((( &( "first_row" ) )) # Int  |-> first_row)
  **  ((( &( "first_column" ) )) # Int  |-> first_column)
  **  ((( &( "last_row" ) )) # Int  |-> last_row)
  **  ((( &( "last_column" ) )) # Int  |-> last_column)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "row_minimum" ) )) # Int  |-> row_minimum)
  **  ((( &( "column_maximum" ) )) # Int  |-> column_maximum)
  **  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
|--
  “ ((last_column + step ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (last_column + step )) ”
.

Definition scan_less_path_safety_wit_48 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller: Z) (larger: Z) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (column_maximum: Z)  (PreH1 : (row = (last_row + step ))) (PreH2 : (1 <= smaller_length)) (PreH3 : (smaller_length <= 500000)) (PreH4 : (1 <= larger_length)) (PreH5 : (larger_length <= 500000)) (PreH6 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH7 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH8 : (0 <= first_row)) (PreH9 : (first_row < smaller_length)) (PreH10 : (0 <= last_row)) (PreH11 : (last_row < smaller_length)) (PreH12 : (0 <= first_column)) (PreH13 : (first_column < larger_length)) (PreH14 : (0 <= last_column)) (PreH15 : (last_column < larger_length)) (PreH16 : ((step * step ) = 1)) (PreH17 : (0 <= (step * (last_row - first_row ) ))) (PreH18 : (0 <= (step * (last_column - first_column ) ))) (PreH19 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH20 : ((-1) <= row)) (PreH21 : (row <= smaller_length)) (PreH22 : ((-1) <= column)) (PreH23 : (column <= larger_length)) (PreH24 : (step = (-1))) (PreH25 : (first_row >= row)) (PreH26 : (row >= (last_row - 1 ))) (PreH27 : (first_column >= column)) (PreH28 : (column >= (last_column - 1 ))) (PreH29 : (0 <= row_minimum)) (PreH30 : (row_minimum <= 1000000000)) (PreH31 : ((-1) <= column_maximum)) (PreH32 : (column_maximum < 1000000000)) (PreH33 : (row = first_row)) (PreH34 : (column = (last_column + step ))) (PreH35 : (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum )),
  ((( &( "smaller" ) )) # Ptr  |-> smaller)
  **  ((( &( "larger" ) )) # Ptr  |-> larger)
  **  ((( &( "smaller_length" ) )) # Int  |-> smaller_length)
  **  ((( &( "larger_length" ) )) # Int  |-> larger_length)
  **  ((( &( "first_row" ) )) # Int  |-> first_row)
  **  ((( &( "first_column" ) )) # Int  |-> first_column)
  **  ((( &( "last_row" ) )) # Int  |-> last_row)
  **  ((( &( "last_column" ) )) # Int  |-> last_column)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "row_minimum" ) )) # Int  |-> row_minimum)
  **  ((( &( "column_maximum" ) )) # Int  |-> column_maximum)
  **  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
|--
  “ ((last_column + step ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (last_column + step )) ”
.

Definition scan_less_path_safety_wit_49 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller: Z) (larger: Z) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (column_maximum: Z)  (PreH1 : (row = (last_row + step ))) (PreH2 : (1 <= smaller_length)) (PreH3 : (smaller_length <= 500000)) (PreH4 : (1 <= larger_length)) (PreH5 : (larger_length <= 500000)) (PreH6 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH7 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH8 : (0 <= first_row)) (PreH9 : (first_row < smaller_length)) (PreH10 : (0 <= last_row)) (PreH11 : (last_row < smaller_length)) (PreH12 : (0 <= first_column)) (PreH13 : (first_column < larger_length)) (PreH14 : (0 <= last_column)) (PreH15 : (last_column < larger_length)) (PreH16 : ((step * step ) = 1)) (PreH17 : (0 <= (step * (last_row - first_row ) ))) (PreH18 : (0 <= (step * (last_column - first_column ) ))) (PreH19 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH20 : ((-1) <= row)) (PreH21 : (row <= smaller_length)) (PreH22 : ((-1) <= column)) (PreH23 : (column <= larger_length)) (PreH24 : (step = (-1))) (PreH25 : (first_row >= row)) (PreH26 : (row >= (last_row - 1 ))) (PreH27 : (first_column >= column)) (PreH28 : (column >= (last_column - 1 ))) (PreH29 : (0 <= row_minimum)) (PreH30 : (row_minimum <= 1000000000)) (PreH31 : ((-1) <= column_maximum)) (PreH32 : (column_maximum < 1000000000)) (PreH33 : (row = first_row)) (PreH34 : (((@Znth Z) (column) (ys) (0)) <= row_minimum)) (PreH35 : (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum )),
  ((( &( "smaller" ) )) # Ptr  |-> smaller)
  **  ((( &( "larger" ) )) # Ptr  |-> larger)
  **  ((( &( "smaller_length" ) )) # Int  |-> smaller_length)
  **  ((( &( "larger_length" ) )) # Int  |-> larger_length)
  **  ((( &( "first_row" ) )) # Int  |-> first_row)
  **  ((( &( "first_column" ) )) # Int  |-> first_column)
  **  ((( &( "last_row" ) )) # Int  |-> last_row)
  **  ((( &( "last_column" ) )) # Int  |-> last_column)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "row_minimum" ) )) # Int  |-> row_minimum)
  **  ((( &( "column_maximum" ) )) # Int  |-> column_maximum)
  **  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
|--
  “ ((last_column + step ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (last_column + step )) ”
.

Definition scan_less_path_safety_wit_50 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller: Z) (larger: Z) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (column_maximum: Z)  (PreH1 : (column <> (last_column + step ))) (PreH2 : (row = (last_row + step ))) (PreH3 : (1 <= smaller_length)) (PreH4 : (smaller_length <= 500000)) (PreH5 : (1 <= larger_length)) (PreH6 : (larger_length <= 500000)) (PreH7 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH9 : (0 <= first_row)) (PreH10 : (first_row < smaller_length)) (PreH11 : (0 <= last_row)) (PreH12 : (last_row < smaller_length)) (PreH13 : (0 <= first_column)) (PreH14 : (first_column < larger_length)) (PreH15 : (0 <= last_column)) (PreH16 : (last_column < larger_length)) (PreH17 : ((step * step ) = 1)) (PreH18 : (0 <= (step * (last_row - first_row ) ))) (PreH19 : (0 <= (step * (last_column - first_column ) ))) (PreH20 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH21 : ((-1) <= row)) (PreH22 : (row <= smaller_length)) (PreH23 : ((-1) <= column)) (PreH24 : (column <= larger_length)) (PreH25 : (step = (-1))) (PreH26 : (first_row >= row)) (PreH27 : (row >= (last_row - 1 ))) (PreH28 : (first_column >= column)) (PreH29 : (column >= (last_column - 1 ))) (PreH30 : (0 <= row_minimum)) (PreH31 : (row_minimum <= 1000000000)) (PreH32 : ((-1) <= column_maximum)) (PreH33 : (column_maximum < 1000000000)) (PreH34 : (row = first_row)) (PreH35 : (column = (last_column + step ))) (PreH36 : (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum )),
  ((( &( "smaller" ) )) # Ptr  |-> smaller)
  **  ((( &( "larger" ) )) # Ptr  |-> larger)
  **  ((( &( "smaller_length" ) )) # Int  |-> smaller_length)
  **  ((( &( "larger_length" ) )) # Int  |-> larger_length)
  **  ((( &( "first_row" ) )) # Int  |-> first_row)
  **  ((( &( "first_column" ) )) # Int  |-> first_column)
  **  ((( &( "last_row" ) )) # Int  |-> last_row)
  **  ((( &( "last_column" ) )) # Int  |-> last_column)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "row_minimum" ) )) # Int  |-> row_minimum)
  **  ((( &( "column_maximum" ) )) # Int  |-> column_maximum)
  **  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
|--
  “ False ”
.

Definition scan_less_path_safety_wit_51 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller: Z) (larger: Z) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (column_maximum: Z)  (PreH1 : (column <> (last_column + step ))) (PreH2 : (row = (last_row + step ))) (PreH3 : (1 <= smaller_length)) (PreH4 : (smaller_length <= 500000)) (PreH5 : (1 <= larger_length)) (PreH6 : (larger_length <= 500000)) (PreH7 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH9 : (0 <= first_row)) (PreH10 : (first_row < smaller_length)) (PreH11 : (0 <= last_row)) (PreH12 : (last_row < smaller_length)) (PreH13 : (0 <= first_column)) (PreH14 : (first_column < larger_length)) (PreH15 : (0 <= last_column)) (PreH16 : (last_column < larger_length)) (PreH17 : ((step * step ) = 1)) (PreH18 : (0 <= (step * (last_row - first_row ) ))) (PreH19 : (0 <= (step * (last_column - first_column ) ))) (PreH20 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH21 : ((-1) <= row)) (PreH22 : (row <= smaller_length)) (PreH23 : ((-1) <= column)) (PreH24 : (column <= larger_length)) (PreH25 : (step = (-1))) (PreH26 : (first_row >= row)) (PreH27 : (row >= (last_row - 1 ))) (PreH28 : (first_column >= column)) (PreH29 : (column >= (last_column - 1 ))) (PreH30 : (0 <= row_minimum)) (PreH31 : (row_minimum <= 1000000000)) (PreH32 : ((-1) <= column_maximum)) (PreH33 : (column_maximum < 1000000000)) (PreH34 : (column <> first_column)) (PreH35 : (column = (last_column + step ))) (PreH36 : (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum )),
  ((( &( "smaller" ) )) # Ptr  |-> smaller)
  **  ((( &( "larger" ) )) # Ptr  |-> larger)
  **  ((( &( "smaller_length" ) )) # Int  |-> smaller_length)
  **  ((( &( "larger_length" ) )) # Int  |-> larger_length)
  **  ((( &( "first_row" ) )) # Int  |-> first_row)
  **  ((( &( "first_column" ) )) # Int  |-> first_column)
  **  ((( &( "last_row" ) )) # Int  |-> last_row)
  **  ((( &( "last_column" ) )) # Int  |-> last_column)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "row_minimum" ) )) # Int  |-> row_minimum)
  **  ((( &( "column_maximum" ) )) # Int  |-> column_maximum)
  **  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
|--
  “ False ”
.

Definition scan_less_path_safety_wit_52 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller: Z) (larger: Z) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (column_maximum: Z)  (PreH1 : (column <> (last_column + step ))) (PreH2 : (row = (last_row + step ))) (PreH3 : (1 <= smaller_length)) (PreH4 : (smaller_length <= 500000)) (PreH5 : (1 <= larger_length)) (PreH6 : (larger_length <= 500000)) (PreH7 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH9 : (0 <= first_row)) (PreH10 : (first_row < smaller_length)) (PreH11 : (0 <= last_row)) (PreH12 : (last_row < smaller_length)) (PreH13 : (0 <= first_column)) (PreH14 : (first_column < larger_length)) (PreH15 : (0 <= last_column)) (PreH16 : (last_column < larger_length)) (PreH17 : ((step * step ) = 1)) (PreH18 : (0 <= (step * (last_row - first_row ) ))) (PreH19 : (0 <= (step * (last_column - first_column ) ))) (PreH20 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH21 : ((-1) <= row)) (PreH22 : (row <= smaller_length)) (PreH23 : ((-1) <= column)) (PreH24 : (column <= larger_length)) (PreH25 : (step = 1)) (PreH26 : (first_row <= row)) (PreH27 : (row <= (last_row + 1 ))) (PreH28 : (first_column <= column)) (PreH29 : (column <= (last_column + 1 ))) (PreH30 : (0 <= row_minimum)) (PreH31 : (row_minimum <= 1000000000)) (PreH32 : ((-1) <= column_maximum)) (PreH33 : (column_maximum < 1000000000)) (PreH34 : (column <> first_column)) (PreH35 : (column = (last_column + step ))) (PreH36 : (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum )),
  ((( &( "smaller" ) )) # Ptr  |-> smaller)
  **  ((( &( "larger" ) )) # Ptr  |-> larger)
  **  ((( &( "smaller_length" ) )) # Int  |-> smaller_length)
  **  ((( &( "larger_length" ) )) # Int  |-> larger_length)
  **  ((( &( "first_row" ) )) # Int  |-> first_row)
  **  ((( &( "first_column" ) )) # Int  |-> first_column)
  **  ((( &( "last_row" ) )) # Int  |-> last_row)
  **  ((( &( "last_column" ) )) # Int  |-> last_column)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "row_minimum" ) )) # Int  |-> row_minimum)
  **  ((( &( "column_maximum" ) )) # Int  |-> column_maximum)
  **  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
|--
  “ False ”
.

Definition scan_less_path_entail_wit_1 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller: Z) (larger: Z) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z)  (PreH1 : (1 <= smaller_length)) (PreH2 : (smaller_length <= 500000)) (PreH3 : (1 <= larger_length)) (PreH4 : (larger_length <= 500000)) (PreH5 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH6 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH7 : (0 <= first_row)) (PreH8 : (first_row < smaller_length)) (PreH9 : (0 <= last_row)) (PreH10 : (last_row < smaller_length)) (PreH11 : (0 <= first_column)) (PreH12 : (first_column < larger_length)) (PreH13 : (0 <= last_column)) (PreH14 : (last_column < larger_length)) (PreH15 : ((step * step ) = 1)) (PreH16 : (0 <= (step * (last_row - first_row ) ))) (PreH17 : (0 <= (step * (last_column - first_column ) ))) (PreH18 : (DirectedExtremum xs smaller_length (-1) last_row )),
  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
|--
  (“ (1 <= smaller_length) ”
  &&  “ (smaller_length <= 500000) ”
  &&  “ (1 <= larger_length) ”
  &&  “ (larger_length <= 500000) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000))) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000))) ”
  &&  “ (0 <= first_row) ”
  &&  “ (first_row < smaller_length) ”
  &&  “ (0 <= last_row) ”
  &&  “ (last_row < smaller_length) ”
  &&  “ (0 <= first_column) ”
  &&  “ (first_column < larger_length) ”
  &&  “ (0 <= last_column) ”
  &&  “ (last_column < larger_length) ”
  &&  “ ((step * step ) = 1) ”
  &&  “ (0 <= (step * (last_row - first_row ) )) ”
  &&  “ (0 <= (step * (last_column - first_column ) )) ”
  &&  “ (DirectedExtremum xs smaller_length (-1) last_row ) ”
  &&  “ ((-1) <= first_row) ”
  &&  “ (first_row <= smaller_length) ”
  &&  “ ((-1) <= first_column) ”
  &&  “ (first_column <= larger_length) ”
  &&  “ (step = (-1)) ”
  &&  “ (first_row >= first_row) ”
  &&  “ (first_row >= (last_row - 1 )) ”
  &&  “ (first_column >= first_column) ”
  &&  “ (first_column >= (last_column - 1 )) ”
  &&  “ (0 <= 1000000000) ”
  &&  “ (1000000000 <= 1000000000) ”
  &&  “ ((-1) <= (-1)) ”
  &&  “ ((-1) < 1000000000) ”
  &&  “ (first_row = first_row) ”
  &&  “ (((@Znth Z) (first_column) (ys) (0)) <= 1000000000) ”
  &&  “ (AlignmentFrontier xs ys first_row first_column first_row first_column step 1000000000 (-1) ) ”
  &&  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys ))
  ||
  (“ (1 <= smaller_length) ”
  &&  “ (smaller_length <= 500000) ”
  &&  “ (1 <= larger_length) ”
  &&  “ (larger_length <= 500000) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000))) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000))) ”
  &&  “ (0 <= first_row) ”
  &&  “ (first_row < smaller_length) ”
  &&  “ (0 <= last_row) ”
  &&  “ (last_row < smaller_length) ”
  &&  “ (0 <= first_column) ”
  &&  “ (first_column < larger_length) ”
  &&  “ (0 <= last_column) ”
  &&  “ (last_column < larger_length) ”
  &&  “ ((step * step ) = 1) ”
  &&  “ (0 <= (step * (last_row - first_row ) )) ”
  &&  “ (0 <= (step * (last_column - first_column ) )) ”
  &&  “ (DirectedExtremum xs smaller_length (-1) last_row ) ”
  &&  “ ((-1) <= first_row) ”
  &&  “ (first_row <= smaller_length) ”
  &&  “ ((-1) <= first_column) ”
  &&  “ (first_column <= larger_length) ”
  &&  “ (step = (-1)) ”
  &&  “ (first_row >= first_row) ”
  &&  “ (first_row >= (last_row - 1 )) ”
  &&  “ (first_column >= first_column) ”
  &&  “ (first_column >= (last_column - 1 )) ”
  &&  “ (0 <= 1000000000) ”
  &&  “ (1000000000 <= 1000000000) ”
  &&  “ ((-1) <= (-1)) ”
  &&  “ ((-1) < 1000000000) ”
  &&  “ (first_row = first_row) ”
  &&  “ (first_column = (last_column + step )) ”
  &&  “ (AlignmentFrontier xs ys first_row first_column first_row first_column step 1000000000 (-1) ) ”
  &&  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys ))
  ||
  (“ (1 <= smaller_length) ”
  &&  “ (smaller_length <= 500000) ”
  &&  “ (1 <= larger_length) ”
  &&  “ (larger_length <= 500000) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000))) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000))) ”
  &&  “ (0 <= first_row) ”
  &&  “ (first_row < smaller_length) ”
  &&  “ (0 <= last_row) ”
  &&  “ (last_row < smaller_length) ”
  &&  “ (0 <= first_column) ”
  &&  “ (first_column < larger_length) ”
  &&  “ (0 <= last_column) ”
  &&  “ (last_column < larger_length) ”
  &&  “ ((step * step ) = 1) ”
  &&  “ (0 <= (step * (last_row - first_row ) )) ”
  &&  “ (0 <= (step * (last_column - first_column ) )) ”
  &&  “ (DirectedExtremum xs smaller_length (-1) last_row ) ”
  &&  “ ((-1) <= first_row) ”
  &&  “ (first_row <= smaller_length) ”
  &&  “ ((-1) <= first_column) ”
  &&  “ (first_column <= larger_length) ”
  &&  “ (step = 1) ”
  &&  “ (first_row <= first_row) ”
  &&  “ (first_row <= (last_row + 1 )) ”
  &&  “ (first_column <= first_column) ”
  &&  “ (first_column <= (last_column + 1 )) ”
  &&  “ (0 <= 1000000000) ”
  &&  “ (1000000000 <= 1000000000) ”
  &&  “ ((-1) <= (-1)) ”
  &&  “ ((-1) < 1000000000) ”
  &&  “ (first_row = first_row) ”
  &&  “ (((@Znth Z) (first_column) (ys) (0)) <= 1000000000) ”
  &&  “ (AlignmentFrontier xs ys first_row first_column first_row first_column step 1000000000 (-1) ) ”
  &&  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys ))
.

Definition scan_less_path_entail_wit_2_1 :=
(
forall (xs: (@list Z)) (ys: (@list Z)) (smaller: Z) (larger: Z) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (column_maximum: Z)  (PreH1 : ((Znth row xs 0) < row_minimum)) (PreH2 : (row <> (last_row + step ))) (PreH3 : (1 <= smaller_length)) (PreH4 : (smaller_length <= 500000)) (PreH5 : (1 <= larger_length)) (PreH6 : (larger_length <= 500000)) (PreH7 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH9 : (0 <= first_row)) (PreH10 : (first_row < smaller_length)) (PreH11 : (0 <= last_row)) (PreH12 : (last_row < smaller_length)) (PreH13 : (0 <= first_column)) (PreH14 : (first_column < larger_length)) (PreH15 : (0 <= last_column)) (PreH16 : (last_column < larger_length)) (PreH17 : ((step * step ) = 1)) (PreH18 : (0 <= (step * (last_row - first_row ) ))) (PreH19 : (0 <= (step * (last_column - first_column ) ))) (PreH20 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH21 : ((-1) <= row)) (PreH22 : (row <= smaller_length)) (PreH23 : ((-1) <= column)) (PreH24 : (column <= larger_length)) (PreH25 : (step = (-1))) (PreH26 : (first_row >= row)) (PreH27 : (row >= (last_row - 1 ))) (PreH28 : (first_column >= column)) (PreH29 : (column >= (last_column - 1 ))) (PreH30 : (0 <= row_minimum)) (PreH31 : (row_minimum <= 1000000000)) (PreH32 : ((-1) <= column_maximum)) (PreH33 : (column_maximum < 1000000000)) (PreH34 : (row = first_row)) (PreH35 : (((@Znth Z) (column) (ys) (0)) <= row_minimum)) (PreH36 : (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum )),
  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
|--
  “ (1 <= smaller_length) ”
  &&  “ (smaller_length <= 500000) ”
  &&  “ (1 <= larger_length) ”
  &&  “ (larger_length <= 500000) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000))) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000))) ”
  &&  “ (0 <= first_row) ”
  &&  “ (first_row < smaller_length) ”
  &&  “ (0 <= last_row) ”
  &&  “ (last_row < smaller_length) ”
  &&  “ (0 <= first_column) ”
  &&  “ (first_column < larger_length) ”
  &&  “ (0 <= last_column) ”
  &&  “ (last_column < larger_length) ”
  &&  “ ((step * step ) = 1) ”
  &&  “ (0 <= (step * (last_row - first_row ) )) ”
  &&  “ (0 <= (step * (last_column - first_column ) )) ”
  &&  “ (DirectedExtremum xs smaller_length (-1) last_row ) ”
  &&  “ ((-1) <= row) ”
  &&  “ (row <= smaller_length) ”
  &&  “ ((-1) <= column) ”
  &&  “ (column <= larger_length) ”
  &&  “ (step = (-1)) ”
  &&  “ (first_row >= row) ”
  &&  “ (row >= last_row) ”
  &&  “ (first_column >= column) ”
  &&  “ (column >= (last_column - 1 )) ”
  &&  “ (0 <= row) ”
  &&  “ (row < smaller_length) ”
  &&  “ ((Znth row xs 0) = (Znth row xs 0)) ”
  &&  “ ((Znth row xs 0) = ((@Znth Z) (row) (xs) (0))) ”
  &&  “ (0 <= (Znth row xs 0)) ”
  &&  “ ((Znth row xs 0) < 1000000000) ”
  &&  “ ((column = first_column) -> (row = first_row)) ”
  &&  “ ((-1) <= column_maximum) ”
  &&  “ (column_maximum < 1000000000) ”
  &&  “ (AlignmentFrontier xs ys first_row first_column (row + step ) column step (Znth row xs 0) column_maximum ) ”
  &&  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
) \/
(
forall (xs: (@list Z)) (ys: (@list Z)) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (column_maximum: Z)  (PreH1 : ((Znth row xs 0) < row_minimum)) (PreH2 : (row <> (last_row + step ))) (PreH3 : (1 <= smaller_length)) (PreH4 : (smaller_length <= 500000)) (PreH5 : (1 <= larger_length)) (PreH6 : (larger_length <= 500000)) (PreH7 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH9 : (0 <= first_row)) (PreH10 : (first_row < smaller_length)) (PreH11 : (0 <= last_row)) (PreH12 : (last_row < smaller_length)) (PreH13 : (0 <= first_column)) (PreH14 : (first_column < larger_length)) (PreH15 : (0 <= last_column)) (PreH16 : (last_column < larger_length)) (PreH17 : ((step * step ) = 1)) (PreH18 : (0 <= (step * (last_row - first_row ) ))) (PreH19 : (0 <= (step * (last_column - first_column ) ))) (PreH20 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH21 : ((-1) <= row)) (PreH22 : (row <= smaller_length)) (PreH23 : ((-1) <= column)) (PreH24 : (column <= larger_length)) (PreH25 : (step = (-1))) (PreH26 : (first_row >= row)) (PreH27 : (row >= (last_row - 1 ))) (PreH28 : (first_column >= column)) (PreH29 : (column >= (last_column - 1 ))) (PreH30 : (0 <= row_minimum)) (PreH31 : (row_minimum <= 1000000000)) (PreH32 : ((-1) <= column_maximum)) (PreH33 : (column_maximum < 1000000000)) (PreH34 : (row = first_row)) (PreH35 : (((@Znth Z) (column) (ys) (0)) <= row_minimum)) (PreH36 : (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum )),
  TT && emp 
|--
  “ (AlignmentFrontier xs ys first_row first_column (first_row + (-1) ) column (-1) (Znth first_row xs 0) column_maximum ) ”
  &&  “ (0 <= (Znth first_row xs 0)) ”
  &&  emp
).

Definition scan_less_path_entail_wit_2_1_split_goal_1 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (column_maximum: Z)  (PreH1 : ((Znth row xs 0) < row_minimum)) (PreH2 : (row <> (last_row + step ))) (PreH3 : (1 <= smaller_length)) (PreH4 : (smaller_length <= 500000)) (PreH5 : (1 <= larger_length)) (PreH6 : (larger_length <= 500000)) (PreH7 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH9 : (0 <= first_row)) (PreH10 : (first_row < smaller_length)) (PreH11 : (0 <= last_row)) (PreH12 : (last_row < smaller_length)) (PreH13 : (0 <= first_column)) (PreH14 : (first_column < larger_length)) (PreH15 : (0 <= last_column)) (PreH16 : (last_column < larger_length)) (PreH17 : ((step * step ) = 1)) (PreH18 : (0 <= (step * (last_row - first_row ) ))) (PreH19 : (0 <= (step * (last_column - first_column ) ))) (PreH20 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH21 : ((-1) <= row)) (PreH22 : (row <= smaller_length)) (PreH23 : ((-1) <= column)) (PreH24 : (column <= larger_length)) (PreH25 : (step = (-1))) (PreH26 : (first_row >= row)) (PreH27 : (row >= (last_row - 1 ))) (PreH28 : (first_column >= column)) (PreH29 : (column >= (last_column - 1 ))) (PreH30 : (0 <= row_minimum)) (PreH31 : (row_minimum <= 1000000000)) (PreH32 : ((-1) <= column_maximum)) (PreH33 : (column_maximum < 1000000000)) (PreH34 : (row = first_row)) (PreH35 : (((@Znth Z) (column) (ys) (0)) <= row_minimum)) (PreH36 : (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum )),
  (AlignmentFrontier xs ys first_row first_column (first_row + (-1) ) column (-1) (Znth first_row xs 0) column_maximum )
.

Definition scan_less_path_entail_wit_2_1_split_goal_2 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (column_maximum: Z)  (PreH1 : ((Znth row xs 0) < row_minimum)) (PreH2 : (row <> (last_row + step ))) (PreH3 : (1 <= smaller_length)) (PreH4 : (smaller_length <= 500000)) (PreH5 : (1 <= larger_length)) (PreH6 : (larger_length <= 500000)) (PreH7 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH9 : (0 <= first_row)) (PreH10 : (first_row < smaller_length)) (PreH11 : (0 <= last_row)) (PreH12 : (last_row < smaller_length)) (PreH13 : (0 <= first_column)) (PreH14 : (first_column < larger_length)) (PreH15 : (0 <= last_column)) (PreH16 : (last_column < larger_length)) (PreH17 : ((step * step ) = 1)) (PreH18 : (0 <= (step * (last_row - first_row ) ))) (PreH19 : (0 <= (step * (last_column - first_column ) ))) (PreH20 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH21 : ((-1) <= row)) (PreH22 : (row <= smaller_length)) (PreH23 : ((-1) <= column)) (PreH24 : (column <= larger_length)) (PreH25 : (step = (-1))) (PreH26 : (first_row >= row)) (PreH27 : (row >= (last_row - 1 ))) (PreH28 : (first_column >= column)) (PreH29 : (column >= (last_column - 1 ))) (PreH30 : (0 <= row_minimum)) (PreH31 : (row_minimum <= 1000000000)) (PreH32 : ((-1) <= column_maximum)) (PreH33 : (column_maximum < 1000000000)) (PreH34 : (row = first_row)) (PreH35 : (((@Znth Z) (column) (ys) (0)) <= row_minimum)) (PreH36 : (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum )),
  (0 <= (Znth first_row xs 0))
.

Definition scan_less_path_entail_wit_2_2 :=
(
forall (xs: (@list Z)) (ys: (@list Z)) (smaller: Z) (larger: Z) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (column_maximum: Z)  (PreH1 : ((Znth row xs 0) < row_minimum)) (PreH2 : (row <> (last_row + step ))) (PreH3 : (1 <= smaller_length)) (PreH4 : (smaller_length <= 500000)) (PreH5 : (1 <= larger_length)) (PreH6 : (larger_length <= 500000)) (PreH7 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH9 : (0 <= first_row)) (PreH10 : (first_row < smaller_length)) (PreH11 : (0 <= last_row)) (PreH12 : (last_row < smaller_length)) (PreH13 : (0 <= first_column)) (PreH14 : (first_column < larger_length)) (PreH15 : (0 <= last_column)) (PreH16 : (last_column < larger_length)) (PreH17 : ((step * step ) = 1)) (PreH18 : (0 <= (step * (last_row - first_row ) ))) (PreH19 : (0 <= (step * (last_column - first_column ) ))) (PreH20 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH21 : ((-1) <= row)) (PreH22 : (row <= smaller_length)) (PreH23 : ((-1) <= column)) (PreH24 : (column <= larger_length)) (PreH25 : (step = (-1))) (PreH26 : (first_row >= row)) (PreH27 : (row >= (last_row - 1 ))) (PreH28 : (first_column >= column)) (PreH29 : (column >= (last_column - 1 ))) (PreH30 : (0 <= row_minimum)) (PreH31 : (row_minimum <= 1000000000)) (PreH32 : ((-1) <= column_maximum)) (PreH33 : (column_maximum < 1000000000)) (PreH34 : (row = first_row)) (PreH35 : (column = (last_column + step ))) (PreH36 : (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum )),
  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
|--
  “ (1 <= smaller_length) ”
  &&  “ (smaller_length <= 500000) ”
  &&  “ (1 <= larger_length) ”
  &&  “ (larger_length <= 500000) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000))) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000))) ”
  &&  “ (0 <= first_row) ”
  &&  “ (first_row < smaller_length) ”
  &&  “ (0 <= last_row) ”
  &&  “ (last_row < smaller_length) ”
  &&  “ (0 <= first_column) ”
  &&  “ (first_column < larger_length) ”
  &&  “ (0 <= last_column) ”
  &&  “ (last_column < larger_length) ”
  &&  “ ((step * step ) = 1) ”
  &&  “ (0 <= (step * (last_row - first_row ) )) ”
  &&  “ (0 <= (step * (last_column - first_column ) )) ”
  &&  “ (DirectedExtremum xs smaller_length (-1) last_row ) ”
  &&  “ ((-1) <= row) ”
  &&  “ (row <= smaller_length) ”
  &&  “ ((-1) <= column) ”
  &&  “ (column <= larger_length) ”
  &&  “ (step = (-1)) ”
  &&  “ (first_row >= row) ”
  &&  “ (row >= last_row) ”
  &&  “ (first_column >= column) ”
  &&  “ (column >= (last_column - 1 )) ”
  &&  “ (0 <= row) ”
  &&  “ (row < smaller_length) ”
  &&  “ ((Znth row xs 0) = (Znth row xs 0)) ”
  &&  “ ((Znth row xs 0) = ((@Znth Z) (row) (xs) (0))) ”
  &&  “ (0 <= (Znth row xs 0)) ”
  &&  “ ((Znth row xs 0) < 1000000000) ”
  &&  “ ((column = first_column) -> (row = first_row)) ”
  &&  “ ((-1) <= column_maximum) ”
  &&  “ (column_maximum < 1000000000) ”
  &&  “ (AlignmentFrontier xs ys first_row first_column (row + step ) column step (Znth row xs 0) column_maximum ) ”
  &&  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
) \/
(
forall (xs: (@list Z)) (ys: (@list Z)) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (column_maximum: Z)  (PreH1 : ((Znth row xs 0) < row_minimum)) (PreH2 : (row <> (last_row + step ))) (PreH3 : (1 <= smaller_length)) (PreH4 : (smaller_length <= 500000)) (PreH5 : (1 <= larger_length)) (PreH6 : (larger_length <= 500000)) (PreH7 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH9 : (0 <= first_row)) (PreH10 : (first_row < smaller_length)) (PreH11 : (0 <= last_row)) (PreH12 : (last_row < smaller_length)) (PreH13 : (0 <= first_column)) (PreH14 : (first_column < larger_length)) (PreH15 : (0 <= last_column)) (PreH16 : (last_column < larger_length)) (PreH17 : ((step * step ) = 1)) (PreH18 : (0 <= (step * (last_row - first_row ) ))) (PreH19 : (0 <= (step * (last_column - first_column ) ))) (PreH20 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH21 : ((-1) <= row)) (PreH22 : (row <= smaller_length)) (PreH23 : ((-1) <= column)) (PreH24 : (column <= larger_length)) (PreH25 : (step = (-1))) (PreH26 : (first_row >= row)) (PreH27 : (row >= (last_row - 1 ))) (PreH28 : (first_column >= column)) (PreH29 : (column >= (last_column - 1 ))) (PreH30 : (0 <= row_minimum)) (PreH31 : (row_minimum <= 1000000000)) (PreH32 : ((-1) <= column_maximum)) (PreH33 : (column_maximum < 1000000000)) (PreH34 : (row = first_row)) (PreH35 : (column = (last_column + step ))) (PreH36 : (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum )),
  TT && emp 
|--
  “ (AlignmentFrontier xs ys first_row first_column (first_row + (-1) ) (last_column + step ) (-1) (Znth first_row xs 0) column_maximum ) ”
  &&  “ (0 <= (Znth first_row xs 0)) ”
  &&  emp
).

Definition scan_less_path_entail_wit_2_2_split_goal_1 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (column_maximum: Z)  (PreH1 : ((Znth row xs 0) < row_minimum)) (PreH2 : (row <> (last_row + step ))) (PreH3 : (1 <= smaller_length)) (PreH4 : (smaller_length <= 500000)) (PreH5 : (1 <= larger_length)) (PreH6 : (larger_length <= 500000)) (PreH7 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH9 : (0 <= first_row)) (PreH10 : (first_row < smaller_length)) (PreH11 : (0 <= last_row)) (PreH12 : (last_row < smaller_length)) (PreH13 : (0 <= first_column)) (PreH14 : (first_column < larger_length)) (PreH15 : (0 <= last_column)) (PreH16 : (last_column < larger_length)) (PreH17 : ((step * step ) = 1)) (PreH18 : (0 <= (step * (last_row - first_row ) ))) (PreH19 : (0 <= (step * (last_column - first_column ) ))) (PreH20 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH21 : ((-1) <= row)) (PreH22 : (row <= smaller_length)) (PreH23 : ((-1) <= column)) (PreH24 : (column <= larger_length)) (PreH25 : (step = (-1))) (PreH26 : (first_row >= row)) (PreH27 : (row >= (last_row - 1 ))) (PreH28 : (first_column >= column)) (PreH29 : (column >= (last_column - 1 ))) (PreH30 : (0 <= row_minimum)) (PreH31 : (row_minimum <= 1000000000)) (PreH32 : ((-1) <= column_maximum)) (PreH33 : (column_maximum < 1000000000)) (PreH34 : (row = first_row)) (PreH35 : (column = (last_column + step ))) (PreH36 : (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum )),
  (AlignmentFrontier xs ys first_row first_column (first_row + (-1) ) (last_column + step ) (-1) (Znth first_row xs 0) column_maximum )
.

Definition scan_less_path_entail_wit_2_2_split_goal_2 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (column_maximum: Z)  (PreH1 : ((Znth row xs 0) < row_minimum)) (PreH2 : (row <> (last_row + step ))) (PreH3 : (1 <= smaller_length)) (PreH4 : (smaller_length <= 500000)) (PreH5 : (1 <= larger_length)) (PreH6 : (larger_length <= 500000)) (PreH7 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH9 : (0 <= first_row)) (PreH10 : (first_row < smaller_length)) (PreH11 : (0 <= last_row)) (PreH12 : (last_row < smaller_length)) (PreH13 : (0 <= first_column)) (PreH14 : (first_column < larger_length)) (PreH15 : (0 <= last_column)) (PreH16 : (last_column < larger_length)) (PreH17 : ((step * step ) = 1)) (PreH18 : (0 <= (step * (last_row - first_row ) ))) (PreH19 : (0 <= (step * (last_column - first_column ) ))) (PreH20 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH21 : ((-1) <= row)) (PreH22 : (row <= smaller_length)) (PreH23 : ((-1) <= column)) (PreH24 : (column <= larger_length)) (PreH25 : (step = (-1))) (PreH26 : (first_row >= row)) (PreH27 : (row >= (last_row - 1 ))) (PreH28 : (first_column >= column)) (PreH29 : (column >= (last_column - 1 ))) (PreH30 : (0 <= row_minimum)) (PreH31 : (row_minimum <= 1000000000)) (PreH32 : ((-1) <= column_maximum)) (PreH33 : (column_maximum < 1000000000)) (PreH34 : (row = first_row)) (PreH35 : (column = (last_column + step ))) (PreH36 : (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum )),
  (0 <= (Znth first_row xs 0))
.

Definition scan_less_path_entail_wit_2_3 :=
(
forall (xs: (@list Z)) (ys: (@list Z)) (smaller: Z) (larger: Z) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (column_maximum: Z)  (PreH1 : ((Znth row xs 0) < row_minimum)) (PreH2 : (row <> (last_row + step ))) (PreH3 : (1 <= smaller_length)) (PreH4 : (smaller_length <= 500000)) (PreH5 : (1 <= larger_length)) (PreH6 : (larger_length <= 500000)) (PreH7 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH9 : (0 <= first_row)) (PreH10 : (first_row < smaller_length)) (PreH11 : (0 <= last_row)) (PreH12 : (last_row < smaller_length)) (PreH13 : (0 <= first_column)) (PreH14 : (first_column < larger_length)) (PreH15 : (0 <= last_column)) (PreH16 : (last_column < larger_length)) (PreH17 : ((step * step ) = 1)) (PreH18 : (0 <= (step * (last_row - first_row ) ))) (PreH19 : (0 <= (step * (last_column - first_column ) ))) (PreH20 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH21 : ((-1) <= row)) (PreH22 : (row <= smaller_length)) (PreH23 : ((-1) <= column)) (PreH24 : (column <= larger_length)) (PreH25 : (step = (-1))) (PreH26 : (first_row >= row)) (PreH27 : (row >= (last_row - 1 ))) (PreH28 : (first_column >= column)) (PreH29 : (column >= (last_column - 1 ))) (PreH30 : (0 <= row_minimum)) (PreH31 : (row_minimum <= 1000000000)) (PreH32 : ((-1) <= column_maximum)) (PreH33 : (column_maximum < 1000000000)) (PreH34 : (column <> first_column)) (PreH35 : (((@Znth Z) (column) (ys) (0)) <= row_minimum)) (PreH36 : (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum )),
  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
|--
  “ (1 <= smaller_length) ”
  &&  “ (smaller_length <= 500000) ”
  &&  “ (1 <= larger_length) ”
  &&  “ (larger_length <= 500000) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000))) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000))) ”
  &&  “ (0 <= first_row) ”
  &&  “ (first_row < smaller_length) ”
  &&  “ (0 <= last_row) ”
  &&  “ (last_row < smaller_length) ”
  &&  “ (0 <= first_column) ”
  &&  “ (first_column < larger_length) ”
  &&  “ (0 <= last_column) ”
  &&  “ (last_column < larger_length) ”
  &&  “ ((step * step ) = 1) ”
  &&  “ (0 <= (step * (last_row - first_row ) )) ”
  &&  “ (0 <= (step * (last_column - first_column ) )) ”
  &&  “ (DirectedExtremum xs smaller_length (-1) last_row ) ”
  &&  “ ((-1) <= row) ”
  &&  “ (row <= smaller_length) ”
  &&  “ ((-1) <= column) ”
  &&  “ (column <= larger_length) ”
  &&  “ (step = (-1)) ”
  &&  “ (first_row >= row) ”
  &&  “ (row >= last_row) ”
  &&  “ (first_column >= column) ”
  &&  “ (column >= (last_column - 1 )) ”
  &&  “ (0 <= row) ”
  &&  “ (row < smaller_length) ”
  &&  “ ((Znth row xs 0) = (Znth row xs 0)) ”
  &&  “ ((Znth row xs 0) = ((@Znth Z) (row) (xs) (0))) ”
  &&  “ (0 <= (Znth row xs 0)) ”
  &&  “ ((Znth row xs 0) < 1000000000) ”
  &&  “ ((column = first_column) -> (row = first_row)) ”
  &&  “ ((-1) <= column_maximum) ”
  &&  “ (column_maximum < 1000000000) ”
  &&  “ (AlignmentFrontier xs ys first_row first_column (row + step ) column step (Znth row xs 0) column_maximum ) ”
  &&  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
) \/
(
forall (xs: (@list Z)) (ys: (@list Z)) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (column_maximum: Z)  (PreH1 : ((Znth row xs 0) < row_minimum)) (PreH2 : (row <> (last_row + step ))) (PreH3 : (1 <= smaller_length)) (PreH4 : (smaller_length <= 500000)) (PreH5 : (1 <= larger_length)) (PreH6 : (larger_length <= 500000)) (PreH7 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH9 : (0 <= first_row)) (PreH10 : (first_row < smaller_length)) (PreH11 : (0 <= last_row)) (PreH12 : (last_row < smaller_length)) (PreH13 : (0 <= first_column)) (PreH14 : (first_column < larger_length)) (PreH15 : (0 <= last_column)) (PreH16 : (last_column < larger_length)) (PreH17 : ((step * step ) = 1)) (PreH18 : (0 <= (step * (last_row - first_row ) ))) (PreH19 : (0 <= (step * (last_column - first_column ) ))) (PreH20 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH21 : ((-1) <= row)) (PreH22 : (row <= smaller_length)) (PreH23 : ((-1) <= column)) (PreH24 : (column <= larger_length)) (PreH25 : (step = (-1))) (PreH26 : (first_row >= row)) (PreH27 : (row >= (last_row - 1 ))) (PreH28 : (first_column >= column)) (PreH29 : (column >= (last_column - 1 ))) (PreH30 : (0 <= row_minimum)) (PreH31 : (row_minimum <= 1000000000)) (PreH32 : ((-1) <= column_maximum)) (PreH33 : (column_maximum < 1000000000)) (PreH34 : (column <> first_column)) (PreH35 : (((@Znth Z) (column) (ys) (0)) <= row_minimum)) (PreH36 : (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum )),
  TT && emp 
|--
  “ (AlignmentFrontier xs ys first_row first_column (row + (-1) ) column (-1) (Znth row xs 0) column_maximum ) ”
  &&  “ (0 <= (Znth row xs 0)) ”
  &&  emp
).

Definition scan_less_path_entail_wit_2_3_split_goal_1 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (column_maximum: Z)  (PreH1 : ((Znth row xs 0) < row_minimum)) (PreH2 : (row <> (last_row + step ))) (PreH3 : (1 <= smaller_length)) (PreH4 : (smaller_length <= 500000)) (PreH5 : (1 <= larger_length)) (PreH6 : (larger_length <= 500000)) (PreH7 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH9 : (0 <= first_row)) (PreH10 : (first_row < smaller_length)) (PreH11 : (0 <= last_row)) (PreH12 : (last_row < smaller_length)) (PreH13 : (0 <= first_column)) (PreH14 : (first_column < larger_length)) (PreH15 : (0 <= last_column)) (PreH16 : (last_column < larger_length)) (PreH17 : ((step * step ) = 1)) (PreH18 : (0 <= (step * (last_row - first_row ) ))) (PreH19 : (0 <= (step * (last_column - first_column ) ))) (PreH20 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH21 : ((-1) <= row)) (PreH22 : (row <= smaller_length)) (PreH23 : ((-1) <= column)) (PreH24 : (column <= larger_length)) (PreH25 : (step = (-1))) (PreH26 : (first_row >= row)) (PreH27 : (row >= (last_row - 1 ))) (PreH28 : (first_column >= column)) (PreH29 : (column >= (last_column - 1 ))) (PreH30 : (0 <= row_minimum)) (PreH31 : (row_minimum <= 1000000000)) (PreH32 : ((-1) <= column_maximum)) (PreH33 : (column_maximum < 1000000000)) (PreH34 : (column <> first_column)) (PreH35 : (((@Znth Z) (column) (ys) (0)) <= row_minimum)) (PreH36 : (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum )),
  (AlignmentFrontier xs ys first_row first_column (row + (-1) ) column (-1) (Znth row xs 0) column_maximum )
.

Definition scan_less_path_entail_wit_2_3_split_goal_2 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (column_maximum: Z)  (PreH1 : ((Znth row xs 0) < row_minimum)) (PreH2 : (row <> (last_row + step ))) (PreH3 : (1 <= smaller_length)) (PreH4 : (smaller_length <= 500000)) (PreH5 : (1 <= larger_length)) (PreH6 : (larger_length <= 500000)) (PreH7 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH9 : (0 <= first_row)) (PreH10 : (first_row < smaller_length)) (PreH11 : (0 <= last_row)) (PreH12 : (last_row < smaller_length)) (PreH13 : (0 <= first_column)) (PreH14 : (first_column < larger_length)) (PreH15 : (0 <= last_column)) (PreH16 : (last_column < larger_length)) (PreH17 : ((step * step ) = 1)) (PreH18 : (0 <= (step * (last_row - first_row ) ))) (PreH19 : (0 <= (step * (last_column - first_column ) ))) (PreH20 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH21 : ((-1) <= row)) (PreH22 : (row <= smaller_length)) (PreH23 : ((-1) <= column)) (PreH24 : (column <= larger_length)) (PreH25 : (step = (-1))) (PreH26 : (first_row >= row)) (PreH27 : (row >= (last_row - 1 ))) (PreH28 : (first_column >= column)) (PreH29 : (column >= (last_column - 1 ))) (PreH30 : (0 <= row_minimum)) (PreH31 : (row_minimum <= 1000000000)) (PreH32 : ((-1) <= column_maximum)) (PreH33 : (column_maximum < 1000000000)) (PreH34 : (column <> first_column)) (PreH35 : (((@Znth Z) (column) (ys) (0)) <= row_minimum)) (PreH36 : (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum )),
  (0 <= (Znth row xs 0))
.

Definition scan_less_path_entail_wit_2_4 :=
(
forall (xs: (@list Z)) (ys: (@list Z)) (smaller: Z) (larger: Z) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (column_maximum: Z)  (PreH1 : ((Znth row xs 0) < row_minimum)) (PreH2 : (row <> (last_row + step ))) (PreH3 : (1 <= smaller_length)) (PreH4 : (smaller_length <= 500000)) (PreH5 : (1 <= larger_length)) (PreH6 : (larger_length <= 500000)) (PreH7 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH9 : (0 <= first_row)) (PreH10 : (first_row < smaller_length)) (PreH11 : (0 <= last_row)) (PreH12 : (last_row < smaller_length)) (PreH13 : (0 <= first_column)) (PreH14 : (first_column < larger_length)) (PreH15 : (0 <= last_column)) (PreH16 : (last_column < larger_length)) (PreH17 : ((step * step ) = 1)) (PreH18 : (0 <= (step * (last_row - first_row ) ))) (PreH19 : (0 <= (step * (last_column - first_column ) ))) (PreH20 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH21 : ((-1) <= row)) (PreH22 : (row <= smaller_length)) (PreH23 : ((-1) <= column)) (PreH24 : (column <= larger_length)) (PreH25 : (step = (-1))) (PreH26 : (first_row >= row)) (PreH27 : (row >= (last_row - 1 ))) (PreH28 : (first_column >= column)) (PreH29 : (column >= (last_column - 1 ))) (PreH30 : (0 <= row_minimum)) (PreH31 : (row_minimum <= 1000000000)) (PreH32 : ((-1) <= column_maximum)) (PreH33 : (column_maximum < 1000000000)) (PreH34 : (column <> first_column)) (PreH35 : (column = (last_column + step ))) (PreH36 : (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum )),
  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
|--
  “ (1 <= smaller_length) ”
  &&  “ (smaller_length <= 500000) ”
  &&  “ (1 <= larger_length) ”
  &&  “ (larger_length <= 500000) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000))) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000))) ”
  &&  “ (0 <= first_row) ”
  &&  “ (first_row < smaller_length) ”
  &&  “ (0 <= last_row) ”
  &&  “ (last_row < smaller_length) ”
  &&  “ (0 <= first_column) ”
  &&  “ (first_column < larger_length) ”
  &&  “ (0 <= last_column) ”
  &&  “ (last_column < larger_length) ”
  &&  “ ((step * step ) = 1) ”
  &&  “ (0 <= (step * (last_row - first_row ) )) ”
  &&  “ (0 <= (step * (last_column - first_column ) )) ”
  &&  “ (DirectedExtremum xs smaller_length (-1) last_row ) ”
  &&  “ ((-1) <= row) ”
  &&  “ (row <= smaller_length) ”
  &&  “ ((-1) <= column) ”
  &&  “ (column <= larger_length) ”
  &&  “ (step = (-1)) ”
  &&  “ (first_row >= row) ”
  &&  “ (row >= last_row) ”
  &&  “ (first_column >= column) ”
  &&  “ (column >= (last_column - 1 )) ”
  &&  “ (0 <= row) ”
  &&  “ (row < smaller_length) ”
  &&  “ ((Znth row xs 0) = (Znth row xs 0)) ”
  &&  “ ((Znth row xs 0) = ((@Znth Z) (row) (xs) (0))) ”
  &&  “ (0 <= (Znth row xs 0)) ”
  &&  “ ((Znth row xs 0) < 1000000000) ”
  &&  “ ((column = first_column) -> (row = first_row)) ”
  &&  “ ((-1) <= column_maximum) ”
  &&  “ (column_maximum < 1000000000) ”
  &&  “ (AlignmentFrontier xs ys first_row first_column (row + step ) column step (Znth row xs 0) column_maximum ) ”
  &&  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
) \/
(
forall (xs: (@list Z)) (ys: (@list Z)) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (column_maximum: Z)  (PreH1 : ((Znth row xs 0) < row_minimum)) (PreH2 : (row <> (last_row + step ))) (PreH3 : (1 <= smaller_length)) (PreH4 : (smaller_length <= 500000)) (PreH5 : (1 <= larger_length)) (PreH6 : (larger_length <= 500000)) (PreH7 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH9 : (0 <= first_row)) (PreH10 : (first_row < smaller_length)) (PreH11 : (0 <= last_row)) (PreH12 : (last_row < smaller_length)) (PreH13 : (0 <= first_column)) (PreH14 : (first_column < larger_length)) (PreH15 : (0 <= last_column)) (PreH16 : (last_column < larger_length)) (PreH17 : ((step * step ) = 1)) (PreH18 : (0 <= (step * (last_row - first_row ) ))) (PreH19 : (0 <= (step * (last_column - first_column ) ))) (PreH20 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH21 : ((-1) <= row)) (PreH22 : (row <= smaller_length)) (PreH23 : ((-1) <= column)) (PreH24 : (column <= larger_length)) (PreH25 : (step = (-1))) (PreH26 : (first_row >= row)) (PreH27 : (row >= (last_row - 1 ))) (PreH28 : (first_column >= column)) (PreH29 : (column >= (last_column - 1 ))) (PreH30 : (0 <= row_minimum)) (PreH31 : (row_minimum <= 1000000000)) (PreH32 : ((-1) <= column_maximum)) (PreH33 : (column_maximum < 1000000000)) (PreH34 : (column <> first_column)) (PreH35 : (column = (last_column + step ))) (PreH36 : (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum )),
  TT && emp 
|--
  “ (AlignmentFrontier xs ys first_row first_column (row + (-1) ) (last_column + step ) (-1) (Znth row xs 0) column_maximum ) ”
  &&  “ (0 <= (Znth row xs 0)) ”
  &&  emp
).

Definition scan_less_path_entail_wit_2_4_split_goal_1 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (column_maximum: Z)  (PreH1 : ((Znth row xs 0) < row_minimum)) (PreH2 : (row <> (last_row + step ))) (PreH3 : (1 <= smaller_length)) (PreH4 : (smaller_length <= 500000)) (PreH5 : (1 <= larger_length)) (PreH6 : (larger_length <= 500000)) (PreH7 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH9 : (0 <= first_row)) (PreH10 : (first_row < smaller_length)) (PreH11 : (0 <= last_row)) (PreH12 : (last_row < smaller_length)) (PreH13 : (0 <= first_column)) (PreH14 : (first_column < larger_length)) (PreH15 : (0 <= last_column)) (PreH16 : (last_column < larger_length)) (PreH17 : ((step * step ) = 1)) (PreH18 : (0 <= (step * (last_row - first_row ) ))) (PreH19 : (0 <= (step * (last_column - first_column ) ))) (PreH20 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH21 : ((-1) <= row)) (PreH22 : (row <= smaller_length)) (PreH23 : ((-1) <= column)) (PreH24 : (column <= larger_length)) (PreH25 : (step = (-1))) (PreH26 : (first_row >= row)) (PreH27 : (row >= (last_row - 1 ))) (PreH28 : (first_column >= column)) (PreH29 : (column >= (last_column - 1 ))) (PreH30 : (0 <= row_minimum)) (PreH31 : (row_minimum <= 1000000000)) (PreH32 : ((-1) <= column_maximum)) (PreH33 : (column_maximum < 1000000000)) (PreH34 : (column <> first_column)) (PreH35 : (column = (last_column + step ))) (PreH36 : (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum )),
  (AlignmentFrontier xs ys first_row first_column (row + (-1) ) (last_column + step ) (-1) (Znth row xs 0) column_maximum )
.

Definition scan_less_path_entail_wit_2_4_split_goal_2 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (column_maximum: Z)  (PreH1 : ((Znth row xs 0) < row_minimum)) (PreH2 : (row <> (last_row + step ))) (PreH3 : (1 <= smaller_length)) (PreH4 : (smaller_length <= 500000)) (PreH5 : (1 <= larger_length)) (PreH6 : (larger_length <= 500000)) (PreH7 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH9 : (0 <= first_row)) (PreH10 : (first_row < smaller_length)) (PreH11 : (0 <= last_row)) (PreH12 : (last_row < smaller_length)) (PreH13 : (0 <= first_column)) (PreH14 : (first_column < larger_length)) (PreH15 : (0 <= last_column)) (PreH16 : (last_column < larger_length)) (PreH17 : ((step * step ) = 1)) (PreH18 : (0 <= (step * (last_row - first_row ) ))) (PreH19 : (0 <= (step * (last_column - first_column ) ))) (PreH20 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH21 : ((-1) <= row)) (PreH22 : (row <= smaller_length)) (PreH23 : ((-1) <= column)) (PreH24 : (column <= larger_length)) (PreH25 : (step = (-1))) (PreH26 : (first_row >= row)) (PreH27 : (row >= (last_row - 1 ))) (PreH28 : (first_column >= column)) (PreH29 : (column >= (last_column - 1 ))) (PreH30 : (0 <= row_minimum)) (PreH31 : (row_minimum <= 1000000000)) (PreH32 : ((-1) <= column_maximum)) (PreH33 : (column_maximum < 1000000000)) (PreH34 : (column <> first_column)) (PreH35 : (column = (last_column + step ))) (PreH36 : (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum )),
  (0 <= (Znth row xs 0))
.

Definition scan_less_path_entail_wit_2_5 :=
(
forall (xs: (@list Z)) (ys: (@list Z)) (smaller: Z) (larger: Z) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (column_maximum: Z)  (PreH1 : ((Znth row xs 0) < row_minimum)) (PreH2 : (row <> (last_row + step ))) (PreH3 : (1 <= smaller_length)) (PreH4 : (smaller_length <= 500000)) (PreH5 : (1 <= larger_length)) (PreH6 : (larger_length <= 500000)) (PreH7 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH9 : (0 <= first_row)) (PreH10 : (first_row < smaller_length)) (PreH11 : (0 <= last_row)) (PreH12 : (last_row < smaller_length)) (PreH13 : (0 <= first_column)) (PreH14 : (first_column < larger_length)) (PreH15 : (0 <= last_column)) (PreH16 : (last_column < larger_length)) (PreH17 : ((step * step ) = 1)) (PreH18 : (0 <= (step * (last_row - first_row ) ))) (PreH19 : (0 <= (step * (last_column - first_column ) ))) (PreH20 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH21 : ((-1) <= row)) (PreH22 : (row <= smaller_length)) (PreH23 : ((-1) <= column)) (PreH24 : (column <= larger_length)) (PreH25 : (step = 1)) (PreH26 : (first_row <= row)) (PreH27 : (row <= (last_row + 1 ))) (PreH28 : (first_column <= column)) (PreH29 : (column <= (last_column + 1 ))) (PreH30 : (0 <= row_minimum)) (PreH31 : (row_minimum <= 1000000000)) (PreH32 : ((-1) <= column_maximum)) (PreH33 : (column_maximum < 1000000000)) (PreH34 : (row = first_row)) (PreH35 : (((@Znth Z) (column) (ys) (0)) <= row_minimum)) (PreH36 : (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum )),
  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
|--
  “ (1 <= smaller_length) ”
  &&  “ (smaller_length <= 500000) ”
  &&  “ (1 <= larger_length) ”
  &&  “ (larger_length <= 500000) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000))) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000))) ”
  &&  “ (0 <= first_row) ”
  &&  “ (first_row < smaller_length) ”
  &&  “ (0 <= last_row) ”
  &&  “ (last_row < smaller_length) ”
  &&  “ (0 <= first_column) ”
  &&  “ (first_column < larger_length) ”
  &&  “ (0 <= last_column) ”
  &&  “ (last_column < larger_length) ”
  &&  “ ((step * step ) = 1) ”
  &&  “ (0 <= (step * (last_row - first_row ) )) ”
  &&  “ (0 <= (step * (last_column - first_column ) )) ”
  &&  “ (DirectedExtremum xs smaller_length (-1) last_row ) ”
  &&  “ ((-1) <= row) ”
  &&  “ (row <= smaller_length) ”
  &&  “ ((-1) <= column) ”
  &&  “ (column <= larger_length) ”
  &&  “ (step = 1) ”
  &&  “ (first_row <= row) ”
  &&  “ (row <= last_row) ”
  &&  “ (first_column <= column) ”
  &&  “ (column <= (last_column + 1 )) ”
  &&  “ (0 <= row) ”
  &&  “ (row < smaller_length) ”
  &&  “ ((Znth row xs 0) = (Znth row xs 0)) ”
  &&  “ ((Znth row xs 0) = ((@Znth Z) (row) (xs) (0))) ”
  &&  “ (0 <= (Znth row xs 0)) ”
  &&  “ ((Znth row xs 0) < 1000000000) ”
  &&  “ ((column = first_column) -> (row = first_row)) ”
  &&  “ ((-1) <= column_maximum) ”
  &&  “ (column_maximum < 1000000000) ”
  &&  “ (AlignmentFrontier xs ys first_row first_column (row + step ) column step (Znth row xs 0) column_maximum ) ”
  &&  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
) \/
(
forall (xs: (@list Z)) (ys: (@list Z)) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (column_maximum: Z)  (PreH1 : ((Znth row xs 0) < row_minimum)) (PreH2 : (row <> (last_row + step ))) (PreH3 : (1 <= smaller_length)) (PreH4 : (smaller_length <= 500000)) (PreH5 : (1 <= larger_length)) (PreH6 : (larger_length <= 500000)) (PreH7 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH9 : (0 <= first_row)) (PreH10 : (first_row < smaller_length)) (PreH11 : (0 <= last_row)) (PreH12 : (last_row < smaller_length)) (PreH13 : (0 <= first_column)) (PreH14 : (first_column < larger_length)) (PreH15 : (0 <= last_column)) (PreH16 : (last_column < larger_length)) (PreH17 : ((step * step ) = 1)) (PreH18 : (0 <= (step * (last_row - first_row ) ))) (PreH19 : (0 <= (step * (last_column - first_column ) ))) (PreH20 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH21 : ((-1) <= row)) (PreH22 : (row <= smaller_length)) (PreH23 : ((-1) <= column)) (PreH24 : (column <= larger_length)) (PreH25 : (step = 1)) (PreH26 : (first_row <= row)) (PreH27 : (row <= (last_row + 1 ))) (PreH28 : (first_column <= column)) (PreH29 : (column <= (last_column + 1 ))) (PreH30 : (0 <= row_minimum)) (PreH31 : (row_minimum <= 1000000000)) (PreH32 : ((-1) <= column_maximum)) (PreH33 : (column_maximum < 1000000000)) (PreH34 : (row = first_row)) (PreH35 : (((@Znth Z) (column) (ys) (0)) <= row_minimum)) (PreH36 : (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum )),
  TT && emp 
|--
  “ (AlignmentFrontier xs ys first_row first_column (first_row + 1 ) column 1 (Znth first_row xs 0) column_maximum ) ”
  &&  “ (0 <= (Znth first_row xs 0)) ”
  &&  emp
).

Definition scan_less_path_entail_wit_2_5_split_goal_1 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (column_maximum: Z)  (PreH1 : ((Znth row xs 0) < row_minimum)) (PreH2 : (row <> (last_row + step ))) (PreH3 : (1 <= smaller_length)) (PreH4 : (smaller_length <= 500000)) (PreH5 : (1 <= larger_length)) (PreH6 : (larger_length <= 500000)) (PreH7 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH9 : (0 <= first_row)) (PreH10 : (first_row < smaller_length)) (PreH11 : (0 <= last_row)) (PreH12 : (last_row < smaller_length)) (PreH13 : (0 <= first_column)) (PreH14 : (first_column < larger_length)) (PreH15 : (0 <= last_column)) (PreH16 : (last_column < larger_length)) (PreH17 : ((step * step ) = 1)) (PreH18 : (0 <= (step * (last_row - first_row ) ))) (PreH19 : (0 <= (step * (last_column - first_column ) ))) (PreH20 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH21 : ((-1) <= row)) (PreH22 : (row <= smaller_length)) (PreH23 : ((-1) <= column)) (PreH24 : (column <= larger_length)) (PreH25 : (step = 1)) (PreH26 : (first_row <= row)) (PreH27 : (row <= (last_row + 1 ))) (PreH28 : (first_column <= column)) (PreH29 : (column <= (last_column + 1 ))) (PreH30 : (0 <= row_minimum)) (PreH31 : (row_minimum <= 1000000000)) (PreH32 : ((-1) <= column_maximum)) (PreH33 : (column_maximum < 1000000000)) (PreH34 : (row = first_row)) (PreH35 : (((@Znth Z) (column) (ys) (0)) <= row_minimum)) (PreH36 : (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum )),
  (AlignmentFrontier xs ys first_row first_column (first_row + 1 ) column 1 (Znth first_row xs 0) column_maximum )
.

Definition scan_less_path_entail_wit_2_5_split_goal_2 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (column_maximum: Z)  (PreH1 : ((Znth row xs 0) < row_minimum)) (PreH2 : (row <> (last_row + step ))) (PreH3 : (1 <= smaller_length)) (PreH4 : (smaller_length <= 500000)) (PreH5 : (1 <= larger_length)) (PreH6 : (larger_length <= 500000)) (PreH7 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH9 : (0 <= first_row)) (PreH10 : (first_row < smaller_length)) (PreH11 : (0 <= last_row)) (PreH12 : (last_row < smaller_length)) (PreH13 : (0 <= first_column)) (PreH14 : (first_column < larger_length)) (PreH15 : (0 <= last_column)) (PreH16 : (last_column < larger_length)) (PreH17 : ((step * step ) = 1)) (PreH18 : (0 <= (step * (last_row - first_row ) ))) (PreH19 : (0 <= (step * (last_column - first_column ) ))) (PreH20 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH21 : ((-1) <= row)) (PreH22 : (row <= smaller_length)) (PreH23 : ((-1) <= column)) (PreH24 : (column <= larger_length)) (PreH25 : (step = 1)) (PreH26 : (first_row <= row)) (PreH27 : (row <= (last_row + 1 ))) (PreH28 : (first_column <= column)) (PreH29 : (column <= (last_column + 1 ))) (PreH30 : (0 <= row_minimum)) (PreH31 : (row_minimum <= 1000000000)) (PreH32 : ((-1) <= column_maximum)) (PreH33 : (column_maximum < 1000000000)) (PreH34 : (row = first_row)) (PreH35 : (((@Znth Z) (column) (ys) (0)) <= row_minimum)) (PreH36 : (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum )),
  (0 <= (Znth first_row xs 0))
.

Definition scan_less_path_entail_wit_2_6 :=
(
forall (xs: (@list Z)) (ys: (@list Z)) (smaller: Z) (larger: Z) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (column_maximum: Z)  (PreH1 : ((Znth row xs 0) < row_minimum)) (PreH2 : (row <> (last_row + step ))) (PreH3 : (1 <= smaller_length)) (PreH4 : (smaller_length <= 500000)) (PreH5 : (1 <= larger_length)) (PreH6 : (larger_length <= 500000)) (PreH7 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH9 : (0 <= first_row)) (PreH10 : (first_row < smaller_length)) (PreH11 : (0 <= last_row)) (PreH12 : (last_row < smaller_length)) (PreH13 : (0 <= first_column)) (PreH14 : (first_column < larger_length)) (PreH15 : (0 <= last_column)) (PreH16 : (last_column < larger_length)) (PreH17 : ((step * step ) = 1)) (PreH18 : (0 <= (step * (last_row - first_row ) ))) (PreH19 : (0 <= (step * (last_column - first_column ) ))) (PreH20 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH21 : ((-1) <= row)) (PreH22 : (row <= smaller_length)) (PreH23 : ((-1) <= column)) (PreH24 : (column <= larger_length)) (PreH25 : (step = 1)) (PreH26 : (first_row <= row)) (PreH27 : (row <= (last_row + 1 ))) (PreH28 : (first_column <= column)) (PreH29 : (column <= (last_column + 1 ))) (PreH30 : (0 <= row_minimum)) (PreH31 : (row_minimum <= 1000000000)) (PreH32 : ((-1) <= column_maximum)) (PreH33 : (column_maximum < 1000000000)) (PreH34 : (row = first_row)) (PreH35 : (column = (last_column + step ))) (PreH36 : (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum )),
  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
|--
  “ (1 <= smaller_length) ”
  &&  “ (smaller_length <= 500000) ”
  &&  “ (1 <= larger_length) ”
  &&  “ (larger_length <= 500000) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000))) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000))) ”
  &&  “ (0 <= first_row) ”
  &&  “ (first_row < smaller_length) ”
  &&  “ (0 <= last_row) ”
  &&  “ (last_row < smaller_length) ”
  &&  “ (0 <= first_column) ”
  &&  “ (first_column < larger_length) ”
  &&  “ (0 <= last_column) ”
  &&  “ (last_column < larger_length) ”
  &&  “ ((step * step ) = 1) ”
  &&  “ (0 <= (step * (last_row - first_row ) )) ”
  &&  “ (0 <= (step * (last_column - first_column ) )) ”
  &&  “ (DirectedExtremum xs smaller_length (-1) last_row ) ”
  &&  “ ((-1) <= row) ”
  &&  “ (row <= smaller_length) ”
  &&  “ ((-1) <= column) ”
  &&  “ (column <= larger_length) ”
  &&  “ (step = 1) ”
  &&  “ (first_row <= row) ”
  &&  “ (row <= last_row) ”
  &&  “ (first_column <= column) ”
  &&  “ (column <= (last_column + 1 )) ”
  &&  “ (0 <= row) ”
  &&  “ (row < smaller_length) ”
  &&  “ ((Znth row xs 0) = (Znth row xs 0)) ”
  &&  “ ((Znth row xs 0) = ((@Znth Z) (row) (xs) (0))) ”
  &&  “ (0 <= (Znth row xs 0)) ”
  &&  “ ((Znth row xs 0) < 1000000000) ”
  &&  “ ((column = first_column) -> (row = first_row)) ”
  &&  “ ((-1) <= column_maximum) ”
  &&  “ (column_maximum < 1000000000) ”
  &&  “ (AlignmentFrontier xs ys first_row first_column (row + step ) column step (Znth row xs 0) column_maximum ) ”
  &&  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
) \/
(
forall (xs: (@list Z)) (ys: (@list Z)) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (column_maximum: Z)  (PreH1 : ((Znth row xs 0) < row_minimum)) (PreH2 : (row <> (last_row + step ))) (PreH3 : (1 <= smaller_length)) (PreH4 : (smaller_length <= 500000)) (PreH5 : (1 <= larger_length)) (PreH6 : (larger_length <= 500000)) (PreH7 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH9 : (0 <= first_row)) (PreH10 : (first_row < smaller_length)) (PreH11 : (0 <= last_row)) (PreH12 : (last_row < smaller_length)) (PreH13 : (0 <= first_column)) (PreH14 : (first_column < larger_length)) (PreH15 : (0 <= last_column)) (PreH16 : (last_column < larger_length)) (PreH17 : ((step * step ) = 1)) (PreH18 : (0 <= (step * (last_row - first_row ) ))) (PreH19 : (0 <= (step * (last_column - first_column ) ))) (PreH20 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH21 : ((-1) <= row)) (PreH22 : (row <= smaller_length)) (PreH23 : ((-1) <= column)) (PreH24 : (column <= larger_length)) (PreH25 : (step = 1)) (PreH26 : (first_row <= row)) (PreH27 : (row <= (last_row + 1 ))) (PreH28 : (first_column <= column)) (PreH29 : (column <= (last_column + 1 ))) (PreH30 : (0 <= row_minimum)) (PreH31 : (row_minimum <= 1000000000)) (PreH32 : ((-1) <= column_maximum)) (PreH33 : (column_maximum < 1000000000)) (PreH34 : (row = first_row)) (PreH35 : (column = (last_column + step ))) (PreH36 : (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum )),
  TT && emp 
|--
  “ (AlignmentFrontier xs ys first_row first_column (first_row + 1 ) (last_column + step ) 1 (Znth first_row xs 0) column_maximum ) ”
  &&  “ (0 <= (Znth first_row xs 0)) ”
  &&  emp
).

Definition scan_less_path_entail_wit_2_6_split_goal_1 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (column_maximum: Z)  (PreH1 : ((Znth row xs 0) < row_minimum)) (PreH2 : (row <> (last_row + step ))) (PreH3 : (1 <= smaller_length)) (PreH4 : (smaller_length <= 500000)) (PreH5 : (1 <= larger_length)) (PreH6 : (larger_length <= 500000)) (PreH7 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH9 : (0 <= first_row)) (PreH10 : (first_row < smaller_length)) (PreH11 : (0 <= last_row)) (PreH12 : (last_row < smaller_length)) (PreH13 : (0 <= first_column)) (PreH14 : (first_column < larger_length)) (PreH15 : (0 <= last_column)) (PreH16 : (last_column < larger_length)) (PreH17 : ((step * step ) = 1)) (PreH18 : (0 <= (step * (last_row - first_row ) ))) (PreH19 : (0 <= (step * (last_column - first_column ) ))) (PreH20 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH21 : ((-1) <= row)) (PreH22 : (row <= smaller_length)) (PreH23 : ((-1) <= column)) (PreH24 : (column <= larger_length)) (PreH25 : (step = 1)) (PreH26 : (first_row <= row)) (PreH27 : (row <= (last_row + 1 ))) (PreH28 : (first_column <= column)) (PreH29 : (column <= (last_column + 1 ))) (PreH30 : (0 <= row_minimum)) (PreH31 : (row_minimum <= 1000000000)) (PreH32 : ((-1) <= column_maximum)) (PreH33 : (column_maximum < 1000000000)) (PreH34 : (row = first_row)) (PreH35 : (column = (last_column + step ))) (PreH36 : (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum )),
  (AlignmentFrontier xs ys first_row first_column (first_row + 1 ) (last_column + step ) 1 (Znth first_row xs 0) column_maximum )
.

Definition scan_less_path_entail_wit_2_6_split_goal_2 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (column_maximum: Z)  (PreH1 : ((Znth row xs 0) < row_minimum)) (PreH2 : (row <> (last_row + step ))) (PreH3 : (1 <= smaller_length)) (PreH4 : (smaller_length <= 500000)) (PreH5 : (1 <= larger_length)) (PreH6 : (larger_length <= 500000)) (PreH7 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH9 : (0 <= first_row)) (PreH10 : (first_row < smaller_length)) (PreH11 : (0 <= last_row)) (PreH12 : (last_row < smaller_length)) (PreH13 : (0 <= first_column)) (PreH14 : (first_column < larger_length)) (PreH15 : (0 <= last_column)) (PreH16 : (last_column < larger_length)) (PreH17 : ((step * step ) = 1)) (PreH18 : (0 <= (step * (last_row - first_row ) ))) (PreH19 : (0 <= (step * (last_column - first_column ) ))) (PreH20 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH21 : ((-1) <= row)) (PreH22 : (row <= smaller_length)) (PreH23 : ((-1) <= column)) (PreH24 : (column <= larger_length)) (PreH25 : (step = 1)) (PreH26 : (first_row <= row)) (PreH27 : (row <= (last_row + 1 ))) (PreH28 : (first_column <= column)) (PreH29 : (column <= (last_column + 1 ))) (PreH30 : (0 <= row_minimum)) (PreH31 : (row_minimum <= 1000000000)) (PreH32 : ((-1) <= column_maximum)) (PreH33 : (column_maximum < 1000000000)) (PreH34 : (row = first_row)) (PreH35 : (column = (last_column + step ))) (PreH36 : (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum )),
  (0 <= (Znth first_row xs 0))
.

Definition scan_less_path_entail_wit_2_7 :=
(
forall (xs: (@list Z)) (ys: (@list Z)) (smaller: Z) (larger: Z) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (column_maximum: Z)  (PreH1 : ((Znth row xs 0) < row_minimum)) (PreH2 : (row <> (last_row + step ))) (PreH3 : (1 <= smaller_length)) (PreH4 : (smaller_length <= 500000)) (PreH5 : (1 <= larger_length)) (PreH6 : (larger_length <= 500000)) (PreH7 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH9 : (0 <= first_row)) (PreH10 : (first_row < smaller_length)) (PreH11 : (0 <= last_row)) (PreH12 : (last_row < smaller_length)) (PreH13 : (0 <= first_column)) (PreH14 : (first_column < larger_length)) (PreH15 : (0 <= last_column)) (PreH16 : (last_column < larger_length)) (PreH17 : ((step * step ) = 1)) (PreH18 : (0 <= (step * (last_row - first_row ) ))) (PreH19 : (0 <= (step * (last_column - first_column ) ))) (PreH20 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH21 : ((-1) <= row)) (PreH22 : (row <= smaller_length)) (PreH23 : ((-1) <= column)) (PreH24 : (column <= larger_length)) (PreH25 : (step = 1)) (PreH26 : (first_row <= row)) (PreH27 : (row <= (last_row + 1 ))) (PreH28 : (first_column <= column)) (PreH29 : (column <= (last_column + 1 ))) (PreH30 : (0 <= row_minimum)) (PreH31 : (row_minimum <= 1000000000)) (PreH32 : ((-1) <= column_maximum)) (PreH33 : (column_maximum < 1000000000)) (PreH34 : (column <> first_column)) (PreH35 : (((@Znth Z) (column) (ys) (0)) <= row_minimum)) (PreH36 : (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum )),
  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
|--
  “ (1 <= smaller_length) ”
  &&  “ (smaller_length <= 500000) ”
  &&  “ (1 <= larger_length) ”
  &&  “ (larger_length <= 500000) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000))) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000))) ”
  &&  “ (0 <= first_row) ”
  &&  “ (first_row < smaller_length) ”
  &&  “ (0 <= last_row) ”
  &&  “ (last_row < smaller_length) ”
  &&  “ (0 <= first_column) ”
  &&  “ (first_column < larger_length) ”
  &&  “ (0 <= last_column) ”
  &&  “ (last_column < larger_length) ”
  &&  “ ((step * step ) = 1) ”
  &&  “ (0 <= (step * (last_row - first_row ) )) ”
  &&  “ (0 <= (step * (last_column - first_column ) )) ”
  &&  “ (DirectedExtremum xs smaller_length (-1) last_row ) ”
  &&  “ ((-1) <= row) ”
  &&  “ (row <= smaller_length) ”
  &&  “ ((-1) <= column) ”
  &&  “ (column <= larger_length) ”
  &&  “ (step = 1) ”
  &&  “ (first_row <= row) ”
  &&  “ (row <= last_row) ”
  &&  “ (first_column <= column) ”
  &&  “ (column <= (last_column + 1 )) ”
  &&  “ (0 <= row) ”
  &&  “ (row < smaller_length) ”
  &&  “ ((Znth row xs 0) = (Znth row xs 0)) ”
  &&  “ ((Znth row xs 0) = ((@Znth Z) (row) (xs) (0))) ”
  &&  “ (0 <= (Znth row xs 0)) ”
  &&  “ ((Znth row xs 0) < 1000000000) ”
  &&  “ ((column = first_column) -> (row = first_row)) ”
  &&  “ ((-1) <= column_maximum) ”
  &&  “ (column_maximum < 1000000000) ”
  &&  “ (AlignmentFrontier xs ys first_row first_column (row + step ) column step (Znth row xs 0) column_maximum ) ”
  &&  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
) \/
(
forall (xs: (@list Z)) (ys: (@list Z)) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (column_maximum: Z)  (PreH1 : ((Znth row xs 0) < row_minimum)) (PreH2 : (row <> (last_row + step ))) (PreH3 : (1 <= smaller_length)) (PreH4 : (smaller_length <= 500000)) (PreH5 : (1 <= larger_length)) (PreH6 : (larger_length <= 500000)) (PreH7 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH9 : (0 <= first_row)) (PreH10 : (first_row < smaller_length)) (PreH11 : (0 <= last_row)) (PreH12 : (last_row < smaller_length)) (PreH13 : (0 <= first_column)) (PreH14 : (first_column < larger_length)) (PreH15 : (0 <= last_column)) (PreH16 : (last_column < larger_length)) (PreH17 : ((step * step ) = 1)) (PreH18 : (0 <= (step * (last_row - first_row ) ))) (PreH19 : (0 <= (step * (last_column - first_column ) ))) (PreH20 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH21 : ((-1) <= row)) (PreH22 : (row <= smaller_length)) (PreH23 : ((-1) <= column)) (PreH24 : (column <= larger_length)) (PreH25 : (step = 1)) (PreH26 : (first_row <= row)) (PreH27 : (row <= (last_row + 1 ))) (PreH28 : (first_column <= column)) (PreH29 : (column <= (last_column + 1 ))) (PreH30 : (0 <= row_minimum)) (PreH31 : (row_minimum <= 1000000000)) (PreH32 : ((-1) <= column_maximum)) (PreH33 : (column_maximum < 1000000000)) (PreH34 : (column <> first_column)) (PreH35 : (((@Znth Z) (column) (ys) (0)) <= row_minimum)) (PreH36 : (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum )),
  TT && emp 
|--
  “ (AlignmentFrontier xs ys first_row first_column (row + 1 ) column 1 (Znth row xs 0) column_maximum ) ”
  &&  “ (0 <= (Znth row xs 0)) ”
  &&  emp
).

Definition scan_less_path_entail_wit_2_7_split_goal_1 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (column_maximum: Z)  (PreH1 : ((Znth row xs 0) < row_minimum)) (PreH2 : (row <> (last_row + step ))) (PreH3 : (1 <= smaller_length)) (PreH4 : (smaller_length <= 500000)) (PreH5 : (1 <= larger_length)) (PreH6 : (larger_length <= 500000)) (PreH7 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH9 : (0 <= first_row)) (PreH10 : (first_row < smaller_length)) (PreH11 : (0 <= last_row)) (PreH12 : (last_row < smaller_length)) (PreH13 : (0 <= first_column)) (PreH14 : (first_column < larger_length)) (PreH15 : (0 <= last_column)) (PreH16 : (last_column < larger_length)) (PreH17 : ((step * step ) = 1)) (PreH18 : (0 <= (step * (last_row - first_row ) ))) (PreH19 : (0 <= (step * (last_column - first_column ) ))) (PreH20 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH21 : ((-1) <= row)) (PreH22 : (row <= smaller_length)) (PreH23 : ((-1) <= column)) (PreH24 : (column <= larger_length)) (PreH25 : (step = 1)) (PreH26 : (first_row <= row)) (PreH27 : (row <= (last_row + 1 ))) (PreH28 : (first_column <= column)) (PreH29 : (column <= (last_column + 1 ))) (PreH30 : (0 <= row_minimum)) (PreH31 : (row_minimum <= 1000000000)) (PreH32 : ((-1) <= column_maximum)) (PreH33 : (column_maximum < 1000000000)) (PreH34 : (column <> first_column)) (PreH35 : (((@Znth Z) (column) (ys) (0)) <= row_minimum)) (PreH36 : (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum )),
  (AlignmentFrontier xs ys first_row first_column (row + 1 ) column 1 (Znth row xs 0) column_maximum )
.

Definition scan_less_path_entail_wit_2_7_split_goal_2 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (column_maximum: Z)  (PreH1 : ((Znth row xs 0) < row_minimum)) (PreH2 : (row <> (last_row + step ))) (PreH3 : (1 <= smaller_length)) (PreH4 : (smaller_length <= 500000)) (PreH5 : (1 <= larger_length)) (PreH6 : (larger_length <= 500000)) (PreH7 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH9 : (0 <= first_row)) (PreH10 : (first_row < smaller_length)) (PreH11 : (0 <= last_row)) (PreH12 : (last_row < smaller_length)) (PreH13 : (0 <= first_column)) (PreH14 : (first_column < larger_length)) (PreH15 : (0 <= last_column)) (PreH16 : (last_column < larger_length)) (PreH17 : ((step * step ) = 1)) (PreH18 : (0 <= (step * (last_row - first_row ) ))) (PreH19 : (0 <= (step * (last_column - first_column ) ))) (PreH20 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH21 : ((-1) <= row)) (PreH22 : (row <= smaller_length)) (PreH23 : ((-1) <= column)) (PreH24 : (column <= larger_length)) (PreH25 : (step = 1)) (PreH26 : (first_row <= row)) (PreH27 : (row <= (last_row + 1 ))) (PreH28 : (first_column <= column)) (PreH29 : (column <= (last_column + 1 ))) (PreH30 : (0 <= row_minimum)) (PreH31 : (row_minimum <= 1000000000)) (PreH32 : ((-1) <= column_maximum)) (PreH33 : (column_maximum < 1000000000)) (PreH34 : (column <> first_column)) (PreH35 : (((@Znth Z) (column) (ys) (0)) <= row_minimum)) (PreH36 : (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum )),
  (0 <= (Znth row xs 0))
.

Definition scan_less_path_entail_wit_2_8 :=
(
forall (xs: (@list Z)) (ys: (@list Z)) (smaller: Z) (larger: Z) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (column_maximum: Z)  (PreH1 : ((Znth row xs 0) < row_minimum)) (PreH2 : (row <> (last_row + step ))) (PreH3 : (1 <= smaller_length)) (PreH4 : (smaller_length <= 500000)) (PreH5 : (1 <= larger_length)) (PreH6 : (larger_length <= 500000)) (PreH7 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH9 : (0 <= first_row)) (PreH10 : (first_row < smaller_length)) (PreH11 : (0 <= last_row)) (PreH12 : (last_row < smaller_length)) (PreH13 : (0 <= first_column)) (PreH14 : (first_column < larger_length)) (PreH15 : (0 <= last_column)) (PreH16 : (last_column < larger_length)) (PreH17 : ((step * step ) = 1)) (PreH18 : (0 <= (step * (last_row - first_row ) ))) (PreH19 : (0 <= (step * (last_column - first_column ) ))) (PreH20 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH21 : ((-1) <= row)) (PreH22 : (row <= smaller_length)) (PreH23 : ((-1) <= column)) (PreH24 : (column <= larger_length)) (PreH25 : (step = 1)) (PreH26 : (first_row <= row)) (PreH27 : (row <= (last_row + 1 ))) (PreH28 : (first_column <= column)) (PreH29 : (column <= (last_column + 1 ))) (PreH30 : (0 <= row_minimum)) (PreH31 : (row_minimum <= 1000000000)) (PreH32 : ((-1) <= column_maximum)) (PreH33 : (column_maximum < 1000000000)) (PreH34 : (column <> first_column)) (PreH35 : (column = (last_column + step ))) (PreH36 : (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum )),
  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
|--
  “ (1 <= smaller_length) ”
  &&  “ (smaller_length <= 500000) ”
  &&  “ (1 <= larger_length) ”
  &&  “ (larger_length <= 500000) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000))) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000))) ”
  &&  “ (0 <= first_row) ”
  &&  “ (first_row < smaller_length) ”
  &&  “ (0 <= last_row) ”
  &&  “ (last_row < smaller_length) ”
  &&  “ (0 <= first_column) ”
  &&  “ (first_column < larger_length) ”
  &&  “ (0 <= last_column) ”
  &&  “ (last_column < larger_length) ”
  &&  “ ((step * step ) = 1) ”
  &&  “ (0 <= (step * (last_row - first_row ) )) ”
  &&  “ (0 <= (step * (last_column - first_column ) )) ”
  &&  “ (DirectedExtremum xs smaller_length (-1) last_row ) ”
  &&  “ ((-1) <= row) ”
  &&  “ (row <= smaller_length) ”
  &&  “ ((-1) <= column) ”
  &&  “ (column <= larger_length) ”
  &&  “ (step = 1) ”
  &&  “ (first_row <= row) ”
  &&  “ (row <= last_row) ”
  &&  “ (first_column <= column) ”
  &&  “ (column <= (last_column + 1 )) ”
  &&  “ (0 <= row) ”
  &&  “ (row < smaller_length) ”
  &&  “ ((Znth row xs 0) = (Znth row xs 0)) ”
  &&  “ ((Znth row xs 0) = ((@Znth Z) (row) (xs) (0))) ”
  &&  “ (0 <= (Znth row xs 0)) ”
  &&  “ ((Znth row xs 0) < 1000000000) ”
  &&  “ ((column = first_column) -> (row = first_row)) ”
  &&  “ ((-1) <= column_maximum) ”
  &&  “ (column_maximum < 1000000000) ”
  &&  “ (AlignmentFrontier xs ys first_row first_column (row + step ) column step (Znth row xs 0) column_maximum ) ”
  &&  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
) \/
(
forall (xs: (@list Z)) (ys: (@list Z)) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (column_maximum: Z)  (PreH1 : ((Znth row xs 0) < row_minimum)) (PreH2 : (row <> (last_row + step ))) (PreH3 : (1 <= smaller_length)) (PreH4 : (smaller_length <= 500000)) (PreH5 : (1 <= larger_length)) (PreH6 : (larger_length <= 500000)) (PreH7 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH9 : (0 <= first_row)) (PreH10 : (first_row < smaller_length)) (PreH11 : (0 <= last_row)) (PreH12 : (last_row < smaller_length)) (PreH13 : (0 <= first_column)) (PreH14 : (first_column < larger_length)) (PreH15 : (0 <= last_column)) (PreH16 : (last_column < larger_length)) (PreH17 : ((step * step ) = 1)) (PreH18 : (0 <= (step * (last_row - first_row ) ))) (PreH19 : (0 <= (step * (last_column - first_column ) ))) (PreH20 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH21 : ((-1) <= row)) (PreH22 : (row <= smaller_length)) (PreH23 : ((-1) <= column)) (PreH24 : (column <= larger_length)) (PreH25 : (step = 1)) (PreH26 : (first_row <= row)) (PreH27 : (row <= (last_row + 1 ))) (PreH28 : (first_column <= column)) (PreH29 : (column <= (last_column + 1 ))) (PreH30 : (0 <= row_minimum)) (PreH31 : (row_minimum <= 1000000000)) (PreH32 : ((-1) <= column_maximum)) (PreH33 : (column_maximum < 1000000000)) (PreH34 : (column <> first_column)) (PreH35 : (column = (last_column + step ))) (PreH36 : (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum )),
  TT && emp 
|--
  “ (AlignmentFrontier xs ys first_row first_column (row + 1 ) (last_column + step ) 1 (Znth row xs 0) column_maximum ) ”
  &&  “ (0 <= (Znth row xs 0)) ”
  &&  emp
).

Definition scan_less_path_entail_wit_2_8_split_goal_1 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (column_maximum: Z)  (PreH1 : ((Znth row xs 0) < row_minimum)) (PreH2 : (row <> (last_row + step ))) (PreH3 : (1 <= smaller_length)) (PreH4 : (smaller_length <= 500000)) (PreH5 : (1 <= larger_length)) (PreH6 : (larger_length <= 500000)) (PreH7 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH9 : (0 <= first_row)) (PreH10 : (first_row < smaller_length)) (PreH11 : (0 <= last_row)) (PreH12 : (last_row < smaller_length)) (PreH13 : (0 <= first_column)) (PreH14 : (first_column < larger_length)) (PreH15 : (0 <= last_column)) (PreH16 : (last_column < larger_length)) (PreH17 : ((step * step ) = 1)) (PreH18 : (0 <= (step * (last_row - first_row ) ))) (PreH19 : (0 <= (step * (last_column - first_column ) ))) (PreH20 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH21 : ((-1) <= row)) (PreH22 : (row <= smaller_length)) (PreH23 : ((-1) <= column)) (PreH24 : (column <= larger_length)) (PreH25 : (step = 1)) (PreH26 : (first_row <= row)) (PreH27 : (row <= (last_row + 1 ))) (PreH28 : (first_column <= column)) (PreH29 : (column <= (last_column + 1 ))) (PreH30 : (0 <= row_minimum)) (PreH31 : (row_minimum <= 1000000000)) (PreH32 : ((-1) <= column_maximum)) (PreH33 : (column_maximum < 1000000000)) (PreH34 : (column <> first_column)) (PreH35 : (column = (last_column + step ))) (PreH36 : (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum )),
  (AlignmentFrontier xs ys first_row first_column (row + 1 ) (last_column + step ) 1 (Znth row xs 0) column_maximum )
.

Definition scan_less_path_entail_wit_2_8_split_goal_2 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (column_maximum: Z)  (PreH1 : ((Znth row xs 0) < row_minimum)) (PreH2 : (row <> (last_row + step ))) (PreH3 : (1 <= smaller_length)) (PreH4 : (smaller_length <= 500000)) (PreH5 : (1 <= larger_length)) (PreH6 : (larger_length <= 500000)) (PreH7 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH9 : (0 <= first_row)) (PreH10 : (first_row < smaller_length)) (PreH11 : (0 <= last_row)) (PreH12 : (last_row < smaller_length)) (PreH13 : (0 <= first_column)) (PreH14 : (first_column < larger_length)) (PreH15 : (0 <= last_column)) (PreH16 : (last_column < larger_length)) (PreH17 : ((step * step ) = 1)) (PreH18 : (0 <= (step * (last_row - first_row ) ))) (PreH19 : (0 <= (step * (last_column - first_column ) ))) (PreH20 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH21 : ((-1) <= row)) (PreH22 : (row <= smaller_length)) (PreH23 : ((-1) <= column)) (PreH24 : (column <= larger_length)) (PreH25 : (step = 1)) (PreH26 : (first_row <= row)) (PreH27 : (row <= (last_row + 1 ))) (PreH28 : (first_column <= column)) (PreH29 : (column <= (last_column + 1 ))) (PreH30 : (0 <= row_minimum)) (PreH31 : (row_minimum <= 1000000000)) (PreH32 : ((-1) <= column_maximum)) (PreH33 : (column_maximum < 1000000000)) (PreH34 : (column <> first_column)) (PreH35 : (column = (last_column + step ))) (PreH36 : (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum )),
  (0 <= (Znth row xs 0))
.

Definition scan_less_path_entail_wit_3_1 :=
(
forall (xs: (@list Z)) (ys: (@list Z)) (smaller: Z) (larger: Z) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (current: Z) (column_maximum: Z)  (PreH1 : ((Znth column ys 0) > column_maximum)) (PreH2 : ((Znth column ys 0) > row_minimum)) (PreH3 : (column <> (last_column + step ))) (PreH4 : (1 <= smaller_length)) (PreH5 : (smaller_length <= 500000)) (PreH6 : (1 <= larger_length)) (PreH7 : (larger_length <= 500000)) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH9 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH10 : (0 <= first_row)) (PreH11 : (first_row < smaller_length)) (PreH12 : (0 <= last_row)) (PreH13 : (last_row < smaller_length)) (PreH14 : (0 <= first_column)) (PreH15 : (first_column < larger_length)) (PreH16 : (0 <= last_column)) (PreH17 : (last_column < larger_length)) (PreH18 : ((step * step ) = 1)) (PreH19 : (0 <= (step * (last_row - first_row ) ))) (PreH20 : (0 <= (step * (last_column - first_column ) ))) (PreH21 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH22 : ((-1) <= row)) (PreH23 : (row <= smaller_length)) (PreH24 : ((-1) <= column)) (PreH25 : (column <= larger_length)) (PreH26 : (step = 1)) (PreH27 : (first_row <= row)) (PreH28 : (row <= last_row)) (PreH29 : (first_column <= column)) (PreH30 : (column <= (last_column + 1 ))) (PreH31 : (0 <= row)) (PreH32 : (row < smaller_length)) (PreH33 : (row_minimum = current)) (PreH34 : (current = ((@Znth Z) (row) (xs) (0)))) (PreH35 : (0 <= current)) (PreH36 : (current < 1000000000)) (PreH37 : ((column = first_column) -> (row = first_row))) (PreH38 : ((-1) <= column_maximum)) (PreH39 : (column_maximum < 1000000000)) (PreH40 : (AlignmentFrontier xs ys first_row first_column (row + step ) column step row_minimum column_maximum )),
  (IntArray.full larger larger_length ys )
  **  (IntArray.full smaller smaller_length xs )
|--
  “ (1 <= smaller_length) ”
  &&  “ (smaller_length <= 500000) ”
  &&  “ (1 <= larger_length) ”
  &&  “ (larger_length <= 500000) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000))) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000))) ”
  &&  “ (0 <= first_row) ”
  &&  “ (first_row < smaller_length) ”
  &&  “ (0 <= last_row) ”
  &&  “ (last_row < smaller_length) ”
  &&  “ (0 <= first_column) ”
  &&  “ (first_column < larger_length) ”
  &&  “ (0 <= last_column) ”
  &&  “ (last_column < larger_length) ”
  &&  “ ((step * step ) = 1) ”
  &&  “ (0 <= (step * (last_row - first_row ) )) ”
  &&  “ (0 <= (step * (last_column - first_column ) )) ”
  &&  “ (DirectedExtremum xs smaller_length (-1) last_row ) ”
  &&  “ ((-1) <= row) ”
  &&  “ (row <= smaller_length) ”
  &&  “ ((-1) <= (column + step )) ”
  &&  “ ((column + step ) <= larger_length) ”
  &&  “ (step = 1) ”
  &&  “ (first_row <= row) ”
  &&  “ (row <= last_row) ”
  &&  “ (first_column <= (column + step )) ”
  &&  “ ((column + step ) <= (last_column + 1 )) ”
  &&  “ (0 <= row) ”
  &&  “ (row < smaller_length) ”
  &&  “ (row_minimum = current) ”
  &&  “ (current = ((@Znth Z) (row) (xs) (0))) ”
  &&  “ (0 <= current) ”
  &&  “ (current < 1000000000) ”
  &&  “ (((column + step ) = first_column) -> (row = first_row)) ”
  &&  “ ((-1) <= (Znth column ys 0)) ”
  &&  “ ((Znth column ys 0) < 1000000000) ”
  &&  “ (AlignmentFrontier xs ys first_row first_column (row + step ) (column + step ) step row_minimum (Znth column ys 0) ) ”
  &&  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
) \/
(
forall (xs: (@list Z)) (ys: (@list Z)) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (current: Z) (column_maximum: Z)  (PreH1 : ((Znth column ys 0) > column_maximum)) (PreH2 : ((Znth column ys 0) > row_minimum)) (PreH3 : (column <> (last_column + step ))) (PreH4 : (1 <= smaller_length)) (PreH5 : (smaller_length <= 500000)) (PreH6 : (1 <= larger_length)) (PreH7 : (larger_length <= 500000)) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH9 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH10 : (0 <= first_row)) (PreH11 : (first_row < smaller_length)) (PreH12 : (0 <= last_row)) (PreH13 : (last_row < smaller_length)) (PreH14 : (0 <= first_column)) (PreH15 : (first_column < larger_length)) (PreH16 : (0 <= last_column)) (PreH17 : (last_column < larger_length)) (PreH18 : ((step * step ) = 1)) (PreH19 : (0 <= (step * (last_row - first_row ) ))) (PreH20 : (0 <= (step * (last_column - first_column ) ))) (PreH21 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH22 : ((-1) <= row)) (PreH23 : (row <= smaller_length)) (PreH24 : ((-1) <= column)) (PreH25 : (column <= larger_length)) (PreH26 : (step = 1)) (PreH27 : (first_row <= row)) (PreH28 : (row <= last_row)) (PreH29 : (first_column <= column)) (PreH30 : (column <= (last_column + 1 ))) (PreH31 : (0 <= row)) (PreH32 : (row < smaller_length)) (PreH33 : (row_minimum = current)) (PreH34 : (current = ((@Znth Z) (row) (xs) (0)))) (PreH35 : (0 <= current)) (PreH36 : (current < 1000000000)) (PreH37 : ((column = first_column) -> (row = first_row))) (PreH38 : ((-1) <= column_maximum)) (PreH39 : (column_maximum < 1000000000)) (PreH40 : (AlignmentFrontier xs ys first_row first_column (row + step ) column step row_minimum column_maximum )),
  TT && emp 
|--
  “ (AlignmentFrontier xs ys first_row first_column (row + 1 ) (column + 1 ) 1 row_minimum (Znth column ys 0) ) ”
  &&  “ ((Znth column ys 0) < 1000000000) ”
  &&  emp
).

Definition scan_less_path_entail_wit_3_1_split_goal_1 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (current: Z) (column_maximum: Z)  (PreH1 : ((Znth column ys 0) > column_maximum)) (PreH2 : ((Znth column ys 0) > row_minimum)) (PreH3 : (column <> (last_column + step ))) (PreH4 : (1 <= smaller_length)) (PreH5 : (smaller_length <= 500000)) (PreH6 : (1 <= larger_length)) (PreH7 : (larger_length <= 500000)) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH9 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH10 : (0 <= first_row)) (PreH11 : (first_row < smaller_length)) (PreH12 : (0 <= last_row)) (PreH13 : (last_row < smaller_length)) (PreH14 : (0 <= first_column)) (PreH15 : (first_column < larger_length)) (PreH16 : (0 <= last_column)) (PreH17 : (last_column < larger_length)) (PreH18 : ((step * step ) = 1)) (PreH19 : (0 <= (step * (last_row - first_row ) ))) (PreH20 : (0 <= (step * (last_column - first_column ) ))) (PreH21 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH22 : ((-1) <= row)) (PreH23 : (row <= smaller_length)) (PreH24 : ((-1) <= column)) (PreH25 : (column <= larger_length)) (PreH26 : (step = 1)) (PreH27 : (first_row <= row)) (PreH28 : (row <= last_row)) (PreH29 : (first_column <= column)) (PreH30 : (column <= (last_column + 1 ))) (PreH31 : (0 <= row)) (PreH32 : (row < smaller_length)) (PreH33 : (row_minimum = current)) (PreH34 : (current = ((@Znth Z) (row) (xs) (0)))) (PreH35 : (0 <= current)) (PreH36 : (current < 1000000000)) (PreH37 : ((column = first_column) -> (row = first_row))) (PreH38 : ((-1) <= column_maximum)) (PreH39 : (column_maximum < 1000000000)) (PreH40 : (AlignmentFrontier xs ys first_row first_column (row + step ) column step row_minimum column_maximum )),
  (AlignmentFrontier xs ys first_row first_column (row + 1 ) (column + 1 ) 1 row_minimum (Znth column ys 0) )
.

Definition scan_less_path_entail_wit_3_1_split_goal_2 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (current: Z) (column_maximum: Z)  (PreH1 : ((Znth column ys 0) > column_maximum)) (PreH2 : ((Znth column ys 0) > row_minimum)) (PreH3 : (column <> (last_column + step ))) (PreH4 : (1 <= smaller_length)) (PreH5 : (smaller_length <= 500000)) (PreH6 : (1 <= larger_length)) (PreH7 : (larger_length <= 500000)) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH9 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH10 : (0 <= first_row)) (PreH11 : (first_row < smaller_length)) (PreH12 : (0 <= last_row)) (PreH13 : (last_row < smaller_length)) (PreH14 : (0 <= first_column)) (PreH15 : (first_column < larger_length)) (PreH16 : (0 <= last_column)) (PreH17 : (last_column < larger_length)) (PreH18 : ((step * step ) = 1)) (PreH19 : (0 <= (step * (last_row - first_row ) ))) (PreH20 : (0 <= (step * (last_column - first_column ) ))) (PreH21 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH22 : ((-1) <= row)) (PreH23 : (row <= smaller_length)) (PreH24 : ((-1) <= column)) (PreH25 : (column <= larger_length)) (PreH26 : (step = 1)) (PreH27 : (first_row <= row)) (PreH28 : (row <= last_row)) (PreH29 : (first_column <= column)) (PreH30 : (column <= (last_column + 1 ))) (PreH31 : (0 <= row)) (PreH32 : (row < smaller_length)) (PreH33 : (row_minimum = current)) (PreH34 : (current = ((@Znth Z) (row) (xs) (0)))) (PreH35 : (0 <= current)) (PreH36 : (current < 1000000000)) (PreH37 : ((column = first_column) -> (row = first_row))) (PreH38 : ((-1) <= column_maximum)) (PreH39 : (column_maximum < 1000000000)) (PreH40 : (AlignmentFrontier xs ys first_row first_column (row + step ) column step row_minimum column_maximum )),
  ((Znth column ys 0) < 1000000000)
.

Definition scan_less_path_entail_wit_3_2 :=
(
forall (xs: (@list Z)) (ys: (@list Z)) (smaller: Z) (larger: Z) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (current: Z) (column_maximum: Z)  (PreH1 : ((Znth column ys 0) > column_maximum)) (PreH2 : ((Znth column ys 0) > row_minimum)) (PreH3 : (column <> (last_column + step ))) (PreH4 : (1 <= smaller_length)) (PreH5 : (smaller_length <= 500000)) (PreH6 : (1 <= larger_length)) (PreH7 : (larger_length <= 500000)) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH9 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH10 : (0 <= first_row)) (PreH11 : (first_row < smaller_length)) (PreH12 : (0 <= last_row)) (PreH13 : (last_row < smaller_length)) (PreH14 : (0 <= first_column)) (PreH15 : (first_column < larger_length)) (PreH16 : (0 <= last_column)) (PreH17 : (last_column < larger_length)) (PreH18 : ((step * step ) = 1)) (PreH19 : (0 <= (step * (last_row - first_row ) ))) (PreH20 : (0 <= (step * (last_column - first_column ) ))) (PreH21 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH22 : ((-1) <= row)) (PreH23 : (row <= smaller_length)) (PreH24 : ((-1) <= column)) (PreH25 : (column <= larger_length)) (PreH26 : (step = (-1))) (PreH27 : (first_row >= row)) (PreH28 : (row >= last_row)) (PreH29 : (first_column >= column)) (PreH30 : (column >= (last_column - 1 ))) (PreH31 : (0 <= row)) (PreH32 : (row < smaller_length)) (PreH33 : (row_minimum = current)) (PreH34 : (current = ((@Znth Z) (row) (xs) (0)))) (PreH35 : (0 <= current)) (PreH36 : (current < 1000000000)) (PreH37 : ((column = first_column) -> (row = first_row))) (PreH38 : ((-1) <= column_maximum)) (PreH39 : (column_maximum < 1000000000)) (PreH40 : (AlignmentFrontier xs ys first_row first_column (row + step ) column step row_minimum column_maximum )),
  (IntArray.full larger larger_length ys )
  **  (IntArray.full smaller smaller_length xs )
|--
  “ (1 <= smaller_length) ”
  &&  “ (smaller_length <= 500000) ”
  &&  “ (1 <= larger_length) ”
  &&  “ (larger_length <= 500000) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000))) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000))) ”
  &&  “ (0 <= first_row) ”
  &&  “ (first_row < smaller_length) ”
  &&  “ (0 <= last_row) ”
  &&  “ (last_row < smaller_length) ”
  &&  “ (0 <= first_column) ”
  &&  “ (first_column < larger_length) ”
  &&  “ (0 <= last_column) ”
  &&  “ (last_column < larger_length) ”
  &&  “ ((step * step ) = 1) ”
  &&  “ (0 <= (step * (last_row - first_row ) )) ”
  &&  “ (0 <= (step * (last_column - first_column ) )) ”
  &&  “ (DirectedExtremum xs smaller_length (-1) last_row ) ”
  &&  “ ((-1) <= row) ”
  &&  “ (row <= smaller_length) ”
  &&  “ ((-1) <= (column + step )) ”
  &&  “ ((column + step ) <= larger_length) ”
  &&  “ (step = (-1)) ”
  &&  “ (first_row >= row) ”
  &&  “ (row >= last_row) ”
  &&  “ (first_column >= (column + step )) ”
  &&  “ ((column + step ) >= (last_column - 1 )) ”
  &&  “ (0 <= row) ”
  &&  “ (row < smaller_length) ”
  &&  “ (row_minimum = current) ”
  &&  “ (current = ((@Znth Z) (row) (xs) (0))) ”
  &&  “ (0 <= current) ”
  &&  “ (current < 1000000000) ”
  &&  “ (((column + step ) = first_column) -> (row = first_row)) ”
  &&  “ ((-1) <= (Znth column ys 0)) ”
  &&  “ ((Znth column ys 0) < 1000000000) ”
  &&  “ (AlignmentFrontier xs ys first_row first_column (row + step ) (column + step ) step row_minimum (Znth column ys 0) ) ”
  &&  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
) \/
(
forall (xs: (@list Z)) (ys: (@list Z)) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (current: Z) (column_maximum: Z)  (PreH1 : ((Znth column ys 0) > column_maximum)) (PreH2 : ((Znth column ys 0) > row_minimum)) (PreH3 : (column <> (last_column + step ))) (PreH4 : (1 <= smaller_length)) (PreH5 : (smaller_length <= 500000)) (PreH6 : (1 <= larger_length)) (PreH7 : (larger_length <= 500000)) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH9 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH10 : (0 <= first_row)) (PreH11 : (first_row < smaller_length)) (PreH12 : (0 <= last_row)) (PreH13 : (last_row < smaller_length)) (PreH14 : (0 <= first_column)) (PreH15 : (first_column < larger_length)) (PreH16 : (0 <= last_column)) (PreH17 : (last_column < larger_length)) (PreH18 : ((step * step ) = 1)) (PreH19 : (0 <= (step * (last_row - first_row ) ))) (PreH20 : (0 <= (step * (last_column - first_column ) ))) (PreH21 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH22 : ((-1) <= row)) (PreH23 : (row <= smaller_length)) (PreH24 : ((-1) <= column)) (PreH25 : (column <= larger_length)) (PreH26 : (step = (-1))) (PreH27 : (first_row >= row)) (PreH28 : (row >= last_row)) (PreH29 : (first_column >= column)) (PreH30 : (column >= (last_column - 1 ))) (PreH31 : (0 <= row)) (PreH32 : (row < smaller_length)) (PreH33 : (row_minimum = current)) (PreH34 : (current = ((@Znth Z) (row) (xs) (0)))) (PreH35 : (0 <= current)) (PreH36 : (current < 1000000000)) (PreH37 : ((column = first_column) -> (row = first_row))) (PreH38 : ((-1) <= column_maximum)) (PreH39 : (column_maximum < 1000000000)) (PreH40 : (AlignmentFrontier xs ys first_row first_column (row + step ) column step row_minimum column_maximum )),
  TT && emp 
|--
  “ (AlignmentFrontier xs ys first_row first_column (row + (-1) ) (column + (-1) ) (-1) row_minimum (Znth column ys 0) ) ”
  &&  “ ((Znth column ys 0) < 1000000000) ”
  &&  emp
).

Definition scan_less_path_entail_wit_3_2_split_goal_1 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (current: Z) (column_maximum: Z)  (PreH1 : ((Znth column ys 0) > column_maximum)) (PreH2 : ((Znth column ys 0) > row_minimum)) (PreH3 : (column <> (last_column + step ))) (PreH4 : (1 <= smaller_length)) (PreH5 : (smaller_length <= 500000)) (PreH6 : (1 <= larger_length)) (PreH7 : (larger_length <= 500000)) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH9 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH10 : (0 <= first_row)) (PreH11 : (first_row < smaller_length)) (PreH12 : (0 <= last_row)) (PreH13 : (last_row < smaller_length)) (PreH14 : (0 <= first_column)) (PreH15 : (first_column < larger_length)) (PreH16 : (0 <= last_column)) (PreH17 : (last_column < larger_length)) (PreH18 : ((step * step ) = 1)) (PreH19 : (0 <= (step * (last_row - first_row ) ))) (PreH20 : (0 <= (step * (last_column - first_column ) ))) (PreH21 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH22 : ((-1) <= row)) (PreH23 : (row <= smaller_length)) (PreH24 : ((-1) <= column)) (PreH25 : (column <= larger_length)) (PreH26 : (step = (-1))) (PreH27 : (first_row >= row)) (PreH28 : (row >= last_row)) (PreH29 : (first_column >= column)) (PreH30 : (column >= (last_column - 1 ))) (PreH31 : (0 <= row)) (PreH32 : (row < smaller_length)) (PreH33 : (row_minimum = current)) (PreH34 : (current = ((@Znth Z) (row) (xs) (0)))) (PreH35 : (0 <= current)) (PreH36 : (current < 1000000000)) (PreH37 : ((column = first_column) -> (row = first_row))) (PreH38 : ((-1) <= column_maximum)) (PreH39 : (column_maximum < 1000000000)) (PreH40 : (AlignmentFrontier xs ys first_row first_column (row + step ) column step row_minimum column_maximum )),
  (AlignmentFrontier xs ys first_row first_column (row + (-1) ) (column + (-1) ) (-1) row_minimum (Znth column ys 0) )
.

Definition scan_less_path_entail_wit_3_2_split_goal_2 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (current: Z) (column_maximum: Z)  (PreH1 : ((Znth column ys 0) > column_maximum)) (PreH2 : ((Znth column ys 0) > row_minimum)) (PreH3 : (column <> (last_column + step ))) (PreH4 : (1 <= smaller_length)) (PreH5 : (smaller_length <= 500000)) (PreH6 : (1 <= larger_length)) (PreH7 : (larger_length <= 500000)) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH9 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH10 : (0 <= first_row)) (PreH11 : (first_row < smaller_length)) (PreH12 : (0 <= last_row)) (PreH13 : (last_row < smaller_length)) (PreH14 : (0 <= first_column)) (PreH15 : (first_column < larger_length)) (PreH16 : (0 <= last_column)) (PreH17 : (last_column < larger_length)) (PreH18 : ((step * step ) = 1)) (PreH19 : (0 <= (step * (last_row - first_row ) ))) (PreH20 : (0 <= (step * (last_column - first_column ) ))) (PreH21 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH22 : ((-1) <= row)) (PreH23 : (row <= smaller_length)) (PreH24 : ((-1) <= column)) (PreH25 : (column <= larger_length)) (PreH26 : (step = (-1))) (PreH27 : (first_row >= row)) (PreH28 : (row >= last_row)) (PreH29 : (first_column >= column)) (PreH30 : (column >= (last_column - 1 ))) (PreH31 : (0 <= row)) (PreH32 : (row < smaller_length)) (PreH33 : (row_minimum = current)) (PreH34 : (current = ((@Znth Z) (row) (xs) (0)))) (PreH35 : (0 <= current)) (PreH36 : (current < 1000000000)) (PreH37 : ((column = first_column) -> (row = first_row))) (PreH38 : ((-1) <= column_maximum)) (PreH39 : (column_maximum < 1000000000)) (PreH40 : (AlignmentFrontier xs ys first_row first_column (row + step ) column step row_minimum column_maximum )),
  ((Znth column ys 0) < 1000000000)
.

Definition scan_less_path_entail_wit_3_3 :=
(
forall (xs: (@list Z)) (ys: (@list Z)) (smaller: Z) (larger: Z) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (current: Z) (column_maximum: Z)  (PreH1 : ((Znth column ys 0) <= column_maximum)) (PreH2 : ((Znth column ys 0) > row_minimum)) (PreH3 : (column <> (last_column + step ))) (PreH4 : (1 <= smaller_length)) (PreH5 : (smaller_length <= 500000)) (PreH6 : (1 <= larger_length)) (PreH7 : (larger_length <= 500000)) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH9 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH10 : (0 <= first_row)) (PreH11 : (first_row < smaller_length)) (PreH12 : (0 <= last_row)) (PreH13 : (last_row < smaller_length)) (PreH14 : (0 <= first_column)) (PreH15 : (first_column < larger_length)) (PreH16 : (0 <= last_column)) (PreH17 : (last_column < larger_length)) (PreH18 : ((step * step ) = 1)) (PreH19 : (0 <= (step * (last_row - first_row ) ))) (PreH20 : (0 <= (step * (last_column - first_column ) ))) (PreH21 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH22 : ((-1) <= row)) (PreH23 : (row <= smaller_length)) (PreH24 : ((-1) <= column)) (PreH25 : (column <= larger_length)) (PreH26 : (step = 1)) (PreH27 : (first_row <= row)) (PreH28 : (row <= last_row)) (PreH29 : (first_column <= column)) (PreH30 : (column <= (last_column + 1 ))) (PreH31 : (0 <= row)) (PreH32 : (row < smaller_length)) (PreH33 : (row_minimum = current)) (PreH34 : (current = ((@Znth Z) (row) (xs) (0)))) (PreH35 : (0 <= current)) (PreH36 : (current < 1000000000)) (PreH37 : ((column = first_column) -> (row = first_row))) (PreH38 : ((-1) <= column_maximum)) (PreH39 : (column_maximum < 1000000000)) (PreH40 : (AlignmentFrontier xs ys first_row first_column (row + step ) column step row_minimum column_maximum )),
  (IntArray.full larger larger_length ys )
  **  (IntArray.full smaller smaller_length xs )
|--
  “ (1 <= smaller_length) ”
  &&  “ (smaller_length <= 500000) ”
  &&  “ (1 <= larger_length) ”
  &&  “ (larger_length <= 500000) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000))) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000))) ”
  &&  “ (0 <= first_row) ”
  &&  “ (first_row < smaller_length) ”
  &&  “ (0 <= last_row) ”
  &&  “ (last_row < smaller_length) ”
  &&  “ (0 <= first_column) ”
  &&  “ (first_column < larger_length) ”
  &&  “ (0 <= last_column) ”
  &&  “ (last_column < larger_length) ”
  &&  “ ((step * step ) = 1) ”
  &&  “ (0 <= (step * (last_row - first_row ) )) ”
  &&  “ (0 <= (step * (last_column - first_column ) )) ”
  &&  “ (DirectedExtremum xs smaller_length (-1) last_row ) ”
  &&  “ ((-1) <= row) ”
  &&  “ (row <= smaller_length) ”
  &&  “ ((-1) <= (column + step )) ”
  &&  “ ((column + step ) <= larger_length) ”
  &&  “ (step = 1) ”
  &&  “ (first_row <= row) ”
  &&  “ (row <= last_row) ”
  &&  “ (first_column <= (column + step )) ”
  &&  “ ((column + step ) <= (last_column + 1 )) ”
  &&  “ (0 <= row) ”
  &&  “ (row < smaller_length) ”
  &&  “ (row_minimum = current) ”
  &&  “ (current = ((@Znth Z) (row) (xs) (0))) ”
  &&  “ (0 <= current) ”
  &&  “ (current < 1000000000) ”
  &&  “ (((column + step ) = first_column) -> (row = first_row)) ”
  &&  “ ((-1) <= column_maximum) ”
  &&  “ (column_maximum < 1000000000) ”
  &&  “ (AlignmentFrontier xs ys first_row first_column (row + step ) (column + step ) step row_minimum column_maximum ) ”
  &&  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
) \/
(
forall (xs: (@list Z)) (ys: (@list Z)) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (current: Z) (column_maximum: Z)  (PreH1 : ((Znth column ys 0) <= column_maximum)) (PreH2 : ((Znth column ys 0) > row_minimum)) (PreH3 : (column <> (last_column + step ))) (PreH4 : (1 <= smaller_length)) (PreH5 : (smaller_length <= 500000)) (PreH6 : (1 <= larger_length)) (PreH7 : (larger_length <= 500000)) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH9 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH10 : (0 <= first_row)) (PreH11 : (first_row < smaller_length)) (PreH12 : (0 <= last_row)) (PreH13 : (last_row < smaller_length)) (PreH14 : (0 <= first_column)) (PreH15 : (first_column < larger_length)) (PreH16 : (0 <= last_column)) (PreH17 : (last_column < larger_length)) (PreH18 : ((step * step ) = 1)) (PreH19 : (0 <= (step * (last_row - first_row ) ))) (PreH20 : (0 <= (step * (last_column - first_column ) ))) (PreH21 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH22 : ((-1) <= row)) (PreH23 : (row <= smaller_length)) (PreH24 : ((-1) <= column)) (PreH25 : (column <= larger_length)) (PreH26 : (step = 1)) (PreH27 : (first_row <= row)) (PreH28 : (row <= last_row)) (PreH29 : (first_column <= column)) (PreH30 : (column <= (last_column + 1 ))) (PreH31 : (0 <= row)) (PreH32 : (row < smaller_length)) (PreH33 : (row_minimum = current)) (PreH34 : (current = ((@Znth Z) (row) (xs) (0)))) (PreH35 : (0 <= current)) (PreH36 : (current < 1000000000)) (PreH37 : ((column = first_column) -> (row = first_row))) (PreH38 : ((-1) <= column_maximum)) (PreH39 : (column_maximum < 1000000000)) (PreH40 : (AlignmentFrontier xs ys first_row first_column (row + step ) column step row_minimum column_maximum )),
  TT && emp 
|--
  “ (AlignmentFrontier xs ys first_row first_column (row + 1 ) (column + 1 ) 1 row_minimum column_maximum ) ”
  &&  emp
).

Definition scan_less_path_entail_wit_3_3_split_goal_1 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (current: Z) (column_maximum: Z)  (PreH1 : ((Znth column ys 0) <= column_maximum)) (PreH2 : ((Znth column ys 0) > row_minimum)) (PreH3 : (column <> (last_column + step ))) (PreH4 : (1 <= smaller_length)) (PreH5 : (smaller_length <= 500000)) (PreH6 : (1 <= larger_length)) (PreH7 : (larger_length <= 500000)) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH9 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH10 : (0 <= first_row)) (PreH11 : (first_row < smaller_length)) (PreH12 : (0 <= last_row)) (PreH13 : (last_row < smaller_length)) (PreH14 : (0 <= first_column)) (PreH15 : (first_column < larger_length)) (PreH16 : (0 <= last_column)) (PreH17 : (last_column < larger_length)) (PreH18 : ((step * step ) = 1)) (PreH19 : (0 <= (step * (last_row - first_row ) ))) (PreH20 : (0 <= (step * (last_column - first_column ) ))) (PreH21 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH22 : ((-1) <= row)) (PreH23 : (row <= smaller_length)) (PreH24 : ((-1) <= column)) (PreH25 : (column <= larger_length)) (PreH26 : (step = 1)) (PreH27 : (first_row <= row)) (PreH28 : (row <= last_row)) (PreH29 : (first_column <= column)) (PreH30 : (column <= (last_column + 1 ))) (PreH31 : (0 <= row)) (PreH32 : (row < smaller_length)) (PreH33 : (row_minimum = current)) (PreH34 : (current = ((@Znth Z) (row) (xs) (0)))) (PreH35 : (0 <= current)) (PreH36 : (current < 1000000000)) (PreH37 : ((column = first_column) -> (row = first_row))) (PreH38 : ((-1) <= column_maximum)) (PreH39 : (column_maximum < 1000000000)) (PreH40 : (AlignmentFrontier xs ys first_row first_column (row + step ) column step row_minimum column_maximum )),
  (AlignmentFrontier xs ys first_row first_column (row + 1 ) (column + 1 ) 1 row_minimum column_maximum )
.

Definition scan_less_path_entail_wit_3_4 :=
(
forall (xs: (@list Z)) (ys: (@list Z)) (smaller: Z) (larger: Z) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (current: Z) (column_maximum: Z)  (PreH1 : ((Znth column ys 0) <= column_maximum)) (PreH2 : ((Znth column ys 0) > row_minimum)) (PreH3 : (column <> (last_column + step ))) (PreH4 : (1 <= smaller_length)) (PreH5 : (smaller_length <= 500000)) (PreH6 : (1 <= larger_length)) (PreH7 : (larger_length <= 500000)) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH9 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH10 : (0 <= first_row)) (PreH11 : (first_row < smaller_length)) (PreH12 : (0 <= last_row)) (PreH13 : (last_row < smaller_length)) (PreH14 : (0 <= first_column)) (PreH15 : (first_column < larger_length)) (PreH16 : (0 <= last_column)) (PreH17 : (last_column < larger_length)) (PreH18 : ((step * step ) = 1)) (PreH19 : (0 <= (step * (last_row - first_row ) ))) (PreH20 : (0 <= (step * (last_column - first_column ) ))) (PreH21 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH22 : ((-1) <= row)) (PreH23 : (row <= smaller_length)) (PreH24 : ((-1) <= column)) (PreH25 : (column <= larger_length)) (PreH26 : (step = (-1))) (PreH27 : (first_row >= row)) (PreH28 : (row >= last_row)) (PreH29 : (first_column >= column)) (PreH30 : (column >= (last_column - 1 ))) (PreH31 : (0 <= row)) (PreH32 : (row < smaller_length)) (PreH33 : (row_minimum = current)) (PreH34 : (current = ((@Znth Z) (row) (xs) (0)))) (PreH35 : (0 <= current)) (PreH36 : (current < 1000000000)) (PreH37 : ((column = first_column) -> (row = first_row))) (PreH38 : ((-1) <= column_maximum)) (PreH39 : (column_maximum < 1000000000)) (PreH40 : (AlignmentFrontier xs ys first_row first_column (row + step ) column step row_minimum column_maximum )),
  (IntArray.full larger larger_length ys )
  **  (IntArray.full smaller smaller_length xs )
|--
  “ (1 <= smaller_length) ”
  &&  “ (smaller_length <= 500000) ”
  &&  “ (1 <= larger_length) ”
  &&  “ (larger_length <= 500000) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000))) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000))) ”
  &&  “ (0 <= first_row) ”
  &&  “ (first_row < smaller_length) ”
  &&  “ (0 <= last_row) ”
  &&  “ (last_row < smaller_length) ”
  &&  “ (0 <= first_column) ”
  &&  “ (first_column < larger_length) ”
  &&  “ (0 <= last_column) ”
  &&  “ (last_column < larger_length) ”
  &&  “ ((step * step ) = 1) ”
  &&  “ (0 <= (step * (last_row - first_row ) )) ”
  &&  “ (0 <= (step * (last_column - first_column ) )) ”
  &&  “ (DirectedExtremum xs smaller_length (-1) last_row ) ”
  &&  “ ((-1) <= row) ”
  &&  “ (row <= smaller_length) ”
  &&  “ ((-1) <= (column + step )) ”
  &&  “ ((column + step ) <= larger_length) ”
  &&  “ (step = (-1)) ”
  &&  “ (first_row >= row) ”
  &&  “ (row >= last_row) ”
  &&  “ (first_column >= (column + step )) ”
  &&  “ ((column + step ) >= (last_column - 1 )) ”
  &&  “ (0 <= row) ”
  &&  “ (row < smaller_length) ”
  &&  “ (row_minimum = current) ”
  &&  “ (current = ((@Znth Z) (row) (xs) (0))) ”
  &&  “ (0 <= current) ”
  &&  “ (current < 1000000000) ”
  &&  “ (((column + step ) = first_column) -> (row = first_row)) ”
  &&  “ ((-1) <= column_maximum) ”
  &&  “ (column_maximum < 1000000000) ”
  &&  “ (AlignmentFrontier xs ys first_row first_column (row + step ) (column + step ) step row_minimum column_maximum ) ”
  &&  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
) \/
(
forall (xs: (@list Z)) (ys: (@list Z)) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (current: Z) (column_maximum: Z)  (PreH1 : ((Znth column ys 0) <= column_maximum)) (PreH2 : ((Znth column ys 0) > row_minimum)) (PreH3 : (column <> (last_column + step ))) (PreH4 : (1 <= smaller_length)) (PreH5 : (smaller_length <= 500000)) (PreH6 : (1 <= larger_length)) (PreH7 : (larger_length <= 500000)) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH9 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH10 : (0 <= first_row)) (PreH11 : (first_row < smaller_length)) (PreH12 : (0 <= last_row)) (PreH13 : (last_row < smaller_length)) (PreH14 : (0 <= first_column)) (PreH15 : (first_column < larger_length)) (PreH16 : (0 <= last_column)) (PreH17 : (last_column < larger_length)) (PreH18 : ((step * step ) = 1)) (PreH19 : (0 <= (step * (last_row - first_row ) ))) (PreH20 : (0 <= (step * (last_column - first_column ) ))) (PreH21 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH22 : ((-1) <= row)) (PreH23 : (row <= smaller_length)) (PreH24 : ((-1) <= column)) (PreH25 : (column <= larger_length)) (PreH26 : (step = (-1))) (PreH27 : (first_row >= row)) (PreH28 : (row >= last_row)) (PreH29 : (first_column >= column)) (PreH30 : (column >= (last_column - 1 ))) (PreH31 : (0 <= row)) (PreH32 : (row < smaller_length)) (PreH33 : (row_minimum = current)) (PreH34 : (current = ((@Znth Z) (row) (xs) (0)))) (PreH35 : (0 <= current)) (PreH36 : (current < 1000000000)) (PreH37 : ((column = first_column) -> (row = first_row))) (PreH38 : ((-1) <= column_maximum)) (PreH39 : (column_maximum < 1000000000)) (PreH40 : (AlignmentFrontier xs ys first_row first_column (row + step ) column step row_minimum column_maximum )),
  TT && emp 
|--
  “ (AlignmentFrontier xs ys first_row first_column (row + (-1) ) (column + (-1) ) (-1) row_minimum column_maximum ) ”
  &&  emp
).

Definition scan_less_path_entail_wit_3_4_split_goal_1 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (current: Z) (column_maximum: Z)  (PreH1 : ((Znth column ys 0) <= column_maximum)) (PreH2 : ((Znth column ys 0) > row_minimum)) (PreH3 : (column <> (last_column + step ))) (PreH4 : (1 <= smaller_length)) (PreH5 : (smaller_length <= 500000)) (PreH6 : (1 <= larger_length)) (PreH7 : (larger_length <= 500000)) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH9 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH10 : (0 <= first_row)) (PreH11 : (first_row < smaller_length)) (PreH12 : (0 <= last_row)) (PreH13 : (last_row < smaller_length)) (PreH14 : (0 <= first_column)) (PreH15 : (first_column < larger_length)) (PreH16 : (0 <= last_column)) (PreH17 : (last_column < larger_length)) (PreH18 : ((step * step ) = 1)) (PreH19 : (0 <= (step * (last_row - first_row ) ))) (PreH20 : (0 <= (step * (last_column - first_column ) ))) (PreH21 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH22 : ((-1) <= row)) (PreH23 : (row <= smaller_length)) (PreH24 : ((-1) <= column)) (PreH25 : (column <= larger_length)) (PreH26 : (step = (-1))) (PreH27 : (first_row >= row)) (PreH28 : (row >= last_row)) (PreH29 : (first_column >= column)) (PreH30 : (column >= (last_column - 1 ))) (PreH31 : (0 <= row)) (PreH32 : (row < smaller_length)) (PreH33 : (row_minimum = current)) (PreH34 : (current = ((@Znth Z) (row) (xs) (0)))) (PreH35 : (0 <= current)) (PreH36 : (current < 1000000000)) (PreH37 : ((column = first_column) -> (row = first_row))) (PreH38 : ((-1) <= column_maximum)) (PreH39 : (column_maximum < 1000000000)) (PreH40 : (AlignmentFrontier xs ys first_row first_column (row + step ) column step row_minimum column_maximum )),
  (AlignmentFrontier xs ys first_row first_column (row + (-1) ) (column + (-1) ) (-1) row_minimum column_maximum )
.

Definition scan_less_path_entail_wit_4_1 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller: Z) (larger: Z) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (current: Z) (column_maximum: Z)  (PreH1 : (current < column_maximum)) (PreH2 : (column = (last_column + step ))) (PreH3 : (1 <= smaller_length)) (PreH4 : (smaller_length <= 500000)) (PreH5 : (1 <= larger_length)) (PreH6 : (larger_length <= 500000)) (PreH7 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH9 : (0 <= first_row)) (PreH10 : (first_row < smaller_length)) (PreH11 : (0 <= last_row)) (PreH12 : (last_row < smaller_length)) (PreH13 : (0 <= first_column)) (PreH14 : (first_column < larger_length)) (PreH15 : (0 <= last_column)) (PreH16 : (last_column < larger_length)) (PreH17 : ((step * step ) = 1)) (PreH18 : (0 <= (step * (last_row - first_row ) ))) (PreH19 : (0 <= (step * (last_column - first_column ) ))) (PreH20 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH21 : ((-1) <= row)) (PreH22 : (row <= smaller_length)) (PreH23 : ((-1) <= column)) (PreH24 : (column <= larger_length)) (PreH25 : (step = (-1))) (PreH26 : (first_row >= row)) (PreH27 : (row >= last_row)) (PreH28 : (first_column >= column)) (PreH29 : (column >= (last_column - 1 ))) (PreH30 : (0 <= row)) (PreH31 : (row < smaller_length)) (PreH32 : (row_minimum = current)) (PreH33 : (current = ((@Znth Z) (row) (xs) (0)))) (PreH34 : (0 <= current)) (PreH35 : (current < 1000000000)) (PreH36 : ((column = first_column) -> (row = first_row))) (PreH37 : ((-1) <= column_maximum)) (PreH38 : (column_maximum < 1000000000)) (PreH39 : (AlignmentFrontier xs ys first_row first_column (row + step ) column step row_minimum column_maximum )),
  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
|--
  (“ (1 <= smaller_length) ”
  &&  “ (smaller_length <= 500000) ”
  &&  “ (1 <= larger_length) ”
  &&  “ (larger_length <= 500000) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000))) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000))) ”
  &&  “ (0 <= first_row) ”
  &&  “ (first_row < smaller_length) ”
  &&  “ (0 <= last_row) ”
  &&  “ (last_row < smaller_length) ”
  &&  “ (0 <= first_column) ”
  &&  “ (first_column < larger_length) ”
  &&  “ (0 <= last_column) ”
  &&  “ (last_column < larger_length) ”
  &&  “ ((step * step ) = 1) ”
  &&  “ (0 <= (step * (last_row - first_row ) )) ”
  &&  “ (0 <= (step * (last_column - first_column ) )) ”
  &&  “ (DirectedExtremum xs smaller_length (-1) last_row ) ”
  &&  “ ((-1) <= (row + step )) ”
  &&  “ ((row + step ) <= smaller_length) ”
  &&  “ ((-1) <= column) ”
  &&  “ (column <= larger_length) ”
  &&  “ (step = (-1)) ”
  &&  “ (first_row >= (row + step )) ”
  &&  “ ((row + step ) >= (last_row - 1 )) ”
  &&  “ (first_column >= column) ”
  &&  “ (column >= (last_column - 1 )) ”
  &&  “ (0 <= row_minimum) ”
  &&  “ (row_minimum <= 1000000000) ”
  &&  “ ((-1) <= column_maximum) ”
  &&  “ (column_maximum < 1000000000) ”
  &&  “ (column <> first_column) ”
  &&  “ (((@Znth Z) (column) (ys) (0)) <= row_minimum) ”
  &&  “ (AlignmentFrontier xs ys first_row first_column (row + step ) column step row_minimum column_maximum ) ”
  &&  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys ))
  ||
  (“ (1 <= smaller_length) ”
  &&  “ (smaller_length <= 500000) ”
  &&  “ (1 <= larger_length) ”
  &&  “ (larger_length <= 500000) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000))) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000))) ”
  &&  “ (0 <= first_row) ”
  &&  “ (first_row < smaller_length) ”
  &&  “ (0 <= last_row) ”
  &&  “ (last_row < smaller_length) ”
  &&  “ (0 <= first_column) ”
  &&  “ (first_column < larger_length) ”
  &&  “ (0 <= last_column) ”
  &&  “ (last_column < larger_length) ”
  &&  “ ((step * step ) = 1) ”
  &&  “ (0 <= (step * (last_row - first_row ) )) ”
  &&  “ (0 <= (step * (last_column - first_column ) )) ”
  &&  “ (DirectedExtremum xs smaller_length (-1) last_row ) ”
  &&  “ ((-1) <= (row + step )) ”
  &&  “ ((row + step ) <= smaller_length) ”
  &&  “ ((-1) <= column) ”
  &&  “ (column <= larger_length) ”
  &&  “ (step = (-1)) ”
  &&  “ (first_row >= (row + step )) ”
  &&  “ ((row + step ) >= (last_row - 1 )) ”
  &&  “ (first_column >= column) ”
  &&  “ (column >= (last_column - 1 )) ”
  &&  “ (0 <= row_minimum) ”
  &&  “ (row_minimum <= 1000000000) ”
  &&  “ ((-1) <= column_maximum) ”
  &&  “ (column_maximum < 1000000000) ”
  &&  “ (column <> first_column) ”
  &&  “ (column = (last_column + step )) ”
  &&  “ (AlignmentFrontier xs ys first_row first_column (row + step ) column step row_minimum column_maximum ) ”
  &&  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys ))
.

Definition scan_less_path_entail_wit_4_2 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller: Z) (larger: Z) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (current: Z) (column_maximum: Z)  (PreH1 : (current < column_maximum)) (PreH2 : (column = (last_column + step ))) (PreH3 : (1 <= smaller_length)) (PreH4 : (smaller_length <= 500000)) (PreH5 : (1 <= larger_length)) (PreH6 : (larger_length <= 500000)) (PreH7 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH9 : (0 <= first_row)) (PreH10 : (first_row < smaller_length)) (PreH11 : (0 <= last_row)) (PreH12 : (last_row < smaller_length)) (PreH13 : (0 <= first_column)) (PreH14 : (first_column < larger_length)) (PreH15 : (0 <= last_column)) (PreH16 : (last_column < larger_length)) (PreH17 : ((step * step ) = 1)) (PreH18 : (0 <= (step * (last_row - first_row ) ))) (PreH19 : (0 <= (step * (last_column - first_column ) ))) (PreH20 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH21 : ((-1) <= row)) (PreH22 : (row <= smaller_length)) (PreH23 : ((-1) <= column)) (PreH24 : (column <= larger_length)) (PreH25 : (step = 1)) (PreH26 : (first_row <= row)) (PreH27 : (row <= last_row)) (PreH28 : (first_column <= column)) (PreH29 : (column <= (last_column + 1 ))) (PreH30 : (0 <= row)) (PreH31 : (row < smaller_length)) (PreH32 : (row_minimum = current)) (PreH33 : (current = ((@Znth Z) (row) (xs) (0)))) (PreH34 : (0 <= current)) (PreH35 : (current < 1000000000)) (PreH36 : ((column = first_column) -> (row = first_row))) (PreH37 : ((-1) <= column_maximum)) (PreH38 : (column_maximum < 1000000000)) (PreH39 : (AlignmentFrontier xs ys first_row first_column (row + step ) column step row_minimum column_maximum )),
  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
|--
  (“ (1 <= smaller_length) ”
  &&  “ (smaller_length <= 500000) ”
  &&  “ (1 <= larger_length) ”
  &&  “ (larger_length <= 500000) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000))) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000))) ”
  &&  “ (0 <= first_row) ”
  &&  “ (first_row < smaller_length) ”
  &&  “ (0 <= last_row) ”
  &&  “ (last_row < smaller_length) ”
  &&  “ (0 <= first_column) ”
  &&  “ (first_column < larger_length) ”
  &&  “ (0 <= last_column) ”
  &&  “ (last_column < larger_length) ”
  &&  “ ((step * step ) = 1) ”
  &&  “ (0 <= (step * (last_row - first_row ) )) ”
  &&  “ (0 <= (step * (last_column - first_column ) )) ”
  &&  “ (DirectedExtremum xs smaller_length (-1) last_row ) ”
  &&  “ ((-1) <= (row + step )) ”
  &&  “ ((row + step ) <= smaller_length) ”
  &&  “ ((-1) <= column) ”
  &&  “ (column <= larger_length) ”
  &&  “ (step = 1) ”
  &&  “ (first_row <= (row + step )) ”
  &&  “ ((row + step ) <= (last_row + 1 )) ”
  &&  “ (first_column <= column) ”
  &&  “ (column <= (last_column + 1 )) ”
  &&  “ (0 <= row_minimum) ”
  &&  “ (row_minimum <= 1000000000) ”
  &&  “ ((-1) <= column_maximum) ”
  &&  “ (column_maximum < 1000000000) ”
  &&  “ (column <> first_column) ”
  &&  “ (((@Znth Z) (column) (ys) (0)) <= row_minimum) ”
  &&  “ (AlignmentFrontier xs ys first_row first_column (row + step ) column step row_minimum column_maximum ) ”
  &&  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys ))
  ||
  (“ (1 <= smaller_length) ”
  &&  “ (smaller_length <= 500000) ”
  &&  “ (1 <= larger_length) ”
  &&  “ (larger_length <= 500000) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000))) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000))) ”
  &&  “ (0 <= first_row) ”
  &&  “ (first_row < smaller_length) ”
  &&  “ (0 <= last_row) ”
  &&  “ (last_row < smaller_length) ”
  &&  “ (0 <= first_column) ”
  &&  “ (first_column < larger_length) ”
  &&  “ (0 <= last_column) ”
  &&  “ (last_column < larger_length) ”
  &&  “ ((step * step ) = 1) ”
  &&  “ (0 <= (step * (last_row - first_row ) )) ”
  &&  “ (0 <= (step * (last_column - first_column ) )) ”
  &&  “ (DirectedExtremum xs smaller_length (-1) last_row ) ”
  &&  “ ((-1) <= (row + step )) ”
  &&  “ ((row + step ) <= smaller_length) ”
  &&  “ ((-1) <= column) ”
  &&  “ (column <= larger_length) ”
  &&  “ (step = 1) ”
  &&  “ (first_row <= (row + step )) ”
  &&  “ ((row + step ) <= (last_row + 1 )) ”
  &&  “ (first_column <= column) ”
  &&  “ (column <= (last_column + 1 )) ”
  &&  “ (0 <= row_minimum) ”
  &&  “ (row_minimum <= 1000000000) ”
  &&  “ ((-1) <= column_maximum) ”
  &&  “ (column_maximum < 1000000000) ”
  &&  “ (column <> first_column) ”
  &&  “ (column = (last_column + step )) ”
  &&  “ (AlignmentFrontier xs ys first_row first_column (row + step ) column step row_minimum column_maximum ) ”
  &&  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys ))
.

Definition scan_less_path_entail_wit_4_3 :=
(
forall (xs: (@list Z)) (ys: (@list Z)) (smaller: Z) (larger: Z) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (current: Z) (column_maximum: Z)  (PreH1 : (current < column_maximum)) (PreH2 : ((Znth column ys 0) <= row_minimum)) (PreH3 : (column <> (last_column + step ))) (PreH4 : (1 <= smaller_length)) (PreH5 : (smaller_length <= 500000)) (PreH6 : (1 <= larger_length)) (PreH7 : (larger_length <= 500000)) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH9 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH10 : (0 <= first_row)) (PreH11 : (first_row < smaller_length)) (PreH12 : (0 <= last_row)) (PreH13 : (last_row < smaller_length)) (PreH14 : (0 <= first_column)) (PreH15 : (first_column < larger_length)) (PreH16 : (0 <= last_column)) (PreH17 : (last_column < larger_length)) (PreH18 : ((step * step ) = 1)) (PreH19 : (0 <= (step * (last_row - first_row ) ))) (PreH20 : (0 <= (step * (last_column - first_column ) ))) (PreH21 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH22 : ((-1) <= row)) (PreH23 : (row <= smaller_length)) (PreH24 : ((-1) <= column)) (PreH25 : (column <= larger_length)) (PreH26 : (step = 1)) (PreH27 : (first_row <= row)) (PreH28 : (row <= last_row)) (PreH29 : (first_column <= column)) (PreH30 : (column <= (last_column + 1 ))) (PreH31 : (0 <= row)) (PreH32 : (row < smaller_length)) (PreH33 : (row_minimum = current)) (PreH34 : (current = ((@Znth Z) (row) (xs) (0)))) (PreH35 : (0 <= current)) (PreH36 : (current < 1000000000)) (PreH37 : ((column = first_column) -> (row = first_row))) (PreH38 : ((-1) <= column_maximum)) (PreH39 : (column_maximum < 1000000000)) (PreH40 : (AlignmentFrontier xs ys first_row first_column (row + step ) column step row_minimum column_maximum )),
  (IntArray.full larger larger_length ys )
  **  (IntArray.full smaller smaller_length xs )
|--
  “ (1 <= smaller_length) ”
  &&  “ (smaller_length <= 500000) ”
  &&  “ (1 <= larger_length) ”
  &&  “ (larger_length <= 500000) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000))) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000))) ”
  &&  “ (0 <= first_row) ”
  &&  “ (first_row < smaller_length) ”
  &&  “ (0 <= last_row) ”
  &&  “ (last_row < smaller_length) ”
  &&  “ (0 <= first_column) ”
  &&  “ (first_column < larger_length) ”
  &&  “ (0 <= last_column) ”
  &&  “ (last_column < larger_length) ”
  &&  “ ((step * step ) = 1) ”
  &&  “ (0 <= (step * (last_row - first_row ) )) ”
  &&  “ (0 <= (step * (last_column - first_column ) )) ”
  &&  “ (DirectedExtremum xs smaller_length (-1) last_row ) ”
  &&  “ ((-1) <= (row + step )) ”
  &&  “ ((row + step ) <= smaller_length) ”
  &&  “ ((-1) <= column) ”
  &&  “ (column <= larger_length) ”
  &&  “ (step = 1) ”
  &&  “ (first_row <= (row + step )) ”
  &&  “ ((row + step ) <= (last_row + 1 )) ”
  &&  “ (first_column <= column) ”
  &&  “ (column <= (last_column + 1 )) ”
  &&  “ (0 <= row_minimum) ”
  &&  “ (row_minimum <= 1000000000) ”
  &&  “ ((-1) <= column_maximum) ”
  &&  “ (column_maximum < 1000000000) ”
  &&  “ (column <> first_column) ”
  &&  “ (((@Znth Z) (column) (ys) (0)) <= row_minimum) ”
  &&  “ (AlignmentFrontier xs ys first_row first_column (row + step ) column step row_minimum column_maximum ) ”
  &&  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
) \/
(
forall (xs: (@list Z)) (ys: (@list Z)) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (current: Z) (column_maximum: Z)  (PreH1 : (current < column_maximum)) (PreH2 : ((Znth column ys 0) <= row_minimum)) (PreH3 : (column <> (last_column + step ))) (PreH4 : (1 <= smaller_length)) (PreH5 : (smaller_length <= 500000)) (PreH6 : (1 <= larger_length)) (PreH7 : (larger_length <= 500000)) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH9 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH10 : (0 <= first_row)) (PreH11 : (first_row < smaller_length)) (PreH12 : (0 <= last_row)) (PreH13 : (last_row < smaller_length)) (PreH14 : (0 <= first_column)) (PreH15 : (first_column < larger_length)) (PreH16 : (0 <= last_column)) (PreH17 : (last_column < larger_length)) (PreH18 : ((step * step ) = 1)) (PreH19 : (0 <= (step * (last_row - first_row ) ))) (PreH20 : (0 <= (step * (last_column - first_column ) ))) (PreH21 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH22 : ((-1) <= row)) (PreH23 : (row <= smaller_length)) (PreH24 : ((-1) <= column)) (PreH25 : (column <= larger_length)) (PreH26 : (step = 1)) (PreH27 : (first_row <= row)) (PreH28 : (row <= last_row)) (PreH29 : (first_column <= column)) (PreH30 : (column <= (last_column + 1 ))) (PreH31 : (0 <= row)) (PreH32 : (row < smaller_length)) (PreH33 : (row_minimum = current)) (PreH34 : (current = ((@Znth Z) (row) (xs) (0)))) (PreH35 : (0 <= current)) (PreH36 : (current < 1000000000)) (PreH37 : ((column = first_column) -> (row = first_row))) (PreH38 : ((-1) <= column_maximum)) (PreH39 : (column_maximum < 1000000000)) (PreH40 : (AlignmentFrontier xs ys first_row first_column (row + step ) column step row_minimum column_maximum )),
  TT && emp 
|--
  “ (column <> first_column) ”
  &&  emp
).

Definition scan_less_path_entail_wit_4_3_split_goal_1 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (current: Z) (column_maximum: Z)  (PreH1 : (current < column_maximum)) (PreH2 : ((Znth column ys 0) <= row_minimum)) (PreH3 : (column <> (last_column + step ))) (PreH4 : (1 <= smaller_length)) (PreH5 : (smaller_length <= 500000)) (PreH6 : (1 <= larger_length)) (PreH7 : (larger_length <= 500000)) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH9 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH10 : (0 <= first_row)) (PreH11 : (first_row < smaller_length)) (PreH12 : (0 <= last_row)) (PreH13 : (last_row < smaller_length)) (PreH14 : (0 <= first_column)) (PreH15 : (first_column < larger_length)) (PreH16 : (0 <= last_column)) (PreH17 : (last_column < larger_length)) (PreH18 : ((step * step ) = 1)) (PreH19 : (0 <= (step * (last_row - first_row ) ))) (PreH20 : (0 <= (step * (last_column - first_column ) ))) (PreH21 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH22 : ((-1) <= row)) (PreH23 : (row <= smaller_length)) (PreH24 : ((-1) <= column)) (PreH25 : (column <= larger_length)) (PreH26 : (step = 1)) (PreH27 : (first_row <= row)) (PreH28 : (row <= last_row)) (PreH29 : (first_column <= column)) (PreH30 : (column <= (last_column + 1 ))) (PreH31 : (0 <= row)) (PreH32 : (row < smaller_length)) (PreH33 : (row_minimum = current)) (PreH34 : (current = ((@Znth Z) (row) (xs) (0)))) (PreH35 : (0 <= current)) (PreH36 : (current < 1000000000)) (PreH37 : ((column = first_column) -> (row = first_row))) (PreH38 : ((-1) <= column_maximum)) (PreH39 : (column_maximum < 1000000000)) (PreH40 : (AlignmentFrontier xs ys first_row first_column (row + step ) column step row_minimum column_maximum )),
  (column <> first_column)
.

Definition scan_less_path_entail_wit_4_4 :=
(
forall (xs: (@list Z)) (ys: (@list Z)) (smaller: Z) (larger: Z) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (current: Z) (column_maximum: Z)  (PreH1 : (current < column_maximum)) (PreH2 : ((Znth column ys 0) <= row_minimum)) (PreH3 : (column <> (last_column + step ))) (PreH4 : (1 <= smaller_length)) (PreH5 : (smaller_length <= 500000)) (PreH6 : (1 <= larger_length)) (PreH7 : (larger_length <= 500000)) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH9 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH10 : (0 <= first_row)) (PreH11 : (first_row < smaller_length)) (PreH12 : (0 <= last_row)) (PreH13 : (last_row < smaller_length)) (PreH14 : (0 <= first_column)) (PreH15 : (first_column < larger_length)) (PreH16 : (0 <= last_column)) (PreH17 : (last_column < larger_length)) (PreH18 : ((step * step ) = 1)) (PreH19 : (0 <= (step * (last_row - first_row ) ))) (PreH20 : (0 <= (step * (last_column - first_column ) ))) (PreH21 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH22 : ((-1) <= row)) (PreH23 : (row <= smaller_length)) (PreH24 : ((-1) <= column)) (PreH25 : (column <= larger_length)) (PreH26 : (step = (-1))) (PreH27 : (first_row >= row)) (PreH28 : (row >= last_row)) (PreH29 : (first_column >= column)) (PreH30 : (column >= (last_column - 1 ))) (PreH31 : (0 <= row)) (PreH32 : (row < smaller_length)) (PreH33 : (row_minimum = current)) (PreH34 : (current = ((@Znth Z) (row) (xs) (0)))) (PreH35 : (0 <= current)) (PreH36 : (current < 1000000000)) (PreH37 : ((column = first_column) -> (row = first_row))) (PreH38 : ((-1) <= column_maximum)) (PreH39 : (column_maximum < 1000000000)) (PreH40 : (AlignmentFrontier xs ys first_row first_column (row + step ) column step row_minimum column_maximum )),
  (IntArray.full larger larger_length ys )
  **  (IntArray.full smaller smaller_length xs )
|--
  “ (1 <= smaller_length) ”
  &&  “ (smaller_length <= 500000) ”
  &&  “ (1 <= larger_length) ”
  &&  “ (larger_length <= 500000) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000))) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000))) ”
  &&  “ (0 <= first_row) ”
  &&  “ (first_row < smaller_length) ”
  &&  “ (0 <= last_row) ”
  &&  “ (last_row < smaller_length) ”
  &&  “ (0 <= first_column) ”
  &&  “ (first_column < larger_length) ”
  &&  “ (0 <= last_column) ”
  &&  “ (last_column < larger_length) ”
  &&  “ ((step * step ) = 1) ”
  &&  “ (0 <= (step * (last_row - first_row ) )) ”
  &&  “ (0 <= (step * (last_column - first_column ) )) ”
  &&  “ (DirectedExtremum xs smaller_length (-1) last_row ) ”
  &&  “ ((-1) <= (row + step )) ”
  &&  “ ((row + step ) <= smaller_length) ”
  &&  “ ((-1) <= column) ”
  &&  “ (column <= larger_length) ”
  &&  “ (step = (-1)) ”
  &&  “ (first_row >= (row + step )) ”
  &&  “ ((row + step ) >= (last_row - 1 )) ”
  &&  “ (first_column >= column) ”
  &&  “ (column >= (last_column - 1 )) ”
  &&  “ (0 <= row_minimum) ”
  &&  “ (row_minimum <= 1000000000) ”
  &&  “ ((-1) <= column_maximum) ”
  &&  “ (column_maximum < 1000000000) ”
  &&  “ (column <> first_column) ”
  &&  “ (((@Znth Z) (column) (ys) (0)) <= row_minimum) ”
  &&  “ (AlignmentFrontier xs ys first_row first_column (row + step ) column step row_minimum column_maximum ) ”
  &&  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
) \/
(
forall (xs: (@list Z)) (ys: (@list Z)) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (current: Z) (column_maximum: Z)  (PreH1 : (current < column_maximum)) (PreH2 : ((Znth column ys 0) <= row_minimum)) (PreH3 : (column <> (last_column + step ))) (PreH4 : (1 <= smaller_length)) (PreH5 : (smaller_length <= 500000)) (PreH6 : (1 <= larger_length)) (PreH7 : (larger_length <= 500000)) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH9 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH10 : (0 <= first_row)) (PreH11 : (first_row < smaller_length)) (PreH12 : (0 <= last_row)) (PreH13 : (last_row < smaller_length)) (PreH14 : (0 <= first_column)) (PreH15 : (first_column < larger_length)) (PreH16 : (0 <= last_column)) (PreH17 : (last_column < larger_length)) (PreH18 : ((step * step ) = 1)) (PreH19 : (0 <= (step * (last_row - first_row ) ))) (PreH20 : (0 <= (step * (last_column - first_column ) ))) (PreH21 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH22 : ((-1) <= row)) (PreH23 : (row <= smaller_length)) (PreH24 : ((-1) <= column)) (PreH25 : (column <= larger_length)) (PreH26 : (step = (-1))) (PreH27 : (first_row >= row)) (PreH28 : (row >= last_row)) (PreH29 : (first_column >= column)) (PreH30 : (column >= (last_column - 1 ))) (PreH31 : (0 <= row)) (PreH32 : (row < smaller_length)) (PreH33 : (row_minimum = current)) (PreH34 : (current = ((@Znth Z) (row) (xs) (0)))) (PreH35 : (0 <= current)) (PreH36 : (current < 1000000000)) (PreH37 : ((column = first_column) -> (row = first_row))) (PreH38 : ((-1) <= column_maximum)) (PreH39 : (column_maximum < 1000000000)) (PreH40 : (AlignmentFrontier xs ys first_row first_column (row + step ) column step row_minimum column_maximum )),
  TT && emp 
|--
  “ (column <> first_column) ”
  &&  emp
).

Definition scan_less_path_entail_wit_4_4_split_goal_1 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (current: Z) (column_maximum: Z)  (PreH1 : (current < column_maximum)) (PreH2 : ((Znth column ys 0) <= row_minimum)) (PreH3 : (column <> (last_column + step ))) (PreH4 : (1 <= smaller_length)) (PreH5 : (smaller_length <= 500000)) (PreH6 : (1 <= larger_length)) (PreH7 : (larger_length <= 500000)) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH9 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH10 : (0 <= first_row)) (PreH11 : (first_row < smaller_length)) (PreH12 : (0 <= last_row)) (PreH13 : (last_row < smaller_length)) (PreH14 : (0 <= first_column)) (PreH15 : (first_column < larger_length)) (PreH16 : (0 <= last_column)) (PreH17 : (last_column < larger_length)) (PreH18 : ((step * step ) = 1)) (PreH19 : (0 <= (step * (last_row - first_row ) ))) (PreH20 : (0 <= (step * (last_column - first_column ) ))) (PreH21 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH22 : ((-1) <= row)) (PreH23 : (row <= smaller_length)) (PreH24 : ((-1) <= column)) (PreH25 : (column <= larger_length)) (PreH26 : (step = (-1))) (PreH27 : (first_row >= row)) (PreH28 : (row >= last_row)) (PreH29 : (first_column >= column)) (PreH30 : (column >= (last_column - 1 ))) (PreH31 : (0 <= row)) (PreH32 : (row < smaller_length)) (PreH33 : (row_minimum = current)) (PreH34 : (current = ((@Znth Z) (row) (xs) (0)))) (PreH35 : (0 <= current)) (PreH36 : (current < 1000000000)) (PreH37 : ((column = first_column) -> (row = first_row))) (PreH38 : ((-1) <= column_maximum)) (PreH39 : (column_maximum < 1000000000)) (PreH40 : (AlignmentFrontier xs ys first_row first_column (row + step ) column step row_minimum column_maximum )),
  (column <> first_column)
.

Definition scan_less_path_entail_wit_4_5 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller: Z) (larger: Z) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (column_maximum: Z)  (PreH1 : ((Znth row xs 0) < column_maximum)) (PreH2 : ((Znth row xs 0) >= row_minimum)) (PreH3 : (row <> (last_row + step ))) (PreH4 : (1 <= smaller_length)) (PreH5 : (smaller_length <= 500000)) (PreH6 : (1 <= larger_length)) (PreH7 : (larger_length <= 500000)) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH9 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH10 : (0 <= first_row)) (PreH11 : (first_row < smaller_length)) (PreH12 : (0 <= last_row)) (PreH13 : (last_row < smaller_length)) (PreH14 : (0 <= first_column)) (PreH15 : (first_column < larger_length)) (PreH16 : (0 <= last_column)) (PreH17 : (last_column < larger_length)) (PreH18 : ((step * step ) = 1)) (PreH19 : (0 <= (step * (last_row - first_row ) ))) (PreH20 : (0 <= (step * (last_column - first_column ) ))) (PreH21 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH22 : ((-1) <= row)) (PreH23 : (row <= smaller_length)) (PreH24 : ((-1) <= column)) (PreH25 : (column <= larger_length)) (PreH26 : (step = (-1))) (PreH27 : (first_row >= row)) (PreH28 : (row >= (last_row - 1 ))) (PreH29 : (first_column >= column)) (PreH30 : (column >= (last_column - 1 ))) (PreH31 : (0 <= row_minimum)) (PreH32 : (row_minimum <= 1000000000)) (PreH33 : ((-1) <= column_maximum)) (PreH34 : (column_maximum < 1000000000)) (PreH35 : (row = first_row)) (PreH36 : (((@Znth Z) (column) (ys) (0)) <= row_minimum)) (PreH37 : (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum )),
  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
|--
  (“ (1 <= smaller_length) ”
  &&  “ (smaller_length <= 500000) ”
  &&  “ (1 <= larger_length) ”
  &&  “ (larger_length <= 500000) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000))) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000))) ”
  &&  “ (0 <= first_row) ”
  &&  “ (first_row < smaller_length) ”
  &&  “ (0 <= last_row) ”
  &&  “ (last_row < smaller_length) ”
  &&  “ (0 <= first_column) ”
  &&  “ (first_column < larger_length) ”
  &&  “ (0 <= last_column) ”
  &&  “ (last_column < larger_length) ”
  &&  “ ((step * step ) = 1) ”
  &&  “ (0 <= (step * (last_row - first_row ) )) ”
  &&  “ (0 <= (step * (last_column - first_column ) )) ”
  &&  “ (DirectedExtremum xs smaller_length (-1) last_row ) ”
  &&  “ ((-1) <= (row + step )) ”
  &&  “ ((row + step ) <= smaller_length) ”
  &&  “ ((-1) <= column) ”
  &&  “ (column <= larger_length) ”
  &&  “ (step = (-1)) ”
  &&  “ (first_row >= (row + step )) ”
  &&  “ ((row + step ) >= (last_row - 1 )) ”
  &&  “ (first_column >= column) ”
  &&  “ (column >= (last_column - 1 )) ”
  &&  “ (0 <= row_minimum) ”
  &&  “ (row_minimum <= 1000000000) ”
  &&  “ ((-1) <= column_maximum) ”
  &&  “ (column_maximum < 1000000000) ”
  &&  “ (column <> first_column) ”
  &&  “ (((@Znth Z) (column) (ys) (0)) <= row_minimum) ”
  &&  “ (AlignmentFrontier xs ys first_row first_column (row + step ) column step row_minimum column_maximum ) ”
  &&  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys ))
  ||
  (“ (1 <= smaller_length) ”
  &&  “ (smaller_length <= 500000) ”
  &&  “ (1 <= larger_length) ”
  &&  “ (larger_length <= 500000) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000))) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000))) ”
  &&  “ (0 <= first_row) ”
  &&  “ (first_row < smaller_length) ”
  &&  “ (0 <= last_row) ”
  &&  “ (last_row < smaller_length) ”
  &&  “ (0 <= first_column) ”
  &&  “ (first_column < larger_length) ”
  &&  “ (0 <= last_column) ”
  &&  “ (last_column < larger_length) ”
  &&  “ ((step * step ) = 1) ”
  &&  “ (0 <= (step * (last_row - first_row ) )) ”
  &&  “ (0 <= (step * (last_column - first_column ) )) ”
  &&  “ (DirectedExtremum xs smaller_length (-1) last_row ) ”
  &&  “ ((-1) <= (row + step )) ”
  &&  “ ((row + step ) <= smaller_length) ”
  &&  “ ((-1) <= column) ”
  &&  “ (column <= larger_length) ”
  &&  “ (step = (-1)) ”
  &&  “ (first_row >= (row + step )) ”
  &&  “ ((row + step ) >= (last_row - 1 )) ”
  &&  “ (first_column >= column) ”
  &&  “ (column >= (last_column - 1 )) ”
  &&  “ (0 <= row_minimum) ”
  &&  “ (row_minimum <= 1000000000) ”
  &&  “ ((-1) <= column_maximum) ”
  &&  “ (column_maximum < 1000000000) ”
  &&  “ (column <> first_column) ”
  &&  “ (column = (last_column + step )) ”
  &&  “ (AlignmentFrontier xs ys first_row first_column (row + step ) column step row_minimum column_maximum ) ”
  &&  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys ))
.

Definition scan_less_path_entail_wit_4_6 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller: Z) (larger: Z) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (column_maximum: Z)  (PreH1 : ((Znth row xs 0) < column_maximum)) (PreH2 : ((Znth row xs 0) >= row_minimum)) (PreH3 : (row <> (last_row + step ))) (PreH4 : (1 <= smaller_length)) (PreH5 : (smaller_length <= 500000)) (PreH6 : (1 <= larger_length)) (PreH7 : (larger_length <= 500000)) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH9 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH10 : (0 <= first_row)) (PreH11 : (first_row < smaller_length)) (PreH12 : (0 <= last_row)) (PreH13 : (last_row < smaller_length)) (PreH14 : (0 <= first_column)) (PreH15 : (first_column < larger_length)) (PreH16 : (0 <= last_column)) (PreH17 : (last_column < larger_length)) (PreH18 : ((step * step ) = 1)) (PreH19 : (0 <= (step * (last_row - first_row ) ))) (PreH20 : (0 <= (step * (last_column - first_column ) ))) (PreH21 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH22 : ((-1) <= row)) (PreH23 : (row <= smaller_length)) (PreH24 : ((-1) <= column)) (PreH25 : (column <= larger_length)) (PreH26 : (step = (-1))) (PreH27 : (first_row >= row)) (PreH28 : (row >= (last_row - 1 ))) (PreH29 : (first_column >= column)) (PreH30 : (column >= (last_column - 1 ))) (PreH31 : (0 <= row_minimum)) (PreH32 : (row_minimum <= 1000000000)) (PreH33 : ((-1) <= column_maximum)) (PreH34 : (column_maximum < 1000000000)) (PreH35 : (row = first_row)) (PreH36 : (column = (last_column + step ))) (PreH37 : (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum )),
  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
|--
  (“ (1 <= smaller_length) ”
  &&  “ (smaller_length <= 500000) ”
  &&  “ (1 <= larger_length) ”
  &&  “ (larger_length <= 500000) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000))) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000))) ”
  &&  “ (0 <= first_row) ”
  &&  “ (first_row < smaller_length) ”
  &&  “ (0 <= last_row) ”
  &&  “ (last_row < smaller_length) ”
  &&  “ (0 <= first_column) ”
  &&  “ (first_column < larger_length) ”
  &&  “ (0 <= last_column) ”
  &&  “ (last_column < larger_length) ”
  &&  “ ((step * step ) = 1) ”
  &&  “ (0 <= (step * (last_row - first_row ) )) ”
  &&  “ (0 <= (step * (last_column - first_column ) )) ”
  &&  “ (DirectedExtremum xs smaller_length (-1) last_row ) ”
  &&  “ ((-1) <= (row + step )) ”
  &&  “ ((row + step ) <= smaller_length) ”
  &&  “ ((-1) <= column) ”
  &&  “ (column <= larger_length) ”
  &&  “ (step = (-1)) ”
  &&  “ (first_row >= (row + step )) ”
  &&  “ ((row + step ) >= (last_row - 1 )) ”
  &&  “ (first_column >= column) ”
  &&  “ (column >= (last_column - 1 )) ”
  &&  “ (0 <= row_minimum) ”
  &&  “ (row_minimum <= 1000000000) ”
  &&  “ ((-1) <= column_maximum) ”
  &&  “ (column_maximum < 1000000000) ”
  &&  “ (column <> first_column) ”
  &&  “ (((@Znth Z) (column) (ys) (0)) <= row_minimum) ”
  &&  “ (AlignmentFrontier xs ys first_row first_column (row + step ) column step row_minimum column_maximum ) ”
  &&  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys ))
  ||
  (“ (1 <= smaller_length) ”
  &&  “ (smaller_length <= 500000) ”
  &&  “ (1 <= larger_length) ”
  &&  “ (larger_length <= 500000) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000))) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000))) ”
  &&  “ (0 <= first_row) ”
  &&  “ (first_row < smaller_length) ”
  &&  “ (0 <= last_row) ”
  &&  “ (last_row < smaller_length) ”
  &&  “ (0 <= first_column) ”
  &&  “ (first_column < larger_length) ”
  &&  “ (0 <= last_column) ”
  &&  “ (last_column < larger_length) ”
  &&  “ ((step * step ) = 1) ”
  &&  “ (0 <= (step * (last_row - first_row ) )) ”
  &&  “ (0 <= (step * (last_column - first_column ) )) ”
  &&  “ (DirectedExtremum xs smaller_length (-1) last_row ) ”
  &&  “ ((-1) <= (row + step )) ”
  &&  “ ((row + step ) <= smaller_length) ”
  &&  “ ((-1) <= column) ”
  &&  “ (column <= larger_length) ”
  &&  “ (step = (-1)) ”
  &&  “ (first_row >= (row + step )) ”
  &&  “ ((row + step ) >= (last_row - 1 )) ”
  &&  “ (first_column >= column) ”
  &&  “ (column >= (last_column - 1 )) ”
  &&  “ (0 <= row_minimum) ”
  &&  “ (row_minimum <= 1000000000) ”
  &&  “ ((-1) <= column_maximum) ”
  &&  “ (column_maximum < 1000000000) ”
  &&  “ (column <> first_column) ”
  &&  “ (column = (last_column + step )) ”
  &&  “ (AlignmentFrontier xs ys first_row first_column (row + step ) column step row_minimum column_maximum ) ”
  &&  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys ))
.

Definition scan_less_path_entail_wit_4_7 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller: Z) (larger: Z) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (column_maximum: Z)  (PreH1 : ((Znth row xs 0) < column_maximum)) (PreH2 : ((Znth row xs 0) >= row_minimum)) (PreH3 : (row <> (last_row + step ))) (PreH4 : (1 <= smaller_length)) (PreH5 : (smaller_length <= 500000)) (PreH6 : (1 <= larger_length)) (PreH7 : (larger_length <= 500000)) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH9 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH10 : (0 <= first_row)) (PreH11 : (first_row < smaller_length)) (PreH12 : (0 <= last_row)) (PreH13 : (last_row < smaller_length)) (PreH14 : (0 <= first_column)) (PreH15 : (first_column < larger_length)) (PreH16 : (0 <= last_column)) (PreH17 : (last_column < larger_length)) (PreH18 : ((step * step ) = 1)) (PreH19 : (0 <= (step * (last_row - first_row ) ))) (PreH20 : (0 <= (step * (last_column - first_column ) ))) (PreH21 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH22 : ((-1) <= row)) (PreH23 : (row <= smaller_length)) (PreH24 : ((-1) <= column)) (PreH25 : (column <= larger_length)) (PreH26 : (step = (-1))) (PreH27 : (first_row >= row)) (PreH28 : (row >= (last_row - 1 ))) (PreH29 : (first_column >= column)) (PreH30 : (column >= (last_column - 1 ))) (PreH31 : (0 <= row_minimum)) (PreH32 : (row_minimum <= 1000000000)) (PreH33 : ((-1) <= column_maximum)) (PreH34 : (column_maximum < 1000000000)) (PreH35 : (column <> first_column)) (PreH36 : (((@Znth Z) (column) (ys) (0)) <= row_minimum)) (PreH37 : (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum )),
  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
|--
  (“ (1 <= smaller_length) ”
  &&  “ (smaller_length <= 500000) ”
  &&  “ (1 <= larger_length) ”
  &&  “ (larger_length <= 500000) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000))) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000))) ”
  &&  “ (0 <= first_row) ”
  &&  “ (first_row < smaller_length) ”
  &&  “ (0 <= last_row) ”
  &&  “ (last_row < smaller_length) ”
  &&  “ (0 <= first_column) ”
  &&  “ (first_column < larger_length) ”
  &&  “ (0 <= last_column) ”
  &&  “ (last_column < larger_length) ”
  &&  “ ((step * step ) = 1) ”
  &&  “ (0 <= (step * (last_row - first_row ) )) ”
  &&  “ (0 <= (step * (last_column - first_column ) )) ”
  &&  “ (DirectedExtremum xs smaller_length (-1) last_row ) ”
  &&  “ ((-1) <= (row + step )) ”
  &&  “ ((row + step ) <= smaller_length) ”
  &&  “ ((-1) <= column) ”
  &&  “ (column <= larger_length) ”
  &&  “ (step = (-1)) ”
  &&  “ (first_row >= (row + step )) ”
  &&  “ ((row + step ) >= (last_row - 1 )) ”
  &&  “ (first_column >= column) ”
  &&  “ (column >= (last_column - 1 )) ”
  &&  “ (0 <= row_minimum) ”
  &&  “ (row_minimum <= 1000000000) ”
  &&  “ ((-1) <= column_maximum) ”
  &&  “ (column_maximum < 1000000000) ”
  &&  “ (column <> first_column) ”
  &&  “ (((@Znth Z) (column) (ys) (0)) <= row_minimum) ”
  &&  “ (AlignmentFrontier xs ys first_row first_column (row + step ) column step row_minimum column_maximum ) ”
  &&  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys ))
  ||
  (“ (1 <= smaller_length) ”
  &&  “ (smaller_length <= 500000) ”
  &&  “ (1 <= larger_length) ”
  &&  “ (larger_length <= 500000) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000))) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000))) ”
  &&  “ (0 <= first_row) ”
  &&  “ (first_row < smaller_length) ”
  &&  “ (0 <= last_row) ”
  &&  “ (last_row < smaller_length) ”
  &&  “ (0 <= first_column) ”
  &&  “ (first_column < larger_length) ”
  &&  “ (0 <= last_column) ”
  &&  “ (last_column < larger_length) ”
  &&  “ ((step * step ) = 1) ”
  &&  “ (0 <= (step * (last_row - first_row ) )) ”
  &&  “ (0 <= (step * (last_column - first_column ) )) ”
  &&  “ (DirectedExtremum xs smaller_length (-1) last_row ) ”
  &&  “ ((-1) <= (row + step )) ”
  &&  “ ((row + step ) <= smaller_length) ”
  &&  “ ((-1) <= column) ”
  &&  “ (column <= larger_length) ”
  &&  “ (step = (-1)) ”
  &&  “ (first_row >= (row + step )) ”
  &&  “ ((row + step ) >= (last_row - 1 )) ”
  &&  “ (first_column >= column) ”
  &&  “ (column >= (last_column - 1 )) ”
  &&  “ (0 <= row_minimum) ”
  &&  “ (row_minimum <= 1000000000) ”
  &&  “ ((-1) <= column_maximum) ”
  &&  “ (column_maximum < 1000000000) ”
  &&  “ (column <> first_column) ”
  &&  “ (column = (last_column + step )) ”
  &&  “ (AlignmentFrontier xs ys first_row first_column (row + step ) column step row_minimum column_maximum ) ”
  &&  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys ))
.

Definition scan_less_path_entail_wit_4_8 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller: Z) (larger: Z) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (column_maximum: Z)  (PreH1 : ((Znth row xs 0) < column_maximum)) (PreH2 : ((Znth row xs 0) >= row_minimum)) (PreH3 : (row <> (last_row + step ))) (PreH4 : (1 <= smaller_length)) (PreH5 : (smaller_length <= 500000)) (PreH6 : (1 <= larger_length)) (PreH7 : (larger_length <= 500000)) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH9 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH10 : (0 <= first_row)) (PreH11 : (first_row < smaller_length)) (PreH12 : (0 <= last_row)) (PreH13 : (last_row < smaller_length)) (PreH14 : (0 <= first_column)) (PreH15 : (first_column < larger_length)) (PreH16 : (0 <= last_column)) (PreH17 : (last_column < larger_length)) (PreH18 : ((step * step ) = 1)) (PreH19 : (0 <= (step * (last_row - first_row ) ))) (PreH20 : (0 <= (step * (last_column - first_column ) ))) (PreH21 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH22 : ((-1) <= row)) (PreH23 : (row <= smaller_length)) (PreH24 : ((-1) <= column)) (PreH25 : (column <= larger_length)) (PreH26 : (step = (-1))) (PreH27 : (first_row >= row)) (PreH28 : (row >= (last_row - 1 ))) (PreH29 : (first_column >= column)) (PreH30 : (column >= (last_column - 1 ))) (PreH31 : (0 <= row_minimum)) (PreH32 : (row_minimum <= 1000000000)) (PreH33 : ((-1) <= column_maximum)) (PreH34 : (column_maximum < 1000000000)) (PreH35 : (column <> first_column)) (PreH36 : (column = (last_column + step ))) (PreH37 : (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum )),
  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
|--
  (“ (1 <= smaller_length) ”
  &&  “ (smaller_length <= 500000) ”
  &&  “ (1 <= larger_length) ”
  &&  “ (larger_length <= 500000) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000))) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000))) ”
  &&  “ (0 <= first_row) ”
  &&  “ (first_row < smaller_length) ”
  &&  “ (0 <= last_row) ”
  &&  “ (last_row < smaller_length) ”
  &&  “ (0 <= first_column) ”
  &&  “ (first_column < larger_length) ”
  &&  “ (0 <= last_column) ”
  &&  “ (last_column < larger_length) ”
  &&  “ ((step * step ) = 1) ”
  &&  “ (0 <= (step * (last_row - first_row ) )) ”
  &&  “ (0 <= (step * (last_column - first_column ) )) ”
  &&  “ (DirectedExtremum xs smaller_length (-1) last_row ) ”
  &&  “ ((-1) <= (row + step )) ”
  &&  “ ((row + step ) <= smaller_length) ”
  &&  “ ((-1) <= column) ”
  &&  “ (column <= larger_length) ”
  &&  “ (step = (-1)) ”
  &&  “ (first_row >= (row + step )) ”
  &&  “ ((row + step ) >= (last_row - 1 )) ”
  &&  “ (first_column >= column) ”
  &&  “ (column >= (last_column - 1 )) ”
  &&  “ (0 <= row_minimum) ”
  &&  “ (row_minimum <= 1000000000) ”
  &&  “ ((-1) <= column_maximum) ”
  &&  “ (column_maximum < 1000000000) ”
  &&  “ (column <> first_column) ”
  &&  “ (((@Znth Z) (column) (ys) (0)) <= row_minimum) ”
  &&  “ (AlignmentFrontier xs ys first_row first_column (row + step ) column step row_minimum column_maximum ) ”
  &&  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys ))
  ||
  (“ (1 <= smaller_length) ”
  &&  “ (smaller_length <= 500000) ”
  &&  “ (1 <= larger_length) ”
  &&  “ (larger_length <= 500000) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000))) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000))) ”
  &&  “ (0 <= first_row) ”
  &&  “ (first_row < smaller_length) ”
  &&  “ (0 <= last_row) ”
  &&  “ (last_row < smaller_length) ”
  &&  “ (0 <= first_column) ”
  &&  “ (first_column < larger_length) ”
  &&  “ (0 <= last_column) ”
  &&  “ (last_column < larger_length) ”
  &&  “ ((step * step ) = 1) ”
  &&  “ (0 <= (step * (last_row - first_row ) )) ”
  &&  “ (0 <= (step * (last_column - first_column ) )) ”
  &&  “ (DirectedExtremum xs smaller_length (-1) last_row ) ”
  &&  “ ((-1) <= (row + step )) ”
  &&  “ ((row + step ) <= smaller_length) ”
  &&  “ ((-1) <= column) ”
  &&  “ (column <= larger_length) ”
  &&  “ (step = (-1)) ”
  &&  “ (first_row >= (row + step )) ”
  &&  “ ((row + step ) >= (last_row - 1 )) ”
  &&  “ (first_column >= column) ”
  &&  “ (column >= (last_column - 1 )) ”
  &&  “ (0 <= row_minimum) ”
  &&  “ (row_minimum <= 1000000000) ”
  &&  “ ((-1) <= column_maximum) ”
  &&  “ (column_maximum < 1000000000) ”
  &&  “ (column <> first_column) ”
  &&  “ (column = (last_column + step )) ”
  &&  “ (AlignmentFrontier xs ys first_row first_column (row + step ) column step row_minimum column_maximum ) ”
  &&  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys ))
.

Definition scan_less_path_entail_wit_4_9 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller: Z) (larger: Z) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (column_maximum: Z)  (PreH1 : ((Znth row xs 0) < column_maximum)) (PreH2 : ((Znth row xs 0) >= row_minimum)) (PreH3 : (row <> (last_row + step ))) (PreH4 : (1 <= smaller_length)) (PreH5 : (smaller_length <= 500000)) (PreH6 : (1 <= larger_length)) (PreH7 : (larger_length <= 500000)) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH9 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH10 : (0 <= first_row)) (PreH11 : (first_row < smaller_length)) (PreH12 : (0 <= last_row)) (PreH13 : (last_row < smaller_length)) (PreH14 : (0 <= first_column)) (PreH15 : (first_column < larger_length)) (PreH16 : (0 <= last_column)) (PreH17 : (last_column < larger_length)) (PreH18 : ((step * step ) = 1)) (PreH19 : (0 <= (step * (last_row - first_row ) ))) (PreH20 : (0 <= (step * (last_column - first_column ) ))) (PreH21 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH22 : ((-1) <= row)) (PreH23 : (row <= smaller_length)) (PreH24 : ((-1) <= column)) (PreH25 : (column <= larger_length)) (PreH26 : (step = 1)) (PreH27 : (first_row <= row)) (PreH28 : (row <= (last_row + 1 ))) (PreH29 : (first_column <= column)) (PreH30 : (column <= (last_column + 1 ))) (PreH31 : (0 <= row_minimum)) (PreH32 : (row_minimum <= 1000000000)) (PreH33 : ((-1) <= column_maximum)) (PreH34 : (column_maximum < 1000000000)) (PreH35 : (row = first_row)) (PreH36 : (((@Znth Z) (column) (ys) (0)) <= row_minimum)) (PreH37 : (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum )),
  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
|--
  (“ (1 <= smaller_length) ”
  &&  “ (smaller_length <= 500000) ”
  &&  “ (1 <= larger_length) ”
  &&  “ (larger_length <= 500000) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000))) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000))) ”
  &&  “ (0 <= first_row) ”
  &&  “ (first_row < smaller_length) ”
  &&  “ (0 <= last_row) ”
  &&  “ (last_row < smaller_length) ”
  &&  “ (0 <= first_column) ”
  &&  “ (first_column < larger_length) ”
  &&  “ (0 <= last_column) ”
  &&  “ (last_column < larger_length) ”
  &&  “ ((step * step ) = 1) ”
  &&  “ (0 <= (step * (last_row - first_row ) )) ”
  &&  “ (0 <= (step * (last_column - first_column ) )) ”
  &&  “ (DirectedExtremum xs smaller_length (-1) last_row ) ”
  &&  “ ((-1) <= (row + step )) ”
  &&  “ ((row + step ) <= smaller_length) ”
  &&  “ ((-1) <= column) ”
  &&  “ (column <= larger_length) ”
  &&  “ (step = 1) ”
  &&  “ (first_row <= (row + step )) ”
  &&  “ ((row + step ) <= (last_row + 1 )) ”
  &&  “ (first_column <= column) ”
  &&  “ (column <= (last_column + 1 )) ”
  &&  “ (0 <= row_minimum) ”
  &&  “ (row_minimum <= 1000000000) ”
  &&  “ ((-1) <= column_maximum) ”
  &&  “ (column_maximum < 1000000000) ”
  &&  “ (column <> first_column) ”
  &&  “ (((@Znth Z) (column) (ys) (0)) <= row_minimum) ”
  &&  “ (AlignmentFrontier xs ys first_row first_column (row + step ) column step row_minimum column_maximum ) ”
  &&  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys ))
  ||
  (“ (1 <= smaller_length) ”
  &&  “ (smaller_length <= 500000) ”
  &&  “ (1 <= larger_length) ”
  &&  “ (larger_length <= 500000) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000))) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000))) ”
  &&  “ (0 <= first_row) ”
  &&  “ (first_row < smaller_length) ”
  &&  “ (0 <= last_row) ”
  &&  “ (last_row < smaller_length) ”
  &&  “ (0 <= first_column) ”
  &&  “ (first_column < larger_length) ”
  &&  “ (0 <= last_column) ”
  &&  “ (last_column < larger_length) ”
  &&  “ ((step * step ) = 1) ”
  &&  “ (0 <= (step * (last_row - first_row ) )) ”
  &&  “ (0 <= (step * (last_column - first_column ) )) ”
  &&  “ (DirectedExtremum xs smaller_length (-1) last_row ) ”
  &&  “ ((-1) <= (row + step )) ”
  &&  “ ((row + step ) <= smaller_length) ”
  &&  “ ((-1) <= column) ”
  &&  “ (column <= larger_length) ”
  &&  “ (step = 1) ”
  &&  “ (first_row <= (row + step )) ”
  &&  “ ((row + step ) <= (last_row + 1 )) ”
  &&  “ (first_column <= column) ”
  &&  “ (column <= (last_column + 1 )) ”
  &&  “ (0 <= row_minimum) ”
  &&  “ (row_minimum <= 1000000000) ”
  &&  “ ((-1) <= column_maximum) ”
  &&  “ (column_maximum < 1000000000) ”
  &&  “ (column <> first_column) ”
  &&  “ (column = (last_column + step )) ”
  &&  “ (AlignmentFrontier xs ys first_row first_column (row + step ) column step row_minimum column_maximum ) ”
  &&  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys ))
.

Definition scan_less_path_entail_wit_4_10 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller: Z) (larger: Z) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (column_maximum: Z)  (PreH1 : ((Znth row xs 0) < column_maximum)) (PreH2 : ((Znth row xs 0) >= row_minimum)) (PreH3 : (row <> (last_row + step ))) (PreH4 : (1 <= smaller_length)) (PreH5 : (smaller_length <= 500000)) (PreH6 : (1 <= larger_length)) (PreH7 : (larger_length <= 500000)) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH9 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH10 : (0 <= first_row)) (PreH11 : (first_row < smaller_length)) (PreH12 : (0 <= last_row)) (PreH13 : (last_row < smaller_length)) (PreH14 : (0 <= first_column)) (PreH15 : (first_column < larger_length)) (PreH16 : (0 <= last_column)) (PreH17 : (last_column < larger_length)) (PreH18 : ((step * step ) = 1)) (PreH19 : (0 <= (step * (last_row - first_row ) ))) (PreH20 : (0 <= (step * (last_column - first_column ) ))) (PreH21 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH22 : ((-1) <= row)) (PreH23 : (row <= smaller_length)) (PreH24 : ((-1) <= column)) (PreH25 : (column <= larger_length)) (PreH26 : (step = 1)) (PreH27 : (first_row <= row)) (PreH28 : (row <= (last_row + 1 ))) (PreH29 : (first_column <= column)) (PreH30 : (column <= (last_column + 1 ))) (PreH31 : (0 <= row_minimum)) (PreH32 : (row_minimum <= 1000000000)) (PreH33 : ((-1) <= column_maximum)) (PreH34 : (column_maximum < 1000000000)) (PreH35 : (row = first_row)) (PreH36 : (column = (last_column + step ))) (PreH37 : (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum )),
  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
|--
  (“ (1 <= smaller_length) ”
  &&  “ (smaller_length <= 500000) ”
  &&  “ (1 <= larger_length) ”
  &&  “ (larger_length <= 500000) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000))) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000))) ”
  &&  “ (0 <= first_row) ”
  &&  “ (first_row < smaller_length) ”
  &&  “ (0 <= last_row) ”
  &&  “ (last_row < smaller_length) ”
  &&  “ (0 <= first_column) ”
  &&  “ (first_column < larger_length) ”
  &&  “ (0 <= last_column) ”
  &&  “ (last_column < larger_length) ”
  &&  “ ((step * step ) = 1) ”
  &&  “ (0 <= (step * (last_row - first_row ) )) ”
  &&  “ (0 <= (step * (last_column - first_column ) )) ”
  &&  “ (DirectedExtremum xs smaller_length (-1) last_row ) ”
  &&  “ ((-1) <= (row + step )) ”
  &&  “ ((row + step ) <= smaller_length) ”
  &&  “ ((-1) <= column) ”
  &&  “ (column <= larger_length) ”
  &&  “ (step = 1) ”
  &&  “ (first_row <= (row + step )) ”
  &&  “ ((row + step ) <= (last_row + 1 )) ”
  &&  “ (first_column <= column) ”
  &&  “ (column <= (last_column + 1 )) ”
  &&  “ (0 <= row_minimum) ”
  &&  “ (row_minimum <= 1000000000) ”
  &&  “ ((-1) <= column_maximum) ”
  &&  “ (column_maximum < 1000000000) ”
  &&  “ (column <> first_column) ”
  &&  “ (((@Znth Z) (column) (ys) (0)) <= row_minimum) ”
  &&  “ (AlignmentFrontier xs ys first_row first_column (row + step ) column step row_minimum column_maximum ) ”
  &&  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys ))
  ||
  (“ (1 <= smaller_length) ”
  &&  “ (smaller_length <= 500000) ”
  &&  “ (1 <= larger_length) ”
  &&  “ (larger_length <= 500000) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000))) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000))) ”
  &&  “ (0 <= first_row) ”
  &&  “ (first_row < smaller_length) ”
  &&  “ (0 <= last_row) ”
  &&  “ (last_row < smaller_length) ”
  &&  “ (0 <= first_column) ”
  &&  “ (first_column < larger_length) ”
  &&  “ (0 <= last_column) ”
  &&  “ (last_column < larger_length) ”
  &&  “ ((step * step ) = 1) ”
  &&  “ (0 <= (step * (last_row - first_row ) )) ”
  &&  “ (0 <= (step * (last_column - first_column ) )) ”
  &&  “ (DirectedExtremum xs smaller_length (-1) last_row ) ”
  &&  “ ((-1) <= (row + step )) ”
  &&  “ ((row + step ) <= smaller_length) ”
  &&  “ ((-1) <= column) ”
  &&  “ (column <= larger_length) ”
  &&  “ (step = 1) ”
  &&  “ (first_row <= (row + step )) ”
  &&  “ ((row + step ) <= (last_row + 1 )) ”
  &&  “ (first_column <= column) ”
  &&  “ (column <= (last_column + 1 )) ”
  &&  “ (0 <= row_minimum) ”
  &&  “ (row_minimum <= 1000000000) ”
  &&  “ ((-1) <= column_maximum) ”
  &&  “ (column_maximum < 1000000000) ”
  &&  “ (column <> first_column) ”
  &&  “ (column = (last_column + step )) ”
  &&  “ (AlignmentFrontier xs ys first_row first_column (row + step ) column step row_minimum column_maximum ) ”
  &&  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys ))
.

Definition scan_less_path_entail_wit_4_11 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller: Z) (larger: Z) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (column_maximum: Z)  (PreH1 : ((Znth row xs 0) < column_maximum)) (PreH2 : ((Znth row xs 0) >= row_minimum)) (PreH3 : (row <> (last_row + step ))) (PreH4 : (1 <= smaller_length)) (PreH5 : (smaller_length <= 500000)) (PreH6 : (1 <= larger_length)) (PreH7 : (larger_length <= 500000)) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH9 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH10 : (0 <= first_row)) (PreH11 : (first_row < smaller_length)) (PreH12 : (0 <= last_row)) (PreH13 : (last_row < smaller_length)) (PreH14 : (0 <= first_column)) (PreH15 : (first_column < larger_length)) (PreH16 : (0 <= last_column)) (PreH17 : (last_column < larger_length)) (PreH18 : ((step * step ) = 1)) (PreH19 : (0 <= (step * (last_row - first_row ) ))) (PreH20 : (0 <= (step * (last_column - first_column ) ))) (PreH21 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH22 : ((-1) <= row)) (PreH23 : (row <= smaller_length)) (PreH24 : ((-1) <= column)) (PreH25 : (column <= larger_length)) (PreH26 : (step = 1)) (PreH27 : (first_row <= row)) (PreH28 : (row <= (last_row + 1 ))) (PreH29 : (first_column <= column)) (PreH30 : (column <= (last_column + 1 ))) (PreH31 : (0 <= row_minimum)) (PreH32 : (row_minimum <= 1000000000)) (PreH33 : ((-1) <= column_maximum)) (PreH34 : (column_maximum < 1000000000)) (PreH35 : (column <> first_column)) (PreH36 : (((@Znth Z) (column) (ys) (0)) <= row_minimum)) (PreH37 : (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum )),
  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
|--
  (“ (1 <= smaller_length) ”
  &&  “ (smaller_length <= 500000) ”
  &&  “ (1 <= larger_length) ”
  &&  “ (larger_length <= 500000) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000))) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000))) ”
  &&  “ (0 <= first_row) ”
  &&  “ (first_row < smaller_length) ”
  &&  “ (0 <= last_row) ”
  &&  “ (last_row < smaller_length) ”
  &&  “ (0 <= first_column) ”
  &&  “ (first_column < larger_length) ”
  &&  “ (0 <= last_column) ”
  &&  “ (last_column < larger_length) ”
  &&  “ ((step * step ) = 1) ”
  &&  “ (0 <= (step * (last_row - first_row ) )) ”
  &&  “ (0 <= (step * (last_column - first_column ) )) ”
  &&  “ (DirectedExtremum xs smaller_length (-1) last_row ) ”
  &&  “ ((-1) <= (row + step )) ”
  &&  “ ((row + step ) <= smaller_length) ”
  &&  “ ((-1) <= column) ”
  &&  “ (column <= larger_length) ”
  &&  “ (step = 1) ”
  &&  “ (first_row <= (row + step )) ”
  &&  “ ((row + step ) <= (last_row + 1 )) ”
  &&  “ (first_column <= column) ”
  &&  “ (column <= (last_column + 1 )) ”
  &&  “ (0 <= row_minimum) ”
  &&  “ (row_minimum <= 1000000000) ”
  &&  “ ((-1) <= column_maximum) ”
  &&  “ (column_maximum < 1000000000) ”
  &&  “ (column <> first_column) ”
  &&  “ (((@Znth Z) (column) (ys) (0)) <= row_minimum) ”
  &&  “ (AlignmentFrontier xs ys first_row first_column (row + step ) column step row_minimum column_maximum ) ”
  &&  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys ))
  ||
  (“ (1 <= smaller_length) ”
  &&  “ (smaller_length <= 500000) ”
  &&  “ (1 <= larger_length) ”
  &&  “ (larger_length <= 500000) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000))) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000))) ”
  &&  “ (0 <= first_row) ”
  &&  “ (first_row < smaller_length) ”
  &&  “ (0 <= last_row) ”
  &&  “ (last_row < smaller_length) ”
  &&  “ (0 <= first_column) ”
  &&  “ (first_column < larger_length) ”
  &&  “ (0 <= last_column) ”
  &&  “ (last_column < larger_length) ”
  &&  “ ((step * step ) = 1) ”
  &&  “ (0 <= (step * (last_row - first_row ) )) ”
  &&  “ (0 <= (step * (last_column - first_column ) )) ”
  &&  “ (DirectedExtremum xs smaller_length (-1) last_row ) ”
  &&  “ ((-1) <= (row + step )) ”
  &&  “ ((row + step ) <= smaller_length) ”
  &&  “ ((-1) <= column) ”
  &&  “ (column <= larger_length) ”
  &&  “ (step = 1) ”
  &&  “ (first_row <= (row + step )) ”
  &&  “ ((row + step ) <= (last_row + 1 )) ”
  &&  “ (first_column <= column) ”
  &&  “ (column <= (last_column + 1 )) ”
  &&  “ (0 <= row_minimum) ”
  &&  “ (row_minimum <= 1000000000) ”
  &&  “ ((-1) <= column_maximum) ”
  &&  “ (column_maximum < 1000000000) ”
  &&  “ (column <> first_column) ”
  &&  “ (column = (last_column + step )) ”
  &&  “ (AlignmentFrontier xs ys first_row first_column (row + step ) column step row_minimum column_maximum ) ”
  &&  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys ))
.

Definition scan_less_path_entail_wit_4_12 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller: Z) (larger: Z) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (column_maximum: Z)  (PreH1 : ((Znth row xs 0) < column_maximum)) (PreH2 : ((Znth row xs 0) >= row_minimum)) (PreH3 : (row <> (last_row + step ))) (PreH4 : (1 <= smaller_length)) (PreH5 : (smaller_length <= 500000)) (PreH6 : (1 <= larger_length)) (PreH7 : (larger_length <= 500000)) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH9 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH10 : (0 <= first_row)) (PreH11 : (first_row < smaller_length)) (PreH12 : (0 <= last_row)) (PreH13 : (last_row < smaller_length)) (PreH14 : (0 <= first_column)) (PreH15 : (first_column < larger_length)) (PreH16 : (0 <= last_column)) (PreH17 : (last_column < larger_length)) (PreH18 : ((step * step ) = 1)) (PreH19 : (0 <= (step * (last_row - first_row ) ))) (PreH20 : (0 <= (step * (last_column - first_column ) ))) (PreH21 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH22 : ((-1) <= row)) (PreH23 : (row <= smaller_length)) (PreH24 : ((-1) <= column)) (PreH25 : (column <= larger_length)) (PreH26 : (step = 1)) (PreH27 : (first_row <= row)) (PreH28 : (row <= (last_row + 1 ))) (PreH29 : (first_column <= column)) (PreH30 : (column <= (last_column + 1 ))) (PreH31 : (0 <= row_minimum)) (PreH32 : (row_minimum <= 1000000000)) (PreH33 : ((-1) <= column_maximum)) (PreH34 : (column_maximum < 1000000000)) (PreH35 : (column <> first_column)) (PreH36 : (column = (last_column + step ))) (PreH37 : (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum )),
  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
|--
  (“ (1 <= smaller_length) ”
  &&  “ (smaller_length <= 500000) ”
  &&  “ (1 <= larger_length) ”
  &&  “ (larger_length <= 500000) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000))) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000))) ”
  &&  “ (0 <= first_row) ”
  &&  “ (first_row < smaller_length) ”
  &&  “ (0 <= last_row) ”
  &&  “ (last_row < smaller_length) ”
  &&  “ (0 <= first_column) ”
  &&  “ (first_column < larger_length) ”
  &&  “ (0 <= last_column) ”
  &&  “ (last_column < larger_length) ”
  &&  “ ((step * step ) = 1) ”
  &&  “ (0 <= (step * (last_row - first_row ) )) ”
  &&  “ (0 <= (step * (last_column - first_column ) )) ”
  &&  “ (DirectedExtremum xs smaller_length (-1) last_row ) ”
  &&  “ ((-1) <= (row + step )) ”
  &&  “ ((row + step ) <= smaller_length) ”
  &&  “ ((-1) <= column) ”
  &&  “ (column <= larger_length) ”
  &&  “ (step = 1) ”
  &&  “ (first_row <= (row + step )) ”
  &&  “ ((row + step ) <= (last_row + 1 )) ”
  &&  “ (first_column <= column) ”
  &&  “ (column <= (last_column + 1 )) ”
  &&  “ (0 <= row_minimum) ”
  &&  “ (row_minimum <= 1000000000) ”
  &&  “ ((-1) <= column_maximum) ”
  &&  “ (column_maximum < 1000000000) ”
  &&  “ (column <> first_column) ”
  &&  “ (((@Znth Z) (column) (ys) (0)) <= row_minimum) ”
  &&  “ (AlignmentFrontier xs ys first_row first_column (row + step ) column step row_minimum column_maximum ) ”
  &&  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys ))
  ||
  (“ (1 <= smaller_length) ”
  &&  “ (smaller_length <= 500000) ”
  &&  “ (1 <= larger_length) ”
  &&  “ (larger_length <= 500000) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000))) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000))) ”
  &&  “ (0 <= first_row) ”
  &&  “ (first_row < smaller_length) ”
  &&  “ (0 <= last_row) ”
  &&  “ (last_row < smaller_length) ”
  &&  “ (0 <= first_column) ”
  &&  “ (first_column < larger_length) ”
  &&  “ (0 <= last_column) ”
  &&  “ (last_column < larger_length) ”
  &&  “ ((step * step ) = 1) ”
  &&  “ (0 <= (step * (last_row - first_row ) )) ”
  &&  “ (0 <= (step * (last_column - first_column ) )) ”
  &&  “ (DirectedExtremum xs smaller_length (-1) last_row ) ”
  &&  “ ((-1) <= (row + step )) ”
  &&  “ ((row + step ) <= smaller_length) ”
  &&  “ ((-1) <= column) ”
  &&  “ (column <= larger_length) ”
  &&  “ (step = 1) ”
  &&  “ (first_row <= (row + step )) ”
  &&  “ ((row + step ) <= (last_row + 1 )) ”
  &&  “ (first_column <= column) ”
  &&  “ (column <= (last_column + 1 )) ”
  &&  “ (0 <= row_minimum) ”
  &&  “ (row_minimum <= 1000000000) ”
  &&  “ ((-1) <= column_maximum) ”
  &&  “ (column_maximum < 1000000000) ”
  &&  “ (column <> first_column) ”
  &&  “ (column = (last_column + step )) ”
  &&  “ (AlignmentFrontier xs ys first_row first_column (row + step ) column step row_minimum column_maximum ) ”
  &&  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys ))
.

Definition scan_less_path_return_wit_1 :=
(
forall (xs: (@list Z)) (ys: (@list Z)) (smaller: Z) (larger: Z) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (column_maximum: Z)  (PreH1 : (column <> (last_column + step ))) (PreH2 : (row = (last_row + step ))) (PreH3 : (1 <= smaller_length)) (PreH4 : (smaller_length <= 500000)) (PreH5 : (1 <= larger_length)) (PreH6 : (larger_length <= 500000)) (PreH7 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH9 : (0 <= first_row)) (PreH10 : (first_row < smaller_length)) (PreH11 : (0 <= last_row)) (PreH12 : (last_row < smaller_length)) (PreH13 : (0 <= first_column)) (PreH14 : (first_column < larger_length)) (PreH15 : (0 <= last_column)) (PreH16 : (last_column < larger_length)) (PreH17 : ((step * step ) = 1)) (PreH18 : (0 <= (step * (last_row - first_row ) ))) (PreH19 : (0 <= (step * (last_column - first_column ) ))) (PreH20 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH21 : ((-1) <= row)) (PreH22 : (row <= smaller_length)) (PreH23 : ((-1) <= column)) (PreH24 : (column <= larger_length)) (PreH25 : (step = (-1))) (PreH26 : (first_row >= row)) (PreH27 : (row >= (last_row - 1 ))) (PreH28 : (first_column >= column)) (PreH29 : (column >= (last_column - 1 ))) (PreH30 : (0 <= row_minimum)) (PreH31 : (row_minimum <= 1000000000)) (PreH32 : ((-1) <= column_maximum)) (PreH33 : (column_maximum < 1000000000)) (PreH34 : (row = first_row)) (PreH35 : (((@Znth Z) (column) (ys) (0)) <= row_minimum)) (PreH36 : (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum )),
  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
|--
  “ (0 = 0) ”
  &&  “ ~((LessPath xs ys first_row first_column step last_row last_column )) ”
  &&  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
) \/
(
forall (xs: (@list Z)) (ys: (@list Z)) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (column_maximum: Z)  (PreH1 : (column <> (last_column + step ))) (PreH2 : (row = (last_row + step ))) (PreH3 : (1 <= smaller_length)) (PreH4 : (smaller_length <= 500000)) (PreH5 : (1 <= larger_length)) (PreH6 : (larger_length <= 500000)) (PreH7 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH9 : (0 <= first_row)) (PreH10 : (first_row < smaller_length)) (PreH11 : (0 <= last_row)) (PreH12 : (last_row < smaller_length)) (PreH13 : (0 <= first_column)) (PreH14 : (first_column < larger_length)) (PreH15 : (0 <= last_column)) (PreH16 : (last_column < larger_length)) (PreH17 : ((step * step ) = 1)) (PreH18 : (0 <= (step * (last_row - first_row ) ))) (PreH19 : (0 <= (step * (last_column - first_column ) ))) (PreH20 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH21 : ((-1) <= row)) (PreH22 : (row <= smaller_length)) (PreH23 : ((-1) <= column)) (PreH24 : (column <= larger_length)) (PreH25 : (step = (-1))) (PreH26 : (first_row >= row)) (PreH27 : (row >= (last_row - 1 ))) (PreH28 : (first_column >= column)) (PreH29 : (column >= (last_column - 1 ))) (PreH30 : (0 <= row_minimum)) (PreH31 : (row_minimum <= 1000000000)) (PreH32 : ((-1) <= column_maximum)) (PreH33 : (column_maximum < 1000000000)) (PreH34 : (row = first_row)) (PreH35 : (((@Znth Z) (column) (ys) (0)) <= row_minimum)) (PreH36 : (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum )),
  TT && emp 
|--
  “ ~((LessPath xs ys first_row first_column (-1) last_row last_column )) ”
  &&  emp
).

Definition scan_less_path_return_wit_1_split_goal_1 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (column_maximum: Z)  (PreH1 : (column <> (last_column + step ))) (PreH2 : (row = (last_row + step ))) (PreH3 : (1 <= smaller_length)) (PreH4 : (smaller_length <= 500000)) (PreH5 : (1 <= larger_length)) (PreH6 : (larger_length <= 500000)) (PreH7 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH9 : (0 <= first_row)) (PreH10 : (first_row < smaller_length)) (PreH11 : (0 <= last_row)) (PreH12 : (last_row < smaller_length)) (PreH13 : (0 <= first_column)) (PreH14 : (first_column < larger_length)) (PreH15 : (0 <= last_column)) (PreH16 : (last_column < larger_length)) (PreH17 : ((step * step ) = 1)) (PreH18 : (0 <= (step * (last_row - first_row ) ))) (PreH19 : (0 <= (step * (last_column - first_column ) ))) (PreH20 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH21 : ((-1) <= row)) (PreH22 : (row <= smaller_length)) (PreH23 : ((-1) <= column)) (PreH24 : (column <= larger_length)) (PreH25 : (step = (-1))) (PreH26 : (first_row >= row)) (PreH27 : (row >= (last_row - 1 ))) (PreH28 : (first_column >= column)) (PreH29 : (column >= (last_column - 1 ))) (PreH30 : (0 <= row_minimum)) (PreH31 : (row_minimum <= 1000000000)) (PreH32 : ((-1) <= column_maximum)) (PreH33 : (column_maximum < 1000000000)) (PreH34 : (row = first_row)) (PreH35 : (((@Znth Z) (column) (ys) (0)) <= row_minimum)) (PreH36 : (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum )),
  ~((LessPath xs ys first_row first_column (-1) last_row last_column ))
.

Definition scan_less_path_return_wit_2 :=
(
forall (xs: (@list Z)) (ys: (@list Z)) (smaller: Z) (larger: Z) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (column_maximum: Z)  (PreH1 : (column = (last_column + step ))) (PreH2 : (row = (last_row + step ))) (PreH3 : (1 <= smaller_length)) (PreH4 : (smaller_length <= 500000)) (PreH5 : (1 <= larger_length)) (PreH6 : (larger_length <= 500000)) (PreH7 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH9 : (0 <= first_row)) (PreH10 : (first_row < smaller_length)) (PreH11 : (0 <= last_row)) (PreH12 : (last_row < smaller_length)) (PreH13 : (0 <= first_column)) (PreH14 : (first_column < larger_length)) (PreH15 : (0 <= last_column)) (PreH16 : (last_column < larger_length)) (PreH17 : ((step * step ) = 1)) (PreH18 : (0 <= (step * (last_row - first_row ) ))) (PreH19 : (0 <= (step * (last_column - first_column ) ))) (PreH20 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH21 : ((-1) <= row)) (PreH22 : (row <= smaller_length)) (PreH23 : ((-1) <= column)) (PreH24 : (column <= larger_length)) (PreH25 : (step = (-1))) (PreH26 : (first_row >= row)) (PreH27 : (row >= (last_row - 1 ))) (PreH28 : (first_column >= column)) (PreH29 : (column >= (last_column - 1 ))) (PreH30 : (0 <= row_minimum)) (PreH31 : (row_minimum <= 1000000000)) (PreH32 : ((-1) <= column_maximum)) (PreH33 : (column_maximum < 1000000000)) (PreH34 : (row = first_row)) (PreH35 : (((@Znth Z) (column) (ys) (0)) <= row_minimum)) (PreH36 : (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum )),
  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
|--
  “ (1 = 1) ”
  &&  “ (LessPath xs ys first_row first_column step last_row last_column ) ”
  &&  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
) \/
(
forall (xs: (@list Z)) (ys: (@list Z)) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (column_maximum: Z)  (PreH1 : (column = (last_column + step ))) (PreH2 : (row = (last_row + step ))) (PreH3 : (1 <= smaller_length)) (PreH4 : (smaller_length <= 500000)) (PreH5 : (1 <= larger_length)) (PreH6 : (larger_length <= 500000)) (PreH7 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH9 : (0 <= first_row)) (PreH10 : (first_row < smaller_length)) (PreH11 : (0 <= last_row)) (PreH12 : (last_row < smaller_length)) (PreH13 : (0 <= first_column)) (PreH14 : (first_column < larger_length)) (PreH15 : (0 <= last_column)) (PreH16 : (last_column < larger_length)) (PreH17 : ((step * step ) = 1)) (PreH18 : (0 <= (step * (last_row - first_row ) ))) (PreH19 : (0 <= (step * (last_column - first_column ) ))) (PreH20 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH21 : ((-1) <= row)) (PreH22 : (row <= smaller_length)) (PreH23 : ((-1) <= column)) (PreH24 : (column <= larger_length)) (PreH25 : (step = (-1))) (PreH26 : (first_row >= row)) (PreH27 : (row >= (last_row - 1 ))) (PreH28 : (first_column >= column)) (PreH29 : (column >= (last_column - 1 ))) (PreH30 : (0 <= row_minimum)) (PreH31 : (row_minimum <= 1000000000)) (PreH32 : ((-1) <= column_maximum)) (PreH33 : (column_maximum < 1000000000)) (PreH34 : (row = first_row)) (PreH35 : (((@Znth Z) (column) (ys) (0)) <= row_minimum)) (PreH36 : (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum )),
  TT && emp 
|--
  “ (LessPath xs ys first_row first_column (-1) last_row last_column ) ”
  &&  emp
).

Definition scan_less_path_return_wit_2_split_goal_1 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (column_maximum: Z)  (PreH1 : (column = (last_column + step ))) (PreH2 : (row = (last_row + step ))) (PreH3 : (1 <= smaller_length)) (PreH4 : (smaller_length <= 500000)) (PreH5 : (1 <= larger_length)) (PreH6 : (larger_length <= 500000)) (PreH7 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH9 : (0 <= first_row)) (PreH10 : (first_row < smaller_length)) (PreH11 : (0 <= last_row)) (PreH12 : (last_row < smaller_length)) (PreH13 : (0 <= first_column)) (PreH14 : (first_column < larger_length)) (PreH15 : (0 <= last_column)) (PreH16 : (last_column < larger_length)) (PreH17 : ((step * step ) = 1)) (PreH18 : (0 <= (step * (last_row - first_row ) ))) (PreH19 : (0 <= (step * (last_column - first_column ) ))) (PreH20 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH21 : ((-1) <= row)) (PreH22 : (row <= smaller_length)) (PreH23 : ((-1) <= column)) (PreH24 : (column <= larger_length)) (PreH25 : (step = (-1))) (PreH26 : (first_row >= row)) (PreH27 : (row >= (last_row - 1 ))) (PreH28 : (first_column >= column)) (PreH29 : (column >= (last_column - 1 ))) (PreH30 : (0 <= row_minimum)) (PreH31 : (row_minimum <= 1000000000)) (PreH32 : ((-1) <= column_maximum)) (PreH33 : (column_maximum < 1000000000)) (PreH34 : (row = first_row)) (PreH35 : (((@Znth Z) (column) (ys) (0)) <= row_minimum)) (PreH36 : (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum )),
  (LessPath xs ys first_row first_column (-1) last_row last_column )
.

Definition scan_less_path_return_wit_3 :=
(
forall (xs: (@list Z)) (ys: (@list Z)) (smaller: Z) (larger: Z) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (column_maximum: Z)  (PreH1 : (column = (last_column + step ))) (PreH2 : (row = (last_row + step ))) (PreH3 : (1 <= smaller_length)) (PreH4 : (smaller_length <= 500000)) (PreH5 : (1 <= larger_length)) (PreH6 : (larger_length <= 500000)) (PreH7 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH9 : (0 <= first_row)) (PreH10 : (first_row < smaller_length)) (PreH11 : (0 <= last_row)) (PreH12 : (last_row < smaller_length)) (PreH13 : (0 <= first_column)) (PreH14 : (first_column < larger_length)) (PreH15 : (0 <= last_column)) (PreH16 : (last_column < larger_length)) (PreH17 : ((step * step ) = 1)) (PreH18 : (0 <= (step * (last_row - first_row ) ))) (PreH19 : (0 <= (step * (last_column - first_column ) ))) (PreH20 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH21 : ((-1) <= row)) (PreH22 : (row <= smaller_length)) (PreH23 : ((-1) <= column)) (PreH24 : (column <= larger_length)) (PreH25 : (step = (-1))) (PreH26 : (first_row >= row)) (PreH27 : (row >= (last_row - 1 ))) (PreH28 : (first_column >= column)) (PreH29 : (column >= (last_column - 1 ))) (PreH30 : (0 <= row_minimum)) (PreH31 : (row_minimum <= 1000000000)) (PreH32 : ((-1) <= column_maximum)) (PreH33 : (column_maximum < 1000000000)) (PreH34 : (row = first_row)) (PreH35 : (column = (last_column + step ))) (PreH36 : (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum )),
  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
|--
  “ (1 = 1) ”
  &&  “ (LessPath xs ys first_row first_column step last_row last_column ) ”
  &&  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
) \/
(
forall (xs: (@list Z)) (ys: (@list Z)) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (column_maximum: Z)  (PreH1 : (column = (last_column + step ))) (PreH2 : (row = (last_row + step ))) (PreH3 : (1 <= smaller_length)) (PreH4 : (smaller_length <= 500000)) (PreH5 : (1 <= larger_length)) (PreH6 : (larger_length <= 500000)) (PreH7 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH9 : (0 <= first_row)) (PreH10 : (first_row < smaller_length)) (PreH11 : (0 <= last_row)) (PreH12 : (last_row < smaller_length)) (PreH13 : (0 <= first_column)) (PreH14 : (first_column < larger_length)) (PreH15 : (0 <= last_column)) (PreH16 : (last_column < larger_length)) (PreH17 : ((step * step ) = 1)) (PreH18 : (0 <= (step * (last_row - first_row ) ))) (PreH19 : (0 <= (step * (last_column - first_column ) ))) (PreH20 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH21 : ((-1) <= row)) (PreH22 : (row <= smaller_length)) (PreH23 : ((-1) <= column)) (PreH24 : (column <= larger_length)) (PreH25 : (step = (-1))) (PreH26 : (first_row >= row)) (PreH27 : (row >= (last_row - 1 ))) (PreH28 : (first_column >= column)) (PreH29 : (column >= (last_column - 1 ))) (PreH30 : (0 <= row_minimum)) (PreH31 : (row_minimum <= 1000000000)) (PreH32 : ((-1) <= column_maximum)) (PreH33 : (column_maximum < 1000000000)) (PreH34 : (row = first_row)) (PreH35 : (column = (last_column + step ))) (PreH36 : (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum )),
  TT && emp 
|--
  “ (LessPath xs ys first_row first_column (-1) last_row last_column ) ”
  &&  emp
).

Definition scan_less_path_return_wit_3_split_goal_1 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (column_maximum: Z)  (PreH1 : (column = (last_column + step ))) (PreH2 : (row = (last_row + step ))) (PreH3 : (1 <= smaller_length)) (PreH4 : (smaller_length <= 500000)) (PreH5 : (1 <= larger_length)) (PreH6 : (larger_length <= 500000)) (PreH7 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH9 : (0 <= first_row)) (PreH10 : (first_row < smaller_length)) (PreH11 : (0 <= last_row)) (PreH12 : (last_row < smaller_length)) (PreH13 : (0 <= first_column)) (PreH14 : (first_column < larger_length)) (PreH15 : (0 <= last_column)) (PreH16 : (last_column < larger_length)) (PreH17 : ((step * step ) = 1)) (PreH18 : (0 <= (step * (last_row - first_row ) ))) (PreH19 : (0 <= (step * (last_column - first_column ) ))) (PreH20 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH21 : ((-1) <= row)) (PreH22 : (row <= smaller_length)) (PreH23 : ((-1) <= column)) (PreH24 : (column <= larger_length)) (PreH25 : (step = (-1))) (PreH26 : (first_row >= row)) (PreH27 : (row >= (last_row - 1 ))) (PreH28 : (first_column >= column)) (PreH29 : (column >= (last_column - 1 ))) (PreH30 : (0 <= row_minimum)) (PreH31 : (row_minimum <= 1000000000)) (PreH32 : ((-1) <= column_maximum)) (PreH33 : (column_maximum < 1000000000)) (PreH34 : (row = first_row)) (PreH35 : (column = (last_column + step ))) (PreH36 : (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum )),
  (LessPath xs ys first_row first_column (-1) last_row last_column )
.

Definition scan_less_path_return_wit_4 :=
(
forall (xs: (@list Z)) (ys: (@list Z)) (smaller: Z) (larger: Z) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (column_maximum: Z)  (PreH1 : (column <> (last_column + step ))) (PreH2 : (row = (last_row + step ))) (PreH3 : (1 <= smaller_length)) (PreH4 : (smaller_length <= 500000)) (PreH5 : (1 <= larger_length)) (PreH6 : (larger_length <= 500000)) (PreH7 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH9 : (0 <= first_row)) (PreH10 : (first_row < smaller_length)) (PreH11 : (0 <= last_row)) (PreH12 : (last_row < smaller_length)) (PreH13 : (0 <= first_column)) (PreH14 : (first_column < larger_length)) (PreH15 : (0 <= last_column)) (PreH16 : (last_column < larger_length)) (PreH17 : ((step * step ) = 1)) (PreH18 : (0 <= (step * (last_row - first_row ) ))) (PreH19 : (0 <= (step * (last_column - first_column ) ))) (PreH20 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH21 : ((-1) <= row)) (PreH22 : (row <= smaller_length)) (PreH23 : ((-1) <= column)) (PreH24 : (column <= larger_length)) (PreH25 : (step = (-1))) (PreH26 : (first_row >= row)) (PreH27 : (row >= (last_row - 1 ))) (PreH28 : (first_column >= column)) (PreH29 : (column >= (last_column - 1 ))) (PreH30 : (0 <= row_minimum)) (PreH31 : (row_minimum <= 1000000000)) (PreH32 : ((-1) <= column_maximum)) (PreH33 : (column_maximum < 1000000000)) (PreH34 : (column <> first_column)) (PreH35 : (((@Znth Z) (column) (ys) (0)) <= row_minimum)) (PreH36 : (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum )),
  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
|--
  “ (0 = 0) ”
  &&  “ ~((LessPath xs ys first_row first_column step last_row last_column )) ”
  &&  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
) \/
(
forall (xs: (@list Z)) (ys: (@list Z)) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (column_maximum: Z)  (PreH1 : (column <> (last_column + step ))) (PreH2 : (row = (last_row + step ))) (PreH3 : (1 <= smaller_length)) (PreH4 : (smaller_length <= 500000)) (PreH5 : (1 <= larger_length)) (PreH6 : (larger_length <= 500000)) (PreH7 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH9 : (0 <= first_row)) (PreH10 : (first_row < smaller_length)) (PreH11 : (0 <= last_row)) (PreH12 : (last_row < smaller_length)) (PreH13 : (0 <= first_column)) (PreH14 : (first_column < larger_length)) (PreH15 : (0 <= last_column)) (PreH16 : (last_column < larger_length)) (PreH17 : ((step * step ) = 1)) (PreH18 : (0 <= (step * (last_row - first_row ) ))) (PreH19 : (0 <= (step * (last_column - first_column ) ))) (PreH20 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH21 : ((-1) <= row)) (PreH22 : (row <= smaller_length)) (PreH23 : ((-1) <= column)) (PreH24 : (column <= larger_length)) (PreH25 : (step = (-1))) (PreH26 : (first_row >= row)) (PreH27 : (row >= (last_row - 1 ))) (PreH28 : (first_column >= column)) (PreH29 : (column >= (last_column - 1 ))) (PreH30 : (0 <= row_minimum)) (PreH31 : (row_minimum <= 1000000000)) (PreH32 : ((-1) <= column_maximum)) (PreH33 : (column_maximum < 1000000000)) (PreH34 : (column <> first_column)) (PreH35 : (((@Znth Z) (column) (ys) (0)) <= row_minimum)) (PreH36 : (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum )),
  TT && emp 
|--
  “ ~((LessPath xs ys first_row first_column (-1) last_row last_column )) ”
  &&  emp
).

Definition scan_less_path_return_wit_4_split_goal_1 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (column_maximum: Z)  (PreH1 : (column <> (last_column + step ))) (PreH2 : (row = (last_row + step ))) (PreH3 : (1 <= smaller_length)) (PreH4 : (smaller_length <= 500000)) (PreH5 : (1 <= larger_length)) (PreH6 : (larger_length <= 500000)) (PreH7 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH9 : (0 <= first_row)) (PreH10 : (first_row < smaller_length)) (PreH11 : (0 <= last_row)) (PreH12 : (last_row < smaller_length)) (PreH13 : (0 <= first_column)) (PreH14 : (first_column < larger_length)) (PreH15 : (0 <= last_column)) (PreH16 : (last_column < larger_length)) (PreH17 : ((step * step ) = 1)) (PreH18 : (0 <= (step * (last_row - first_row ) ))) (PreH19 : (0 <= (step * (last_column - first_column ) ))) (PreH20 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH21 : ((-1) <= row)) (PreH22 : (row <= smaller_length)) (PreH23 : ((-1) <= column)) (PreH24 : (column <= larger_length)) (PreH25 : (step = (-1))) (PreH26 : (first_row >= row)) (PreH27 : (row >= (last_row - 1 ))) (PreH28 : (first_column >= column)) (PreH29 : (column >= (last_column - 1 ))) (PreH30 : (0 <= row_minimum)) (PreH31 : (row_minimum <= 1000000000)) (PreH32 : ((-1) <= column_maximum)) (PreH33 : (column_maximum < 1000000000)) (PreH34 : (column <> first_column)) (PreH35 : (((@Znth Z) (column) (ys) (0)) <= row_minimum)) (PreH36 : (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum )),
  ~((LessPath xs ys first_row first_column (-1) last_row last_column ))
.

Definition scan_less_path_return_wit_5 :=
(
forall (xs: (@list Z)) (ys: (@list Z)) (smaller: Z) (larger: Z) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (column_maximum: Z)  (PreH1 : (column = (last_column + step ))) (PreH2 : (row = (last_row + step ))) (PreH3 : (1 <= smaller_length)) (PreH4 : (smaller_length <= 500000)) (PreH5 : (1 <= larger_length)) (PreH6 : (larger_length <= 500000)) (PreH7 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH9 : (0 <= first_row)) (PreH10 : (first_row < smaller_length)) (PreH11 : (0 <= last_row)) (PreH12 : (last_row < smaller_length)) (PreH13 : (0 <= first_column)) (PreH14 : (first_column < larger_length)) (PreH15 : (0 <= last_column)) (PreH16 : (last_column < larger_length)) (PreH17 : ((step * step ) = 1)) (PreH18 : (0 <= (step * (last_row - first_row ) ))) (PreH19 : (0 <= (step * (last_column - first_column ) ))) (PreH20 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH21 : ((-1) <= row)) (PreH22 : (row <= smaller_length)) (PreH23 : ((-1) <= column)) (PreH24 : (column <= larger_length)) (PreH25 : (step = (-1))) (PreH26 : (first_row >= row)) (PreH27 : (row >= (last_row - 1 ))) (PreH28 : (first_column >= column)) (PreH29 : (column >= (last_column - 1 ))) (PreH30 : (0 <= row_minimum)) (PreH31 : (row_minimum <= 1000000000)) (PreH32 : ((-1) <= column_maximum)) (PreH33 : (column_maximum < 1000000000)) (PreH34 : (column <> first_column)) (PreH35 : (((@Znth Z) (column) (ys) (0)) <= row_minimum)) (PreH36 : (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum )),
  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
|--
  “ (1 = 1) ”
  &&  “ (LessPath xs ys first_row first_column step last_row last_column ) ”
  &&  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
) \/
(
forall (xs: (@list Z)) (ys: (@list Z)) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (column_maximum: Z)  (PreH1 : (column = (last_column + step ))) (PreH2 : (row = (last_row + step ))) (PreH3 : (1 <= smaller_length)) (PreH4 : (smaller_length <= 500000)) (PreH5 : (1 <= larger_length)) (PreH6 : (larger_length <= 500000)) (PreH7 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH9 : (0 <= first_row)) (PreH10 : (first_row < smaller_length)) (PreH11 : (0 <= last_row)) (PreH12 : (last_row < smaller_length)) (PreH13 : (0 <= first_column)) (PreH14 : (first_column < larger_length)) (PreH15 : (0 <= last_column)) (PreH16 : (last_column < larger_length)) (PreH17 : ((step * step ) = 1)) (PreH18 : (0 <= (step * (last_row - first_row ) ))) (PreH19 : (0 <= (step * (last_column - first_column ) ))) (PreH20 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH21 : ((-1) <= row)) (PreH22 : (row <= smaller_length)) (PreH23 : ((-1) <= column)) (PreH24 : (column <= larger_length)) (PreH25 : (step = (-1))) (PreH26 : (first_row >= row)) (PreH27 : (row >= (last_row - 1 ))) (PreH28 : (first_column >= column)) (PreH29 : (column >= (last_column - 1 ))) (PreH30 : (0 <= row_minimum)) (PreH31 : (row_minimum <= 1000000000)) (PreH32 : ((-1) <= column_maximum)) (PreH33 : (column_maximum < 1000000000)) (PreH34 : (column <> first_column)) (PreH35 : (((@Znth Z) (column) (ys) (0)) <= row_minimum)) (PreH36 : (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum )),
  TT && emp 
|--
  “ (LessPath xs ys first_row first_column (-1) last_row last_column ) ”
  &&  emp
).

Definition scan_less_path_return_wit_5_split_goal_1 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (column_maximum: Z)  (PreH1 : (column = (last_column + step ))) (PreH2 : (row = (last_row + step ))) (PreH3 : (1 <= smaller_length)) (PreH4 : (smaller_length <= 500000)) (PreH5 : (1 <= larger_length)) (PreH6 : (larger_length <= 500000)) (PreH7 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH9 : (0 <= first_row)) (PreH10 : (first_row < smaller_length)) (PreH11 : (0 <= last_row)) (PreH12 : (last_row < smaller_length)) (PreH13 : (0 <= first_column)) (PreH14 : (first_column < larger_length)) (PreH15 : (0 <= last_column)) (PreH16 : (last_column < larger_length)) (PreH17 : ((step * step ) = 1)) (PreH18 : (0 <= (step * (last_row - first_row ) ))) (PreH19 : (0 <= (step * (last_column - first_column ) ))) (PreH20 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH21 : ((-1) <= row)) (PreH22 : (row <= smaller_length)) (PreH23 : ((-1) <= column)) (PreH24 : (column <= larger_length)) (PreH25 : (step = (-1))) (PreH26 : (first_row >= row)) (PreH27 : (row >= (last_row - 1 ))) (PreH28 : (first_column >= column)) (PreH29 : (column >= (last_column - 1 ))) (PreH30 : (0 <= row_minimum)) (PreH31 : (row_minimum <= 1000000000)) (PreH32 : ((-1) <= column_maximum)) (PreH33 : (column_maximum < 1000000000)) (PreH34 : (column <> first_column)) (PreH35 : (((@Znth Z) (column) (ys) (0)) <= row_minimum)) (PreH36 : (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum )),
  (LessPath xs ys first_row first_column (-1) last_row last_column )
.

Definition scan_less_path_return_wit_6 :=
(
forall (xs: (@list Z)) (ys: (@list Z)) (smaller: Z) (larger: Z) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (column_maximum: Z)  (PreH1 : (column = (last_column + step ))) (PreH2 : (row = (last_row + step ))) (PreH3 : (1 <= smaller_length)) (PreH4 : (smaller_length <= 500000)) (PreH5 : (1 <= larger_length)) (PreH6 : (larger_length <= 500000)) (PreH7 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH9 : (0 <= first_row)) (PreH10 : (first_row < smaller_length)) (PreH11 : (0 <= last_row)) (PreH12 : (last_row < smaller_length)) (PreH13 : (0 <= first_column)) (PreH14 : (first_column < larger_length)) (PreH15 : (0 <= last_column)) (PreH16 : (last_column < larger_length)) (PreH17 : ((step * step ) = 1)) (PreH18 : (0 <= (step * (last_row - first_row ) ))) (PreH19 : (0 <= (step * (last_column - first_column ) ))) (PreH20 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH21 : ((-1) <= row)) (PreH22 : (row <= smaller_length)) (PreH23 : ((-1) <= column)) (PreH24 : (column <= larger_length)) (PreH25 : (step = (-1))) (PreH26 : (first_row >= row)) (PreH27 : (row >= (last_row - 1 ))) (PreH28 : (first_column >= column)) (PreH29 : (column >= (last_column - 1 ))) (PreH30 : (0 <= row_minimum)) (PreH31 : (row_minimum <= 1000000000)) (PreH32 : ((-1) <= column_maximum)) (PreH33 : (column_maximum < 1000000000)) (PreH34 : (column <> first_column)) (PreH35 : (column = (last_column + step ))) (PreH36 : (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum )),
  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
|--
  “ (1 = 1) ”
  &&  “ (LessPath xs ys first_row first_column step last_row last_column ) ”
  &&  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
) \/
(
forall (xs: (@list Z)) (ys: (@list Z)) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (column_maximum: Z)  (PreH1 : (column = (last_column + step ))) (PreH2 : (row = (last_row + step ))) (PreH3 : (1 <= smaller_length)) (PreH4 : (smaller_length <= 500000)) (PreH5 : (1 <= larger_length)) (PreH6 : (larger_length <= 500000)) (PreH7 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH9 : (0 <= first_row)) (PreH10 : (first_row < smaller_length)) (PreH11 : (0 <= last_row)) (PreH12 : (last_row < smaller_length)) (PreH13 : (0 <= first_column)) (PreH14 : (first_column < larger_length)) (PreH15 : (0 <= last_column)) (PreH16 : (last_column < larger_length)) (PreH17 : ((step * step ) = 1)) (PreH18 : (0 <= (step * (last_row - first_row ) ))) (PreH19 : (0 <= (step * (last_column - first_column ) ))) (PreH20 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH21 : ((-1) <= row)) (PreH22 : (row <= smaller_length)) (PreH23 : ((-1) <= column)) (PreH24 : (column <= larger_length)) (PreH25 : (step = (-1))) (PreH26 : (first_row >= row)) (PreH27 : (row >= (last_row - 1 ))) (PreH28 : (first_column >= column)) (PreH29 : (column >= (last_column - 1 ))) (PreH30 : (0 <= row_minimum)) (PreH31 : (row_minimum <= 1000000000)) (PreH32 : ((-1) <= column_maximum)) (PreH33 : (column_maximum < 1000000000)) (PreH34 : (column <> first_column)) (PreH35 : (column = (last_column + step ))) (PreH36 : (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum )),
  TT && emp 
|--
  “ (LessPath xs ys first_row first_column (-1) last_row last_column ) ”
  &&  emp
).

Definition scan_less_path_return_wit_6_split_goal_1 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (column_maximum: Z)  (PreH1 : (column = (last_column + step ))) (PreH2 : (row = (last_row + step ))) (PreH3 : (1 <= smaller_length)) (PreH4 : (smaller_length <= 500000)) (PreH5 : (1 <= larger_length)) (PreH6 : (larger_length <= 500000)) (PreH7 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH9 : (0 <= first_row)) (PreH10 : (first_row < smaller_length)) (PreH11 : (0 <= last_row)) (PreH12 : (last_row < smaller_length)) (PreH13 : (0 <= first_column)) (PreH14 : (first_column < larger_length)) (PreH15 : (0 <= last_column)) (PreH16 : (last_column < larger_length)) (PreH17 : ((step * step ) = 1)) (PreH18 : (0 <= (step * (last_row - first_row ) ))) (PreH19 : (0 <= (step * (last_column - first_column ) ))) (PreH20 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH21 : ((-1) <= row)) (PreH22 : (row <= smaller_length)) (PreH23 : ((-1) <= column)) (PreH24 : (column <= larger_length)) (PreH25 : (step = (-1))) (PreH26 : (first_row >= row)) (PreH27 : (row >= (last_row - 1 ))) (PreH28 : (first_column >= column)) (PreH29 : (column >= (last_column - 1 ))) (PreH30 : (0 <= row_minimum)) (PreH31 : (row_minimum <= 1000000000)) (PreH32 : ((-1) <= column_maximum)) (PreH33 : (column_maximum < 1000000000)) (PreH34 : (column <> first_column)) (PreH35 : (column = (last_column + step ))) (PreH36 : (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum )),
  (LessPath xs ys first_row first_column (-1) last_row last_column )
.

Definition scan_less_path_return_wit_7 :=
(
forall (xs: (@list Z)) (ys: (@list Z)) (smaller: Z) (larger: Z) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (column_maximum: Z)  (PreH1 : (column <> (last_column + step ))) (PreH2 : (row = (last_row + step ))) (PreH3 : (1 <= smaller_length)) (PreH4 : (smaller_length <= 500000)) (PreH5 : (1 <= larger_length)) (PreH6 : (larger_length <= 500000)) (PreH7 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH9 : (0 <= first_row)) (PreH10 : (first_row < smaller_length)) (PreH11 : (0 <= last_row)) (PreH12 : (last_row < smaller_length)) (PreH13 : (0 <= first_column)) (PreH14 : (first_column < larger_length)) (PreH15 : (0 <= last_column)) (PreH16 : (last_column < larger_length)) (PreH17 : ((step * step ) = 1)) (PreH18 : (0 <= (step * (last_row - first_row ) ))) (PreH19 : (0 <= (step * (last_column - first_column ) ))) (PreH20 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH21 : ((-1) <= row)) (PreH22 : (row <= smaller_length)) (PreH23 : ((-1) <= column)) (PreH24 : (column <= larger_length)) (PreH25 : (step = 1)) (PreH26 : (first_row <= row)) (PreH27 : (row <= (last_row + 1 ))) (PreH28 : (first_column <= column)) (PreH29 : (column <= (last_column + 1 ))) (PreH30 : (0 <= row_minimum)) (PreH31 : (row_minimum <= 1000000000)) (PreH32 : ((-1) <= column_maximum)) (PreH33 : (column_maximum < 1000000000)) (PreH34 : (column <> first_column)) (PreH35 : (((@Znth Z) (column) (ys) (0)) <= row_minimum)) (PreH36 : (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum )),
  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
|--
  “ (0 = 0) ”
  &&  “ ~((LessPath xs ys first_row first_column step last_row last_column )) ”
  &&  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
) \/
(
forall (xs: (@list Z)) (ys: (@list Z)) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (column_maximum: Z)  (PreH1 : (column <> (last_column + step ))) (PreH2 : (row = (last_row + step ))) (PreH3 : (1 <= smaller_length)) (PreH4 : (smaller_length <= 500000)) (PreH5 : (1 <= larger_length)) (PreH6 : (larger_length <= 500000)) (PreH7 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH9 : (0 <= first_row)) (PreH10 : (first_row < smaller_length)) (PreH11 : (0 <= last_row)) (PreH12 : (last_row < smaller_length)) (PreH13 : (0 <= first_column)) (PreH14 : (first_column < larger_length)) (PreH15 : (0 <= last_column)) (PreH16 : (last_column < larger_length)) (PreH17 : ((step * step ) = 1)) (PreH18 : (0 <= (step * (last_row - first_row ) ))) (PreH19 : (0 <= (step * (last_column - first_column ) ))) (PreH20 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH21 : ((-1) <= row)) (PreH22 : (row <= smaller_length)) (PreH23 : ((-1) <= column)) (PreH24 : (column <= larger_length)) (PreH25 : (step = 1)) (PreH26 : (first_row <= row)) (PreH27 : (row <= (last_row + 1 ))) (PreH28 : (first_column <= column)) (PreH29 : (column <= (last_column + 1 ))) (PreH30 : (0 <= row_minimum)) (PreH31 : (row_minimum <= 1000000000)) (PreH32 : ((-1) <= column_maximum)) (PreH33 : (column_maximum < 1000000000)) (PreH34 : (column <> first_column)) (PreH35 : (((@Znth Z) (column) (ys) (0)) <= row_minimum)) (PreH36 : (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum )),
  TT && emp 
|--
  “ ~((LessPath xs ys first_row first_column 1 last_row last_column )) ”
  &&  emp
).

Definition scan_less_path_return_wit_7_split_goal_1 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (column_maximum: Z)  (PreH1 : (column <> (last_column + step ))) (PreH2 : (row = (last_row + step ))) (PreH3 : (1 <= smaller_length)) (PreH4 : (smaller_length <= 500000)) (PreH5 : (1 <= larger_length)) (PreH6 : (larger_length <= 500000)) (PreH7 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH9 : (0 <= first_row)) (PreH10 : (first_row < smaller_length)) (PreH11 : (0 <= last_row)) (PreH12 : (last_row < smaller_length)) (PreH13 : (0 <= first_column)) (PreH14 : (first_column < larger_length)) (PreH15 : (0 <= last_column)) (PreH16 : (last_column < larger_length)) (PreH17 : ((step * step ) = 1)) (PreH18 : (0 <= (step * (last_row - first_row ) ))) (PreH19 : (0 <= (step * (last_column - first_column ) ))) (PreH20 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH21 : ((-1) <= row)) (PreH22 : (row <= smaller_length)) (PreH23 : ((-1) <= column)) (PreH24 : (column <= larger_length)) (PreH25 : (step = 1)) (PreH26 : (first_row <= row)) (PreH27 : (row <= (last_row + 1 ))) (PreH28 : (first_column <= column)) (PreH29 : (column <= (last_column + 1 ))) (PreH30 : (0 <= row_minimum)) (PreH31 : (row_minimum <= 1000000000)) (PreH32 : ((-1) <= column_maximum)) (PreH33 : (column_maximum < 1000000000)) (PreH34 : (column <> first_column)) (PreH35 : (((@Znth Z) (column) (ys) (0)) <= row_minimum)) (PreH36 : (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum )),
  ~((LessPath xs ys first_row first_column 1 last_row last_column ))
.

Definition scan_less_path_return_wit_8 :=
(
forall (xs: (@list Z)) (ys: (@list Z)) (smaller: Z) (larger: Z) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (column_maximum: Z)  (PreH1 : (column = (last_column + step ))) (PreH2 : (row = (last_row + step ))) (PreH3 : (1 <= smaller_length)) (PreH4 : (smaller_length <= 500000)) (PreH5 : (1 <= larger_length)) (PreH6 : (larger_length <= 500000)) (PreH7 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH9 : (0 <= first_row)) (PreH10 : (first_row < smaller_length)) (PreH11 : (0 <= last_row)) (PreH12 : (last_row < smaller_length)) (PreH13 : (0 <= first_column)) (PreH14 : (first_column < larger_length)) (PreH15 : (0 <= last_column)) (PreH16 : (last_column < larger_length)) (PreH17 : ((step * step ) = 1)) (PreH18 : (0 <= (step * (last_row - first_row ) ))) (PreH19 : (0 <= (step * (last_column - first_column ) ))) (PreH20 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH21 : ((-1) <= row)) (PreH22 : (row <= smaller_length)) (PreH23 : ((-1) <= column)) (PreH24 : (column <= larger_length)) (PreH25 : (step = 1)) (PreH26 : (first_row <= row)) (PreH27 : (row <= (last_row + 1 ))) (PreH28 : (first_column <= column)) (PreH29 : (column <= (last_column + 1 ))) (PreH30 : (0 <= row_minimum)) (PreH31 : (row_minimum <= 1000000000)) (PreH32 : ((-1) <= column_maximum)) (PreH33 : (column_maximum < 1000000000)) (PreH34 : (column <> first_column)) (PreH35 : (((@Znth Z) (column) (ys) (0)) <= row_minimum)) (PreH36 : (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum )),
  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
|--
  “ (1 = 1) ”
  &&  “ (LessPath xs ys first_row first_column step last_row last_column ) ”
  &&  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
) \/
(
forall (xs: (@list Z)) (ys: (@list Z)) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (column_maximum: Z)  (PreH1 : (column = (last_column + step ))) (PreH2 : (row = (last_row + step ))) (PreH3 : (1 <= smaller_length)) (PreH4 : (smaller_length <= 500000)) (PreH5 : (1 <= larger_length)) (PreH6 : (larger_length <= 500000)) (PreH7 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH9 : (0 <= first_row)) (PreH10 : (first_row < smaller_length)) (PreH11 : (0 <= last_row)) (PreH12 : (last_row < smaller_length)) (PreH13 : (0 <= first_column)) (PreH14 : (first_column < larger_length)) (PreH15 : (0 <= last_column)) (PreH16 : (last_column < larger_length)) (PreH17 : ((step * step ) = 1)) (PreH18 : (0 <= (step * (last_row - first_row ) ))) (PreH19 : (0 <= (step * (last_column - first_column ) ))) (PreH20 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH21 : ((-1) <= row)) (PreH22 : (row <= smaller_length)) (PreH23 : ((-1) <= column)) (PreH24 : (column <= larger_length)) (PreH25 : (step = 1)) (PreH26 : (first_row <= row)) (PreH27 : (row <= (last_row + 1 ))) (PreH28 : (first_column <= column)) (PreH29 : (column <= (last_column + 1 ))) (PreH30 : (0 <= row_minimum)) (PreH31 : (row_minimum <= 1000000000)) (PreH32 : ((-1) <= column_maximum)) (PreH33 : (column_maximum < 1000000000)) (PreH34 : (column <> first_column)) (PreH35 : (((@Znth Z) (column) (ys) (0)) <= row_minimum)) (PreH36 : (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum )),
  TT && emp 
|--
  “ (LessPath xs ys first_row first_column 1 last_row last_column ) ”
  &&  emp
).

Definition scan_less_path_return_wit_8_split_goal_1 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (column_maximum: Z)  (PreH1 : (column = (last_column + step ))) (PreH2 : (row = (last_row + step ))) (PreH3 : (1 <= smaller_length)) (PreH4 : (smaller_length <= 500000)) (PreH5 : (1 <= larger_length)) (PreH6 : (larger_length <= 500000)) (PreH7 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH9 : (0 <= first_row)) (PreH10 : (first_row < smaller_length)) (PreH11 : (0 <= last_row)) (PreH12 : (last_row < smaller_length)) (PreH13 : (0 <= first_column)) (PreH14 : (first_column < larger_length)) (PreH15 : (0 <= last_column)) (PreH16 : (last_column < larger_length)) (PreH17 : ((step * step ) = 1)) (PreH18 : (0 <= (step * (last_row - first_row ) ))) (PreH19 : (0 <= (step * (last_column - first_column ) ))) (PreH20 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH21 : ((-1) <= row)) (PreH22 : (row <= smaller_length)) (PreH23 : ((-1) <= column)) (PreH24 : (column <= larger_length)) (PreH25 : (step = 1)) (PreH26 : (first_row <= row)) (PreH27 : (row <= (last_row + 1 ))) (PreH28 : (first_column <= column)) (PreH29 : (column <= (last_column + 1 ))) (PreH30 : (0 <= row_minimum)) (PreH31 : (row_minimum <= 1000000000)) (PreH32 : ((-1) <= column_maximum)) (PreH33 : (column_maximum < 1000000000)) (PreH34 : (column <> first_column)) (PreH35 : (((@Znth Z) (column) (ys) (0)) <= row_minimum)) (PreH36 : (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum )),
  (LessPath xs ys first_row first_column 1 last_row last_column )
.

Definition scan_less_path_return_wit_9 :=
(
forall (xs: (@list Z)) (ys: (@list Z)) (smaller: Z) (larger: Z) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (column_maximum: Z)  (PreH1 : (column = (last_column + step ))) (PreH2 : (row = (last_row + step ))) (PreH3 : (1 <= smaller_length)) (PreH4 : (smaller_length <= 500000)) (PreH5 : (1 <= larger_length)) (PreH6 : (larger_length <= 500000)) (PreH7 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH9 : (0 <= first_row)) (PreH10 : (first_row < smaller_length)) (PreH11 : (0 <= last_row)) (PreH12 : (last_row < smaller_length)) (PreH13 : (0 <= first_column)) (PreH14 : (first_column < larger_length)) (PreH15 : (0 <= last_column)) (PreH16 : (last_column < larger_length)) (PreH17 : ((step * step ) = 1)) (PreH18 : (0 <= (step * (last_row - first_row ) ))) (PreH19 : (0 <= (step * (last_column - first_column ) ))) (PreH20 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH21 : ((-1) <= row)) (PreH22 : (row <= smaller_length)) (PreH23 : ((-1) <= column)) (PreH24 : (column <= larger_length)) (PreH25 : (step = 1)) (PreH26 : (first_row <= row)) (PreH27 : (row <= (last_row + 1 ))) (PreH28 : (first_column <= column)) (PreH29 : (column <= (last_column + 1 ))) (PreH30 : (0 <= row_minimum)) (PreH31 : (row_minimum <= 1000000000)) (PreH32 : ((-1) <= column_maximum)) (PreH33 : (column_maximum < 1000000000)) (PreH34 : (column <> first_column)) (PreH35 : (column = (last_column + step ))) (PreH36 : (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum )),
  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
|--
  “ (1 = 1) ”
  &&  “ (LessPath xs ys first_row first_column step last_row last_column ) ”
  &&  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
) \/
(
forall (xs: (@list Z)) (ys: (@list Z)) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (column_maximum: Z)  (PreH1 : (column = (last_column + step ))) (PreH2 : (row = (last_row + step ))) (PreH3 : (1 <= smaller_length)) (PreH4 : (smaller_length <= 500000)) (PreH5 : (1 <= larger_length)) (PreH6 : (larger_length <= 500000)) (PreH7 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH9 : (0 <= first_row)) (PreH10 : (first_row < smaller_length)) (PreH11 : (0 <= last_row)) (PreH12 : (last_row < smaller_length)) (PreH13 : (0 <= first_column)) (PreH14 : (first_column < larger_length)) (PreH15 : (0 <= last_column)) (PreH16 : (last_column < larger_length)) (PreH17 : ((step * step ) = 1)) (PreH18 : (0 <= (step * (last_row - first_row ) ))) (PreH19 : (0 <= (step * (last_column - first_column ) ))) (PreH20 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH21 : ((-1) <= row)) (PreH22 : (row <= smaller_length)) (PreH23 : ((-1) <= column)) (PreH24 : (column <= larger_length)) (PreH25 : (step = 1)) (PreH26 : (first_row <= row)) (PreH27 : (row <= (last_row + 1 ))) (PreH28 : (first_column <= column)) (PreH29 : (column <= (last_column + 1 ))) (PreH30 : (0 <= row_minimum)) (PreH31 : (row_minimum <= 1000000000)) (PreH32 : ((-1) <= column_maximum)) (PreH33 : (column_maximum < 1000000000)) (PreH34 : (column <> first_column)) (PreH35 : (column = (last_column + step ))) (PreH36 : (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum )),
  TT && emp 
|--
  “ (LessPath xs ys first_row first_column 1 last_row last_column ) ”
  &&  emp
).

Definition scan_less_path_return_wit_9_split_goal_1 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (column_maximum: Z)  (PreH1 : (column = (last_column + step ))) (PreH2 : (row = (last_row + step ))) (PreH3 : (1 <= smaller_length)) (PreH4 : (smaller_length <= 500000)) (PreH5 : (1 <= larger_length)) (PreH6 : (larger_length <= 500000)) (PreH7 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH9 : (0 <= first_row)) (PreH10 : (first_row < smaller_length)) (PreH11 : (0 <= last_row)) (PreH12 : (last_row < smaller_length)) (PreH13 : (0 <= first_column)) (PreH14 : (first_column < larger_length)) (PreH15 : (0 <= last_column)) (PreH16 : (last_column < larger_length)) (PreH17 : ((step * step ) = 1)) (PreH18 : (0 <= (step * (last_row - first_row ) ))) (PreH19 : (0 <= (step * (last_column - first_column ) ))) (PreH20 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH21 : ((-1) <= row)) (PreH22 : (row <= smaller_length)) (PreH23 : ((-1) <= column)) (PreH24 : (column <= larger_length)) (PreH25 : (step = 1)) (PreH26 : (first_row <= row)) (PreH27 : (row <= (last_row + 1 ))) (PreH28 : (first_column <= column)) (PreH29 : (column <= (last_column + 1 ))) (PreH30 : (0 <= row_minimum)) (PreH31 : (row_minimum <= 1000000000)) (PreH32 : ((-1) <= column_maximum)) (PreH33 : (column_maximum < 1000000000)) (PreH34 : (column <> first_column)) (PreH35 : (column = (last_column + step ))) (PreH36 : (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum )),
  (LessPath xs ys first_row first_column 1 last_row last_column )
.

Definition scan_less_path_return_wit_10 :=
(
forall (xs: (@list Z)) (ys: (@list Z)) (smaller: Z) (larger: Z) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (current: Z) (column_maximum: Z)  (PreH1 : (current >= column_maximum)) (PreH2 : (column = (last_column + step ))) (PreH3 : (1 <= smaller_length)) (PreH4 : (smaller_length <= 500000)) (PreH5 : (1 <= larger_length)) (PreH6 : (larger_length <= 500000)) (PreH7 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH9 : (0 <= first_row)) (PreH10 : (first_row < smaller_length)) (PreH11 : (0 <= last_row)) (PreH12 : (last_row < smaller_length)) (PreH13 : (0 <= first_column)) (PreH14 : (first_column < larger_length)) (PreH15 : (0 <= last_column)) (PreH16 : (last_column < larger_length)) (PreH17 : ((step * step ) = 1)) (PreH18 : (0 <= (step * (last_row - first_row ) ))) (PreH19 : (0 <= (step * (last_column - first_column ) ))) (PreH20 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH21 : ((-1) <= row)) (PreH22 : (row <= smaller_length)) (PreH23 : ((-1) <= column)) (PreH24 : (column <= larger_length)) (PreH25 : (step = (-1))) (PreH26 : (first_row >= row)) (PreH27 : (row >= last_row)) (PreH28 : (first_column >= column)) (PreH29 : (column >= (last_column - 1 ))) (PreH30 : (0 <= row)) (PreH31 : (row < smaller_length)) (PreH32 : (row_minimum = current)) (PreH33 : (current = ((@Znth Z) (row) (xs) (0)))) (PreH34 : (0 <= current)) (PreH35 : (current < 1000000000)) (PreH36 : ((column = first_column) -> (row = first_row))) (PreH37 : ((-1) <= column_maximum)) (PreH38 : (column_maximum < 1000000000)) (PreH39 : (AlignmentFrontier xs ys first_row first_column (row + step ) column step row_minimum column_maximum )),
  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
|--
  “ (0 = 0) ”
  &&  “ ~((LessPath xs ys first_row first_column step last_row last_column )) ”
  &&  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
) \/
(
forall (xs: (@list Z)) (ys: (@list Z)) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (current: Z) (column_maximum: Z)  (PreH1 : (current >= column_maximum)) (PreH2 : (column = (last_column + step ))) (PreH3 : (1 <= smaller_length)) (PreH4 : (smaller_length <= 500000)) (PreH5 : (1 <= larger_length)) (PreH6 : (larger_length <= 500000)) (PreH7 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH9 : (0 <= first_row)) (PreH10 : (first_row < smaller_length)) (PreH11 : (0 <= last_row)) (PreH12 : (last_row < smaller_length)) (PreH13 : (0 <= first_column)) (PreH14 : (first_column < larger_length)) (PreH15 : (0 <= last_column)) (PreH16 : (last_column < larger_length)) (PreH17 : ((step * step ) = 1)) (PreH18 : (0 <= (step * (last_row - first_row ) ))) (PreH19 : (0 <= (step * (last_column - first_column ) ))) (PreH20 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH21 : ((-1) <= row)) (PreH22 : (row <= smaller_length)) (PreH23 : ((-1) <= column)) (PreH24 : (column <= larger_length)) (PreH25 : (step = (-1))) (PreH26 : (first_row >= row)) (PreH27 : (row >= last_row)) (PreH28 : (first_column >= column)) (PreH29 : (column >= (last_column - 1 ))) (PreH30 : (0 <= row)) (PreH31 : (row < smaller_length)) (PreH32 : (row_minimum = current)) (PreH33 : (current = ((@Znth Z) (row) (xs) (0)))) (PreH34 : (0 <= current)) (PreH35 : (current < 1000000000)) (PreH36 : ((column = first_column) -> (row = first_row))) (PreH37 : ((-1) <= column_maximum)) (PreH38 : (column_maximum < 1000000000)) (PreH39 : (AlignmentFrontier xs ys first_row first_column (row + step ) column step row_minimum column_maximum )),
  TT && emp 
|--
  “ ~((LessPath xs ys first_row first_column (-1) last_row last_column )) ”
  &&  emp
).

Definition scan_less_path_return_wit_10_split_goal_1 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (current: Z) (column_maximum: Z)  (PreH1 : (current >= column_maximum)) (PreH2 : (column = (last_column + step ))) (PreH3 : (1 <= smaller_length)) (PreH4 : (smaller_length <= 500000)) (PreH5 : (1 <= larger_length)) (PreH6 : (larger_length <= 500000)) (PreH7 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH9 : (0 <= first_row)) (PreH10 : (first_row < smaller_length)) (PreH11 : (0 <= last_row)) (PreH12 : (last_row < smaller_length)) (PreH13 : (0 <= first_column)) (PreH14 : (first_column < larger_length)) (PreH15 : (0 <= last_column)) (PreH16 : (last_column < larger_length)) (PreH17 : ((step * step ) = 1)) (PreH18 : (0 <= (step * (last_row - first_row ) ))) (PreH19 : (0 <= (step * (last_column - first_column ) ))) (PreH20 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH21 : ((-1) <= row)) (PreH22 : (row <= smaller_length)) (PreH23 : ((-1) <= column)) (PreH24 : (column <= larger_length)) (PreH25 : (step = (-1))) (PreH26 : (first_row >= row)) (PreH27 : (row >= last_row)) (PreH28 : (first_column >= column)) (PreH29 : (column >= (last_column - 1 ))) (PreH30 : (0 <= row)) (PreH31 : (row < smaller_length)) (PreH32 : (row_minimum = current)) (PreH33 : (current = ((@Znth Z) (row) (xs) (0)))) (PreH34 : (0 <= current)) (PreH35 : (current < 1000000000)) (PreH36 : ((column = first_column) -> (row = first_row))) (PreH37 : ((-1) <= column_maximum)) (PreH38 : (column_maximum < 1000000000)) (PreH39 : (AlignmentFrontier xs ys first_row first_column (row + step ) column step row_minimum column_maximum )),
  ~((LessPath xs ys first_row first_column (-1) last_row last_column ))
.

Definition scan_less_path_return_wit_11 :=
(
forall (xs: (@list Z)) (ys: (@list Z)) (smaller: Z) (larger: Z) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (current: Z) (column_maximum: Z)  (PreH1 : (current >= column_maximum)) (PreH2 : (column = (last_column + step ))) (PreH3 : (1 <= smaller_length)) (PreH4 : (smaller_length <= 500000)) (PreH5 : (1 <= larger_length)) (PreH6 : (larger_length <= 500000)) (PreH7 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH9 : (0 <= first_row)) (PreH10 : (first_row < smaller_length)) (PreH11 : (0 <= last_row)) (PreH12 : (last_row < smaller_length)) (PreH13 : (0 <= first_column)) (PreH14 : (first_column < larger_length)) (PreH15 : (0 <= last_column)) (PreH16 : (last_column < larger_length)) (PreH17 : ((step * step ) = 1)) (PreH18 : (0 <= (step * (last_row - first_row ) ))) (PreH19 : (0 <= (step * (last_column - first_column ) ))) (PreH20 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH21 : ((-1) <= row)) (PreH22 : (row <= smaller_length)) (PreH23 : ((-1) <= column)) (PreH24 : (column <= larger_length)) (PreH25 : (step = 1)) (PreH26 : (first_row <= row)) (PreH27 : (row <= last_row)) (PreH28 : (first_column <= column)) (PreH29 : (column <= (last_column + 1 ))) (PreH30 : (0 <= row)) (PreH31 : (row < smaller_length)) (PreH32 : (row_minimum = current)) (PreH33 : (current = ((@Znth Z) (row) (xs) (0)))) (PreH34 : (0 <= current)) (PreH35 : (current < 1000000000)) (PreH36 : ((column = first_column) -> (row = first_row))) (PreH37 : ((-1) <= column_maximum)) (PreH38 : (column_maximum < 1000000000)) (PreH39 : (AlignmentFrontier xs ys first_row first_column (row + step ) column step row_minimum column_maximum )),
  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
|--
  “ (0 = 0) ”
  &&  “ ~((LessPath xs ys first_row first_column step last_row last_column )) ”
  &&  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
) \/
(
forall (xs: (@list Z)) (ys: (@list Z)) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (current: Z) (column_maximum: Z)  (PreH1 : (current >= column_maximum)) (PreH2 : (column = (last_column + step ))) (PreH3 : (1 <= smaller_length)) (PreH4 : (smaller_length <= 500000)) (PreH5 : (1 <= larger_length)) (PreH6 : (larger_length <= 500000)) (PreH7 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH9 : (0 <= first_row)) (PreH10 : (first_row < smaller_length)) (PreH11 : (0 <= last_row)) (PreH12 : (last_row < smaller_length)) (PreH13 : (0 <= first_column)) (PreH14 : (first_column < larger_length)) (PreH15 : (0 <= last_column)) (PreH16 : (last_column < larger_length)) (PreH17 : ((step * step ) = 1)) (PreH18 : (0 <= (step * (last_row - first_row ) ))) (PreH19 : (0 <= (step * (last_column - first_column ) ))) (PreH20 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH21 : ((-1) <= row)) (PreH22 : (row <= smaller_length)) (PreH23 : ((-1) <= column)) (PreH24 : (column <= larger_length)) (PreH25 : (step = 1)) (PreH26 : (first_row <= row)) (PreH27 : (row <= last_row)) (PreH28 : (first_column <= column)) (PreH29 : (column <= (last_column + 1 ))) (PreH30 : (0 <= row)) (PreH31 : (row < smaller_length)) (PreH32 : (row_minimum = current)) (PreH33 : (current = ((@Znth Z) (row) (xs) (0)))) (PreH34 : (0 <= current)) (PreH35 : (current < 1000000000)) (PreH36 : ((column = first_column) -> (row = first_row))) (PreH37 : ((-1) <= column_maximum)) (PreH38 : (column_maximum < 1000000000)) (PreH39 : (AlignmentFrontier xs ys first_row first_column (row + step ) column step row_minimum column_maximum )),
  TT && emp 
|--
  “ ~((LessPath xs ys first_row first_column 1 last_row last_column )) ”
  &&  emp
).

Definition scan_less_path_return_wit_11_split_goal_1 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (current: Z) (column_maximum: Z)  (PreH1 : (current >= column_maximum)) (PreH2 : (column = (last_column + step ))) (PreH3 : (1 <= smaller_length)) (PreH4 : (smaller_length <= 500000)) (PreH5 : (1 <= larger_length)) (PreH6 : (larger_length <= 500000)) (PreH7 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH9 : (0 <= first_row)) (PreH10 : (first_row < smaller_length)) (PreH11 : (0 <= last_row)) (PreH12 : (last_row < smaller_length)) (PreH13 : (0 <= first_column)) (PreH14 : (first_column < larger_length)) (PreH15 : (0 <= last_column)) (PreH16 : (last_column < larger_length)) (PreH17 : ((step * step ) = 1)) (PreH18 : (0 <= (step * (last_row - first_row ) ))) (PreH19 : (0 <= (step * (last_column - first_column ) ))) (PreH20 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH21 : ((-1) <= row)) (PreH22 : (row <= smaller_length)) (PreH23 : ((-1) <= column)) (PreH24 : (column <= larger_length)) (PreH25 : (step = 1)) (PreH26 : (first_row <= row)) (PreH27 : (row <= last_row)) (PreH28 : (first_column <= column)) (PreH29 : (column <= (last_column + 1 ))) (PreH30 : (0 <= row)) (PreH31 : (row < smaller_length)) (PreH32 : (row_minimum = current)) (PreH33 : (current = ((@Znth Z) (row) (xs) (0)))) (PreH34 : (0 <= current)) (PreH35 : (current < 1000000000)) (PreH36 : ((column = first_column) -> (row = first_row))) (PreH37 : ((-1) <= column_maximum)) (PreH38 : (column_maximum < 1000000000)) (PreH39 : (AlignmentFrontier xs ys first_row first_column (row + step ) column step row_minimum column_maximum )),
  ~((LessPath xs ys first_row first_column 1 last_row last_column ))
.

Definition scan_less_path_return_wit_12 :=
(
forall (xs: (@list Z)) (ys: (@list Z)) (smaller: Z) (larger: Z) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (current: Z) (column_maximum: Z)  (PreH1 : (current >= column_maximum)) (PreH2 : ((Znth column ys 0) <= row_minimum)) (PreH3 : (column <> (last_column + step ))) (PreH4 : (1 <= smaller_length)) (PreH5 : (smaller_length <= 500000)) (PreH6 : (1 <= larger_length)) (PreH7 : (larger_length <= 500000)) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH9 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH10 : (0 <= first_row)) (PreH11 : (first_row < smaller_length)) (PreH12 : (0 <= last_row)) (PreH13 : (last_row < smaller_length)) (PreH14 : (0 <= first_column)) (PreH15 : (first_column < larger_length)) (PreH16 : (0 <= last_column)) (PreH17 : (last_column < larger_length)) (PreH18 : ((step * step ) = 1)) (PreH19 : (0 <= (step * (last_row - first_row ) ))) (PreH20 : (0 <= (step * (last_column - first_column ) ))) (PreH21 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH22 : ((-1) <= row)) (PreH23 : (row <= smaller_length)) (PreH24 : ((-1) <= column)) (PreH25 : (column <= larger_length)) (PreH26 : (step = 1)) (PreH27 : (first_row <= row)) (PreH28 : (row <= last_row)) (PreH29 : (first_column <= column)) (PreH30 : (column <= (last_column + 1 ))) (PreH31 : (0 <= row)) (PreH32 : (row < smaller_length)) (PreH33 : (row_minimum = current)) (PreH34 : (current = ((@Znth Z) (row) (xs) (0)))) (PreH35 : (0 <= current)) (PreH36 : (current < 1000000000)) (PreH37 : ((column = first_column) -> (row = first_row))) (PreH38 : ((-1) <= column_maximum)) (PreH39 : (column_maximum < 1000000000)) (PreH40 : (AlignmentFrontier xs ys first_row first_column (row + step ) column step row_minimum column_maximum )),
  (IntArray.full larger larger_length ys )
  **  (IntArray.full smaller smaller_length xs )
|--
  “ (0 = 0) ”
  &&  “ ~((LessPath xs ys first_row first_column step last_row last_column )) ”
  &&  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
) \/
(
forall (xs: (@list Z)) (ys: (@list Z)) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (current: Z) (column_maximum: Z)  (PreH1 : (current >= column_maximum)) (PreH2 : ((Znth column ys 0) <= row_minimum)) (PreH3 : (column <> (last_column + step ))) (PreH4 : (1 <= smaller_length)) (PreH5 : (smaller_length <= 500000)) (PreH6 : (1 <= larger_length)) (PreH7 : (larger_length <= 500000)) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH9 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH10 : (0 <= first_row)) (PreH11 : (first_row < smaller_length)) (PreH12 : (0 <= last_row)) (PreH13 : (last_row < smaller_length)) (PreH14 : (0 <= first_column)) (PreH15 : (first_column < larger_length)) (PreH16 : (0 <= last_column)) (PreH17 : (last_column < larger_length)) (PreH18 : ((step * step ) = 1)) (PreH19 : (0 <= (step * (last_row - first_row ) ))) (PreH20 : (0 <= (step * (last_column - first_column ) ))) (PreH21 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH22 : ((-1) <= row)) (PreH23 : (row <= smaller_length)) (PreH24 : ((-1) <= column)) (PreH25 : (column <= larger_length)) (PreH26 : (step = 1)) (PreH27 : (first_row <= row)) (PreH28 : (row <= last_row)) (PreH29 : (first_column <= column)) (PreH30 : (column <= (last_column + 1 ))) (PreH31 : (0 <= row)) (PreH32 : (row < smaller_length)) (PreH33 : (row_minimum = current)) (PreH34 : (current = ((@Znth Z) (row) (xs) (0)))) (PreH35 : (0 <= current)) (PreH36 : (current < 1000000000)) (PreH37 : ((column = first_column) -> (row = first_row))) (PreH38 : ((-1) <= column_maximum)) (PreH39 : (column_maximum < 1000000000)) (PreH40 : (AlignmentFrontier xs ys first_row first_column (row + step ) column step row_minimum column_maximum )),
  TT && emp 
|--
  “ ~((LessPath xs ys first_row first_column 1 last_row last_column )) ”
  &&  emp
).

Definition scan_less_path_return_wit_12_split_goal_1 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (current: Z) (column_maximum: Z)  (PreH1 : (current >= column_maximum)) (PreH2 : ((Znth column ys 0) <= row_minimum)) (PreH3 : (column <> (last_column + step ))) (PreH4 : (1 <= smaller_length)) (PreH5 : (smaller_length <= 500000)) (PreH6 : (1 <= larger_length)) (PreH7 : (larger_length <= 500000)) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH9 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH10 : (0 <= first_row)) (PreH11 : (first_row < smaller_length)) (PreH12 : (0 <= last_row)) (PreH13 : (last_row < smaller_length)) (PreH14 : (0 <= first_column)) (PreH15 : (first_column < larger_length)) (PreH16 : (0 <= last_column)) (PreH17 : (last_column < larger_length)) (PreH18 : ((step * step ) = 1)) (PreH19 : (0 <= (step * (last_row - first_row ) ))) (PreH20 : (0 <= (step * (last_column - first_column ) ))) (PreH21 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH22 : ((-1) <= row)) (PreH23 : (row <= smaller_length)) (PreH24 : ((-1) <= column)) (PreH25 : (column <= larger_length)) (PreH26 : (step = 1)) (PreH27 : (first_row <= row)) (PreH28 : (row <= last_row)) (PreH29 : (first_column <= column)) (PreH30 : (column <= (last_column + 1 ))) (PreH31 : (0 <= row)) (PreH32 : (row < smaller_length)) (PreH33 : (row_minimum = current)) (PreH34 : (current = ((@Znth Z) (row) (xs) (0)))) (PreH35 : (0 <= current)) (PreH36 : (current < 1000000000)) (PreH37 : ((column = first_column) -> (row = first_row))) (PreH38 : ((-1) <= column_maximum)) (PreH39 : (column_maximum < 1000000000)) (PreH40 : (AlignmentFrontier xs ys first_row first_column (row + step ) column step row_minimum column_maximum )),
  ~((LessPath xs ys first_row first_column 1 last_row last_column ))
.

Definition scan_less_path_return_wit_13 :=
(
forall (xs: (@list Z)) (ys: (@list Z)) (smaller: Z) (larger: Z) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (current: Z) (column_maximum: Z)  (PreH1 : (current >= column_maximum)) (PreH2 : ((Znth column ys 0) <= row_minimum)) (PreH3 : (column <> (last_column + step ))) (PreH4 : (1 <= smaller_length)) (PreH5 : (smaller_length <= 500000)) (PreH6 : (1 <= larger_length)) (PreH7 : (larger_length <= 500000)) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH9 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH10 : (0 <= first_row)) (PreH11 : (first_row < smaller_length)) (PreH12 : (0 <= last_row)) (PreH13 : (last_row < smaller_length)) (PreH14 : (0 <= first_column)) (PreH15 : (first_column < larger_length)) (PreH16 : (0 <= last_column)) (PreH17 : (last_column < larger_length)) (PreH18 : ((step * step ) = 1)) (PreH19 : (0 <= (step * (last_row - first_row ) ))) (PreH20 : (0 <= (step * (last_column - first_column ) ))) (PreH21 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH22 : ((-1) <= row)) (PreH23 : (row <= smaller_length)) (PreH24 : ((-1) <= column)) (PreH25 : (column <= larger_length)) (PreH26 : (step = (-1))) (PreH27 : (first_row >= row)) (PreH28 : (row >= last_row)) (PreH29 : (first_column >= column)) (PreH30 : (column >= (last_column - 1 ))) (PreH31 : (0 <= row)) (PreH32 : (row < smaller_length)) (PreH33 : (row_minimum = current)) (PreH34 : (current = ((@Znth Z) (row) (xs) (0)))) (PreH35 : (0 <= current)) (PreH36 : (current < 1000000000)) (PreH37 : ((column = first_column) -> (row = first_row))) (PreH38 : ((-1) <= column_maximum)) (PreH39 : (column_maximum < 1000000000)) (PreH40 : (AlignmentFrontier xs ys first_row first_column (row + step ) column step row_minimum column_maximum )),
  (IntArray.full larger larger_length ys )
  **  (IntArray.full smaller smaller_length xs )
|--
  “ (0 = 0) ”
  &&  “ ~((LessPath xs ys first_row first_column step last_row last_column )) ”
  &&  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
) \/
(
forall (xs: (@list Z)) (ys: (@list Z)) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (current: Z) (column_maximum: Z)  (PreH1 : (current >= column_maximum)) (PreH2 : ((Znth column ys 0) <= row_minimum)) (PreH3 : (column <> (last_column + step ))) (PreH4 : (1 <= smaller_length)) (PreH5 : (smaller_length <= 500000)) (PreH6 : (1 <= larger_length)) (PreH7 : (larger_length <= 500000)) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH9 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH10 : (0 <= first_row)) (PreH11 : (first_row < smaller_length)) (PreH12 : (0 <= last_row)) (PreH13 : (last_row < smaller_length)) (PreH14 : (0 <= first_column)) (PreH15 : (first_column < larger_length)) (PreH16 : (0 <= last_column)) (PreH17 : (last_column < larger_length)) (PreH18 : ((step * step ) = 1)) (PreH19 : (0 <= (step * (last_row - first_row ) ))) (PreH20 : (0 <= (step * (last_column - first_column ) ))) (PreH21 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH22 : ((-1) <= row)) (PreH23 : (row <= smaller_length)) (PreH24 : ((-1) <= column)) (PreH25 : (column <= larger_length)) (PreH26 : (step = (-1))) (PreH27 : (first_row >= row)) (PreH28 : (row >= last_row)) (PreH29 : (first_column >= column)) (PreH30 : (column >= (last_column - 1 ))) (PreH31 : (0 <= row)) (PreH32 : (row < smaller_length)) (PreH33 : (row_minimum = current)) (PreH34 : (current = ((@Znth Z) (row) (xs) (0)))) (PreH35 : (0 <= current)) (PreH36 : (current < 1000000000)) (PreH37 : ((column = first_column) -> (row = first_row))) (PreH38 : ((-1) <= column_maximum)) (PreH39 : (column_maximum < 1000000000)) (PreH40 : (AlignmentFrontier xs ys first_row first_column (row + step ) column step row_minimum column_maximum )),
  TT && emp 
|--
  “ ~((LessPath xs ys first_row first_column (-1) last_row last_column )) ”
  &&  emp
).

Definition scan_less_path_return_wit_13_split_goal_1 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (current: Z) (column_maximum: Z)  (PreH1 : (current >= column_maximum)) (PreH2 : ((Znth column ys 0) <= row_minimum)) (PreH3 : (column <> (last_column + step ))) (PreH4 : (1 <= smaller_length)) (PreH5 : (smaller_length <= 500000)) (PreH6 : (1 <= larger_length)) (PreH7 : (larger_length <= 500000)) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH9 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH10 : (0 <= first_row)) (PreH11 : (first_row < smaller_length)) (PreH12 : (0 <= last_row)) (PreH13 : (last_row < smaller_length)) (PreH14 : (0 <= first_column)) (PreH15 : (first_column < larger_length)) (PreH16 : (0 <= last_column)) (PreH17 : (last_column < larger_length)) (PreH18 : ((step * step ) = 1)) (PreH19 : (0 <= (step * (last_row - first_row ) ))) (PreH20 : (0 <= (step * (last_column - first_column ) ))) (PreH21 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH22 : ((-1) <= row)) (PreH23 : (row <= smaller_length)) (PreH24 : ((-1) <= column)) (PreH25 : (column <= larger_length)) (PreH26 : (step = (-1))) (PreH27 : (first_row >= row)) (PreH28 : (row >= last_row)) (PreH29 : (first_column >= column)) (PreH30 : (column >= (last_column - 1 ))) (PreH31 : (0 <= row)) (PreH32 : (row < smaller_length)) (PreH33 : (row_minimum = current)) (PreH34 : (current = ((@Znth Z) (row) (xs) (0)))) (PreH35 : (0 <= current)) (PreH36 : (current < 1000000000)) (PreH37 : ((column = first_column) -> (row = first_row))) (PreH38 : ((-1) <= column_maximum)) (PreH39 : (column_maximum < 1000000000)) (PreH40 : (AlignmentFrontier xs ys first_row first_column (row + step ) column step row_minimum column_maximum )),
  ~((LessPath xs ys first_row first_column (-1) last_row last_column ))
.

Definition scan_less_path_return_wit_14 :=
(
forall (xs: (@list Z)) (ys: (@list Z)) (smaller: Z) (larger: Z) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (column_maximum: Z)  (PreH1 : ((Znth row xs 0) >= column_maximum)) (PreH2 : ((Znth row xs 0) >= row_minimum)) (PreH3 : (row <> (last_row + step ))) (PreH4 : (1 <= smaller_length)) (PreH5 : (smaller_length <= 500000)) (PreH6 : (1 <= larger_length)) (PreH7 : (larger_length <= 500000)) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH9 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH10 : (0 <= first_row)) (PreH11 : (first_row < smaller_length)) (PreH12 : (0 <= last_row)) (PreH13 : (last_row < smaller_length)) (PreH14 : (0 <= first_column)) (PreH15 : (first_column < larger_length)) (PreH16 : (0 <= last_column)) (PreH17 : (last_column < larger_length)) (PreH18 : ((step * step ) = 1)) (PreH19 : (0 <= (step * (last_row - first_row ) ))) (PreH20 : (0 <= (step * (last_column - first_column ) ))) (PreH21 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH22 : ((-1) <= row)) (PreH23 : (row <= smaller_length)) (PreH24 : ((-1) <= column)) (PreH25 : (column <= larger_length)) (PreH26 : (step = (-1))) (PreH27 : (first_row >= row)) (PreH28 : (row >= (last_row - 1 ))) (PreH29 : (first_column >= column)) (PreH30 : (column >= (last_column - 1 ))) (PreH31 : (0 <= row_minimum)) (PreH32 : (row_minimum <= 1000000000)) (PreH33 : ((-1) <= column_maximum)) (PreH34 : (column_maximum < 1000000000)) (PreH35 : (row = first_row)) (PreH36 : (((@Znth Z) (column) (ys) (0)) <= row_minimum)) (PreH37 : (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum )),
  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
|--
  “ (0 = 0) ”
  &&  “ ~((LessPath xs ys first_row first_column step last_row last_column )) ”
  &&  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
) \/
(
forall (xs: (@list Z)) (ys: (@list Z)) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (column_maximum: Z)  (PreH1 : ((Znth row xs 0) >= column_maximum)) (PreH2 : ((Znth row xs 0) >= row_minimum)) (PreH3 : (row <> (last_row + step ))) (PreH4 : (1 <= smaller_length)) (PreH5 : (smaller_length <= 500000)) (PreH6 : (1 <= larger_length)) (PreH7 : (larger_length <= 500000)) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH9 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH10 : (0 <= first_row)) (PreH11 : (first_row < smaller_length)) (PreH12 : (0 <= last_row)) (PreH13 : (last_row < smaller_length)) (PreH14 : (0 <= first_column)) (PreH15 : (first_column < larger_length)) (PreH16 : (0 <= last_column)) (PreH17 : (last_column < larger_length)) (PreH18 : ((step * step ) = 1)) (PreH19 : (0 <= (step * (last_row - first_row ) ))) (PreH20 : (0 <= (step * (last_column - first_column ) ))) (PreH21 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH22 : ((-1) <= row)) (PreH23 : (row <= smaller_length)) (PreH24 : ((-1) <= column)) (PreH25 : (column <= larger_length)) (PreH26 : (step = (-1))) (PreH27 : (first_row >= row)) (PreH28 : (row >= (last_row - 1 ))) (PreH29 : (first_column >= column)) (PreH30 : (column >= (last_column - 1 ))) (PreH31 : (0 <= row_minimum)) (PreH32 : (row_minimum <= 1000000000)) (PreH33 : ((-1) <= column_maximum)) (PreH34 : (column_maximum < 1000000000)) (PreH35 : (row = first_row)) (PreH36 : (((@Znth Z) (column) (ys) (0)) <= row_minimum)) (PreH37 : (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum )),
  TT && emp 
|--
  “ ~((LessPath xs ys first_row first_column (-1) last_row last_column )) ”
  &&  emp
).

Definition scan_less_path_return_wit_14_split_goal_1 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (column_maximum: Z)  (PreH1 : ((Znth row xs 0) >= column_maximum)) (PreH2 : ((Znth row xs 0) >= row_minimum)) (PreH3 : (row <> (last_row + step ))) (PreH4 : (1 <= smaller_length)) (PreH5 : (smaller_length <= 500000)) (PreH6 : (1 <= larger_length)) (PreH7 : (larger_length <= 500000)) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH9 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH10 : (0 <= first_row)) (PreH11 : (first_row < smaller_length)) (PreH12 : (0 <= last_row)) (PreH13 : (last_row < smaller_length)) (PreH14 : (0 <= first_column)) (PreH15 : (first_column < larger_length)) (PreH16 : (0 <= last_column)) (PreH17 : (last_column < larger_length)) (PreH18 : ((step * step ) = 1)) (PreH19 : (0 <= (step * (last_row - first_row ) ))) (PreH20 : (0 <= (step * (last_column - first_column ) ))) (PreH21 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH22 : ((-1) <= row)) (PreH23 : (row <= smaller_length)) (PreH24 : ((-1) <= column)) (PreH25 : (column <= larger_length)) (PreH26 : (step = (-1))) (PreH27 : (first_row >= row)) (PreH28 : (row >= (last_row - 1 ))) (PreH29 : (first_column >= column)) (PreH30 : (column >= (last_column - 1 ))) (PreH31 : (0 <= row_minimum)) (PreH32 : (row_minimum <= 1000000000)) (PreH33 : ((-1) <= column_maximum)) (PreH34 : (column_maximum < 1000000000)) (PreH35 : (row = first_row)) (PreH36 : (((@Znth Z) (column) (ys) (0)) <= row_minimum)) (PreH37 : (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum )),
  ~((LessPath xs ys first_row first_column (-1) last_row last_column ))
.

Definition scan_less_path_return_wit_15 :=
(
forall (xs: (@list Z)) (ys: (@list Z)) (smaller: Z) (larger: Z) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (column_maximum: Z)  (PreH1 : ((Znth row xs 0) >= column_maximum)) (PreH2 : ((Znth row xs 0) >= row_minimum)) (PreH3 : (row <> (last_row + step ))) (PreH4 : (1 <= smaller_length)) (PreH5 : (smaller_length <= 500000)) (PreH6 : (1 <= larger_length)) (PreH7 : (larger_length <= 500000)) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH9 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH10 : (0 <= first_row)) (PreH11 : (first_row < smaller_length)) (PreH12 : (0 <= last_row)) (PreH13 : (last_row < smaller_length)) (PreH14 : (0 <= first_column)) (PreH15 : (first_column < larger_length)) (PreH16 : (0 <= last_column)) (PreH17 : (last_column < larger_length)) (PreH18 : ((step * step ) = 1)) (PreH19 : (0 <= (step * (last_row - first_row ) ))) (PreH20 : (0 <= (step * (last_column - first_column ) ))) (PreH21 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH22 : ((-1) <= row)) (PreH23 : (row <= smaller_length)) (PreH24 : ((-1) <= column)) (PreH25 : (column <= larger_length)) (PreH26 : (step = (-1))) (PreH27 : (first_row >= row)) (PreH28 : (row >= (last_row - 1 ))) (PreH29 : (first_column >= column)) (PreH30 : (column >= (last_column - 1 ))) (PreH31 : (0 <= row_minimum)) (PreH32 : (row_minimum <= 1000000000)) (PreH33 : ((-1) <= column_maximum)) (PreH34 : (column_maximum < 1000000000)) (PreH35 : (row = first_row)) (PreH36 : (column = (last_column + step ))) (PreH37 : (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum )),
  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
|--
  “ (0 = 0) ”
  &&  “ ~((LessPath xs ys first_row first_column step last_row last_column )) ”
  &&  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
) \/
(
forall (xs: (@list Z)) (ys: (@list Z)) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (column_maximum: Z)  (PreH1 : ((Znth row xs 0) >= column_maximum)) (PreH2 : ((Znth row xs 0) >= row_minimum)) (PreH3 : (row <> (last_row + step ))) (PreH4 : (1 <= smaller_length)) (PreH5 : (smaller_length <= 500000)) (PreH6 : (1 <= larger_length)) (PreH7 : (larger_length <= 500000)) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH9 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH10 : (0 <= first_row)) (PreH11 : (first_row < smaller_length)) (PreH12 : (0 <= last_row)) (PreH13 : (last_row < smaller_length)) (PreH14 : (0 <= first_column)) (PreH15 : (first_column < larger_length)) (PreH16 : (0 <= last_column)) (PreH17 : (last_column < larger_length)) (PreH18 : ((step * step ) = 1)) (PreH19 : (0 <= (step * (last_row - first_row ) ))) (PreH20 : (0 <= (step * (last_column - first_column ) ))) (PreH21 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH22 : ((-1) <= row)) (PreH23 : (row <= smaller_length)) (PreH24 : ((-1) <= column)) (PreH25 : (column <= larger_length)) (PreH26 : (step = (-1))) (PreH27 : (first_row >= row)) (PreH28 : (row >= (last_row - 1 ))) (PreH29 : (first_column >= column)) (PreH30 : (column >= (last_column - 1 ))) (PreH31 : (0 <= row_minimum)) (PreH32 : (row_minimum <= 1000000000)) (PreH33 : ((-1) <= column_maximum)) (PreH34 : (column_maximum < 1000000000)) (PreH35 : (row = first_row)) (PreH36 : (column = (last_column + step ))) (PreH37 : (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum )),
  TT && emp 
|--
  “ ~((LessPath xs ys first_row first_column (-1) last_row last_column )) ”
  &&  emp
).

Definition scan_less_path_return_wit_15_split_goal_1 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (column_maximum: Z)  (PreH1 : ((Znth row xs 0) >= column_maximum)) (PreH2 : ((Znth row xs 0) >= row_minimum)) (PreH3 : (row <> (last_row + step ))) (PreH4 : (1 <= smaller_length)) (PreH5 : (smaller_length <= 500000)) (PreH6 : (1 <= larger_length)) (PreH7 : (larger_length <= 500000)) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH9 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH10 : (0 <= first_row)) (PreH11 : (first_row < smaller_length)) (PreH12 : (0 <= last_row)) (PreH13 : (last_row < smaller_length)) (PreH14 : (0 <= first_column)) (PreH15 : (first_column < larger_length)) (PreH16 : (0 <= last_column)) (PreH17 : (last_column < larger_length)) (PreH18 : ((step * step ) = 1)) (PreH19 : (0 <= (step * (last_row - first_row ) ))) (PreH20 : (0 <= (step * (last_column - first_column ) ))) (PreH21 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH22 : ((-1) <= row)) (PreH23 : (row <= smaller_length)) (PreH24 : ((-1) <= column)) (PreH25 : (column <= larger_length)) (PreH26 : (step = (-1))) (PreH27 : (first_row >= row)) (PreH28 : (row >= (last_row - 1 ))) (PreH29 : (first_column >= column)) (PreH30 : (column >= (last_column - 1 ))) (PreH31 : (0 <= row_minimum)) (PreH32 : (row_minimum <= 1000000000)) (PreH33 : ((-1) <= column_maximum)) (PreH34 : (column_maximum < 1000000000)) (PreH35 : (row = first_row)) (PreH36 : (column = (last_column + step ))) (PreH37 : (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum )),
  ~((LessPath xs ys first_row first_column (-1) last_row last_column ))
.

Definition scan_less_path_return_wit_16 :=
(
forall (xs: (@list Z)) (ys: (@list Z)) (smaller: Z) (larger: Z) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (column_maximum: Z)  (PreH1 : ((Znth row xs 0) >= column_maximum)) (PreH2 : ((Znth row xs 0) >= row_minimum)) (PreH3 : (row <> (last_row + step ))) (PreH4 : (1 <= smaller_length)) (PreH5 : (smaller_length <= 500000)) (PreH6 : (1 <= larger_length)) (PreH7 : (larger_length <= 500000)) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH9 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH10 : (0 <= first_row)) (PreH11 : (first_row < smaller_length)) (PreH12 : (0 <= last_row)) (PreH13 : (last_row < smaller_length)) (PreH14 : (0 <= first_column)) (PreH15 : (first_column < larger_length)) (PreH16 : (0 <= last_column)) (PreH17 : (last_column < larger_length)) (PreH18 : ((step * step ) = 1)) (PreH19 : (0 <= (step * (last_row - first_row ) ))) (PreH20 : (0 <= (step * (last_column - first_column ) ))) (PreH21 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH22 : ((-1) <= row)) (PreH23 : (row <= smaller_length)) (PreH24 : ((-1) <= column)) (PreH25 : (column <= larger_length)) (PreH26 : (step = (-1))) (PreH27 : (first_row >= row)) (PreH28 : (row >= (last_row - 1 ))) (PreH29 : (first_column >= column)) (PreH30 : (column >= (last_column - 1 ))) (PreH31 : (0 <= row_minimum)) (PreH32 : (row_minimum <= 1000000000)) (PreH33 : ((-1) <= column_maximum)) (PreH34 : (column_maximum < 1000000000)) (PreH35 : (column <> first_column)) (PreH36 : (((@Znth Z) (column) (ys) (0)) <= row_minimum)) (PreH37 : (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum )),
  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
|--
  “ (0 = 0) ”
  &&  “ ~((LessPath xs ys first_row first_column step last_row last_column )) ”
  &&  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
) \/
(
forall (xs: (@list Z)) (ys: (@list Z)) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (column_maximum: Z)  (PreH1 : ((Znth row xs 0) >= column_maximum)) (PreH2 : ((Znth row xs 0) >= row_minimum)) (PreH3 : (row <> (last_row + step ))) (PreH4 : (1 <= smaller_length)) (PreH5 : (smaller_length <= 500000)) (PreH6 : (1 <= larger_length)) (PreH7 : (larger_length <= 500000)) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH9 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH10 : (0 <= first_row)) (PreH11 : (first_row < smaller_length)) (PreH12 : (0 <= last_row)) (PreH13 : (last_row < smaller_length)) (PreH14 : (0 <= first_column)) (PreH15 : (first_column < larger_length)) (PreH16 : (0 <= last_column)) (PreH17 : (last_column < larger_length)) (PreH18 : ((step * step ) = 1)) (PreH19 : (0 <= (step * (last_row - first_row ) ))) (PreH20 : (0 <= (step * (last_column - first_column ) ))) (PreH21 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH22 : ((-1) <= row)) (PreH23 : (row <= smaller_length)) (PreH24 : ((-1) <= column)) (PreH25 : (column <= larger_length)) (PreH26 : (step = (-1))) (PreH27 : (first_row >= row)) (PreH28 : (row >= (last_row - 1 ))) (PreH29 : (first_column >= column)) (PreH30 : (column >= (last_column - 1 ))) (PreH31 : (0 <= row_minimum)) (PreH32 : (row_minimum <= 1000000000)) (PreH33 : ((-1) <= column_maximum)) (PreH34 : (column_maximum < 1000000000)) (PreH35 : (column <> first_column)) (PreH36 : (((@Znth Z) (column) (ys) (0)) <= row_minimum)) (PreH37 : (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum )),
  TT && emp 
|--
  “ ~((LessPath xs ys first_row first_column (-1) last_row last_column )) ”
  &&  emp
).

Definition scan_less_path_return_wit_16_split_goal_1 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (column_maximum: Z)  (PreH1 : ((Znth row xs 0) >= column_maximum)) (PreH2 : ((Znth row xs 0) >= row_minimum)) (PreH3 : (row <> (last_row + step ))) (PreH4 : (1 <= smaller_length)) (PreH5 : (smaller_length <= 500000)) (PreH6 : (1 <= larger_length)) (PreH7 : (larger_length <= 500000)) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH9 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH10 : (0 <= first_row)) (PreH11 : (first_row < smaller_length)) (PreH12 : (0 <= last_row)) (PreH13 : (last_row < smaller_length)) (PreH14 : (0 <= first_column)) (PreH15 : (first_column < larger_length)) (PreH16 : (0 <= last_column)) (PreH17 : (last_column < larger_length)) (PreH18 : ((step * step ) = 1)) (PreH19 : (0 <= (step * (last_row - first_row ) ))) (PreH20 : (0 <= (step * (last_column - first_column ) ))) (PreH21 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH22 : ((-1) <= row)) (PreH23 : (row <= smaller_length)) (PreH24 : ((-1) <= column)) (PreH25 : (column <= larger_length)) (PreH26 : (step = (-1))) (PreH27 : (first_row >= row)) (PreH28 : (row >= (last_row - 1 ))) (PreH29 : (first_column >= column)) (PreH30 : (column >= (last_column - 1 ))) (PreH31 : (0 <= row_minimum)) (PreH32 : (row_minimum <= 1000000000)) (PreH33 : ((-1) <= column_maximum)) (PreH34 : (column_maximum < 1000000000)) (PreH35 : (column <> first_column)) (PreH36 : (((@Znth Z) (column) (ys) (0)) <= row_minimum)) (PreH37 : (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum )),
  ~((LessPath xs ys first_row first_column (-1) last_row last_column ))
.

Definition scan_less_path_return_wit_17 :=
(
forall (xs: (@list Z)) (ys: (@list Z)) (smaller: Z) (larger: Z) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (column_maximum: Z)  (PreH1 : ((Znth row xs 0) >= column_maximum)) (PreH2 : ((Znth row xs 0) >= row_minimum)) (PreH3 : (row <> (last_row + step ))) (PreH4 : (1 <= smaller_length)) (PreH5 : (smaller_length <= 500000)) (PreH6 : (1 <= larger_length)) (PreH7 : (larger_length <= 500000)) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH9 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH10 : (0 <= first_row)) (PreH11 : (first_row < smaller_length)) (PreH12 : (0 <= last_row)) (PreH13 : (last_row < smaller_length)) (PreH14 : (0 <= first_column)) (PreH15 : (first_column < larger_length)) (PreH16 : (0 <= last_column)) (PreH17 : (last_column < larger_length)) (PreH18 : ((step * step ) = 1)) (PreH19 : (0 <= (step * (last_row - first_row ) ))) (PreH20 : (0 <= (step * (last_column - first_column ) ))) (PreH21 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH22 : ((-1) <= row)) (PreH23 : (row <= smaller_length)) (PreH24 : ((-1) <= column)) (PreH25 : (column <= larger_length)) (PreH26 : (step = (-1))) (PreH27 : (first_row >= row)) (PreH28 : (row >= (last_row - 1 ))) (PreH29 : (first_column >= column)) (PreH30 : (column >= (last_column - 1 ))) (PreH31 : (0 <= row_minimum)) (PreH32 : (row_minimum <= 1000000000)) (PreH33 : ((-1) <= column_maximum)) (PreH34 : (column_maximum < 1000000000)) (PreH35 : (column <> first_column)) (PreH36 : (column = (last_column + step ))) (PreH37 : (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum )),
  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
|--
  “ (0 = 0) ”
  &&  “ ~((LessPath xs ys first_row first_column step last_row last_column )) ”
  &&  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
) \/
(
forall (xs: (@list Z)) (ys: (@list Z)) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (column_maximum: Z)  (PreH1 : ((Znth row xs 0) >= column_maximum)) (PreH2 : ((Znth row xs 0) >= row_minimum)) (PreH3 : (row <> (last_row + step ))) (PreH4 : (1 <= smaller_length)) (PreH5 : (smaller_length <= 500000)) (PreH6 : (1 <= larger_length)) (PreH7 : (larger_length <= 500000)) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH9 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH10 : (0 <= first_row)) (PreH11 : (first_row < smaller_length)) (PreH12 : (0 <= last_row)) (PreH13 : (last_row < smaller_length)) (PreH14 : (0 <= first_column)) (PreH15 : (first_column < larger_length)) (PreH16 : (0 <= last_column)) (PreH17 : (last_column < larger_length)) (PreH18 : ((step * step ) = 1)) (PreH19 : (0 <= (step * (last_row - first_row ) ))) (PreH20 : (0 <= (step * (last_column - first_column ) ))) (PreH21 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH22 : ((-1) <= row)) (PreH23 : (row <= smaller_length)) (PreH24 : ((-1) <= column)) (PreH25 : (column <= larger_length)) (PreH26 : (step = (-1))) (PreH27 : (first_row >= row)) (PreH28 : (row >= (last_row - 1 ))) (PreH29 : (first_column >= column)) (PreH30 : (column >= (last_column - 1 ))) (PreH31 : (0 <= row_minimum)) (PreH32 : (row_minimum <= 1000000000)) (PreH33 : ((-1) <= column_maximum)) (PreH34 : (column_maximum < 1000000000)) (PreH35 : (column <> first_column)) (PreH36 : (column = (last_column + step ))) (PreH37 : (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum )),
  TT && emp 
|--
  “ ~((LessPath xs ys first_row first_column (-1) last_row last_column )) ”
  &&  emp
).

Definition scan_less_path_return_wit_17_split_goal_1 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (column_maximum: Z)  (PreH1 : ((Znth row xs 0) >= column_maximum)) (PreH2 : ((Znth row xs 0) >= row_minimum)) (PreH3 : (row <> (last_row + step ))) (PreH4 : (1 <= smaller_length)) (PreH5 : (smaller_length <= 500000)) (PreH6 : (1 <= larger_length)) (PreH7 : (larger_length <= 500000)) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH9 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH10 : (0 <= first_row)) (PreH11 : (first_row < smaller_length)) (PreH12 : (0 <= last_row)) (PreH13 : (last_row < smaller_length)) (PreH14 : (0 <= first_column)) (PreH15 : (first_column < larger_length)) (PreH16 : (0 <= last_column)) (PreH17 : (last_column < larger_length)) (PreH18 : ((step * step ) = 1)) (PreH19 : (0 <= (step * (last_row - first_row ) ))) (PreH20 : (0 <= (step * (last_column - first_column ) ))) (PreH21 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH22 : ((-1) <= row)) (PreH23 : (row <= smaller_length)) (PreH24 : ((-1) <= column)) (PreH25 : (column <= larger_length)) (PreH26 : (step = (-1))) (PreH27 : (first_row >= row)) (PreH28 : (row >= (last_row - 1 ))) (PreH29 : (first_column >= column)) (PreH30 : (column >= (last_column - 1 ))) (PreH31 : (0 <= row_minimum)) (PreH32 : (row_minimum <= 1000000000)) (PreH33 : ((-1) <= column_maximum)) (PreH34 : (column_maximum < 1000000000)) (PreH35 : (column <> first_column)) (PreH36 : (column = (last_column + step ))) (PreH37 : (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum )),
  ~((LessPath xs ys first_row first_column (-1) last_row last_column ))
.

Definition scan_less_path_return_wit_18 :=
(
forall (xs: (@list Z)) (ys: (@list Z)) (smaller: Z) (larger: Z) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (column_maximum: Z)  (PreH1 : ((Znth row xs 0) >= column_maximum)) (PreH2 : ((Znth row xs 0) >= row_minimum)) (PreH3 : (row <> (last_row + step ))) (PreH4 : (1 <= smaller_length)) (PreH5 : (smaller_length <= 500000)) (PreH6 : (1 <= larger_length)) (PreH7 : (larger_length <= 500000)) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH9 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH10 : (0 <= first_row)) (PreH11 : (first_row < smaller_length)) (PreH12 : (0 <= last_row)) (PreH13 : (last_row < smaller_length)) (PreH14 : (0 <= first_column)) (PreH15 : (first_column < larger_length)) (PreH16 : (0 <= last_column)) (PreH17 : (last_column < larger_length)) (PreH18 : ((step * step ) = 1)) (PreH19 : (0 <= (step * (last_row - first_row ) ))) (PreH20 : (0 <= (step * (last_column - first_column ) ))) (PreH21 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH22 : ((-1) <= row)) (PreH23 : (row <= smaller_length)) (PreH24 : ((-1) <= column)) (PreH25 : (column <= larger_length)) (PreH26 : (step = 1)) (PreH27 : (first_row <= row)) (PreH28 : (row <= (last_row + 1 ))) (PreH29 : (first_column <= column)) (PreH30 : (column <= (last_column + 1 ))) (PreH31 : (0 <= row_minimum)) (PreH32 : (row_minimum <= 1000000000)) (PreH33 : ((-1) <= column_maximum)) (PreH34 : (column_maximum < 1000000000)) (PreH35 : (row = first_row)) (PreH36 : (((@Znth Z) (column) (ys) (0)) <= row_minimum)) (PreH37 : (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum )),
  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
|--
  “ (0 = 0) ”
  &&  “ ~((LessPath xs ys first_row first_column step last_row last_column )) ”
  &&  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
) \/
(
forall (xs: (@list Z)) (ys: (@list Z)) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (column_maximum: Z)  (PreH1 : ((Znth row xs 0) >= column_maximum)) (PreH2 : ((Znth row xs 0) >= row_minimum)) (PreH3 : (row <> (last_row + step ))) (PreH4 : (1 <= smaller_length)) (PreH5 : (smaller_length <= 500000)) (PreH6 : (1 <= larger_length)) (PreH7 : (larger_length <= 500000)) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH9 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH10 : (0 <= first_row)) (PreH11 : (first_row < smaller_length)) (PreH12 : (0 <= last_row)) (PreH13 : (last_row < smaller_length)) (PreH14 : (0 <= first_column)) (PreH15 : (first_column < larger_length)) (PreH16 : (0 <= last_column)) (PreH17 : (last_column < larger_length)) (PreH18 : ((step * step ) = 1)) (PreH19 : (0 <= (step * (last_row - first_row ) ))) (PreH20 : (0 <= (step * (last_column - first_column ) ))) (PreH21 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH22 : ((-1) <= row)) (PreH23 : (row <= smaller_length)) (PreH24 : ((-1) <= column)) (PreH25 : (column <= larger_length)) (PreH26 : (step = 1)) (PreH27 : (first_row <= row)) (PreH28 : (row <= (last_row + 1 ))) (PreH29 : (first_column <= column)) (PreH30 : (column <= (last_column + 1 ))) (PreH31 : (0 <= row_minimum)) (PreH32 : (row_minimum <= 1000000000)) (PreH33 : ((-1) <= column_maximum)) (PreH34 : (column_maximum < 1000000000)) (PreH35 : (row = first_row)) (PreH36 : (((@Znth Z) (column) (ys) (0)) <= row_minimum)) (PreH37 : (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum )),
  TT && emp 
|--
  “ ~((LessPath xs ys first_row first_column 1 last_row last_column )) ”
  &&  emp
).

Definition scan_less_path_return_wit_18_split_goal_1 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (column_maximum: Z)  (PreH1 : ((Znth row xs 0) >= column_maximum)) (PreH2 : ((Znth row xs 0) >= row_minimum)) (PreH3 : (row <> (last_row + step ))) (PreH4 : (1 <= smaller_length)) (PreH5 : (smaller_length <= 500000)) (PreH6 : (1 <= larger_length)) (PreH7 : (larger_length <= 500000)) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH9 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH10 : (0 <= first_row)) (PreH11 : (first_row < smaller_length)) (PreH12 : (0 <= last_row)) (PreH13 : (last_row < smaller_length)) (PreH14 : (0 <= first_column)) (PreH15 : (first_column < larger_length)) (PreH16 : (0 <= last_column)) (PreH17 : (last_column < larger_length)) (PreH18 : ((step * step ) = 1)) (PreH19 : (0 <= (step * (last_row - first_row ) ))) (PreH20 : (0 <= (step * (last_column - first_column ) ))) (PreH21 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH22 : ((-1) <= row)) (PreH23 : (row <= smaller_length)) (PreH24 : ((-1) <= column)) (PreH25 : (column <= larger_length)) (PreH26 : (step = 1)) (PreH27 : (first_row <= row)) (PreH28 : (row <= (last_row + 1 ))) (PreH29 : (first_column <= column)) (PreH30 : (column <= (last_column + 1 ))) (PreH31 : (0 <= row_minimum)) (PreH32 : (row_minimum <= 1000000000)) (PreH33 : ((-1) <= column_maximum)) (PreH34 : (column_maximum < 1000000000)) (PreH35 : (row = first_row)) (PreH36 : (((@Znth Z) (column) (ys) (0)) <= row_minimum)) (PreH37 : (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum )),
  ~((LessPath xs ys first_row first_column 1 last_row last_column ))
.

Definition scan_less_path_return_wit_19 :=
(
forall (xs: (@list Z)) (ys: (@list Z)) (smaller: Z) (larger: Z) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (column_maximum: Z)  (PreH1 : ((Znth row xs 0) >= column_maximum)) (PreH2 : ((Znth row xs 0) >= row_minimum)) (PreH3 : (row <> (last_row + step ))) (PreH4 : (1 <= smaller_length)) (PreH5 : (smaller_length <= 500000)) (PreH6 : (1 <= larger_length)) (PreH7 : (larger_length <= 500000)) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH9 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH10 : (0 <= first_row)) (PreH11 : (first_row < smaller_length)) (PreH12 : (0 <= last_row)) (PreH13 : (last_row < smaller_length)) (PreH14 : (0 <= first_column)) (PreH15 : (first_column < larger_length)) (PreH16 : (0 <= last_column)) (PreH17 : (last_column < larger_length)) (PreH18 : ((step * step ) = 1)) (PreH19 : (0 <= (step * (last_row - first_row ) ))) (PreH20 : (0 <= (step * (last_column - first_column ) ))) (PreH21 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH22 : ((-1) <= row)) (PreH23 : (row <= smaller_length)) (PreH24 : ((-1) <= column)) (PreH25 : (column <= larger_length)) (PreH26 : (step = 1)) (PreH27 : (first_row <= row)) (PreH28 : (row <= (last_row + 1 ))) (PreH29 : (first_column <= column)) (PreH30 : (column <= (last_column + 1 ))) (PreH31 : (0 <= row_minimum)) (PreH32 : (row_minimum <= 1000000000)) (PreH33 : ((-1) <= column_maximum)) (PreH34 : (column_maximum < 1000000000)) (PreH35 : (row = first_row)) (PreH36 : (column = (last_column + step ))) (PreH37 : (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum )),
  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
|--
  “ (0 = 0) ”
  &&  “ ~((LessPath xs ys first_row first_column step last_row last_column )) ”
  &&  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
) \/
(
forall (xs: (@list Z)) (ys: (@list Z)) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (column_maximum: Z)  (PreH1 : ((Znth row xs 0) >= column_maximum)) (PreH2 : ((Znth row xs 0) >= row_minimum)) (PreH3 : (row <> (last_row + step ))) (PreH4 : (1 <= smaller_length)) (PreH5 : (smaller_length <= 500000)) (PreH6 : (1 <= larger_length)) (PreH7 : (larger_length <= 500000)) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH9 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH10 : (0 <= first_row)) (PreH11 : (first_row < smaller_length)) (PreH12 : (0 <= last_row)) (PreH13 : (last_row < smaller_length)) (PreH14 : (0 <= first_column)) (PreH15 : (first_column < larger_length)) (PreH16 : (0 <= last_column)) (PreH17 : (last_column < larger_length)) (PreH18 : ((step * step ) = 1)) (PreH19 : (0 <= (step * (last_row - first_row ) ))) (PreH20 : (0 <= (step * (last_column - first_column ) ))) (PreH21 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH22 : ((-1) <= row)) (PreH23 : (row <= smaller_length)) (PreH24 : ((-1) <= column)) (PreH25 : (column <= larger_length)) (PreH26 : (step = 1)) (PreH27 : (first_row <= row)) (PreH28 : (row <= (last_row + 1 ))) (PreH29 : (first_column <= column)) (PreH30 : (column <= (last_column + 1 ))) (PreH31 : (0 <= row_minimum)) (PreH32 : (row_minimum <= 1000000000)) (PreH33 : ((-1) <= column_maximum)) (PreH34 : (column_maximum < 1000000000)) (PreH35 : (row = first_row)) (PreH36 : (column = (last_column + step ))) (PreH37 : (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum )),
  TT && emp 
|--
  “ ~((LessPath xs ys first_row first_column 1 last_row last_column )) ”
  &&  emp
).

Definition scan_less_path_return_wit_19_split_goal_1 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (column_maximum: Z)  (PreH1 : ((Znth row xs 0) >= column_maximum)) (PreH2 : ((Znth row xs 0) >= row_minimum)) (PreH3 : (row <> (last_row + step ))) (PreH4 : (1 <= smaller_length)) (PreH5 : (smaller_length <= 500000)) (PreH6 : (1 <= larger_length)) (PreH7 : (larger_length <= 500000)) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH9 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH10 : (0 <= first_row)) (PreH11 : (first_row < smaller_length)) (PreH12 : (0 <= last_row)) (PreH13 : (last_row < smaller_length)) (PreH14 : (0 <= first_column)) (PreH15 : (first_column < larger_length)) (PreH16 : (0 <= last_column)) (PreH17 : (last_column < larger_length)) (PreH18 : ((step * step ) = 1)) (PreH19 : (0 <= (step * (last_row - first_row ) ))) (PreH20 : (0 <= (step * (last_column - first_column ) ))) (PreH21 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH22 : ((-1) <= row)) (PreH23 : (row <= smaller_length)) (PreH24 : ((-1) <= column)) (PreH25 : (column <= larger_length)) (PreH26 : (step = 1)) (PreH27 : (first_row <= row)) (PreH28 : (row <= (last_row + 1 ))) (PreH29 : (first_column <= column)) (PreH30 : (column <= (last_column + 1 ))) (PreH31 : (0 <= row_minimum)) (PreH32 : (row_minimum <= 1000000000)) (PreH33 : ((-1) <= column_maximum)) (PreH34 : (column_maximum < 1000000000)) (PreH35 : (row = first_row)) (PreH36 : (column = (last_column + step ))) (PreH37 : (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum )),
  ~((LessPath xs ys first_row first_column 1 last_row last_column ))
.

Definition scan_less_path_return_wit_20 :=
(
forall (xs: (@list Z)) (ys: (@list Z)) (smaller: Z) (larger: Z) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (column_maximum: Z)  (PreH1 : ((Znth row xs 0) >= column_maximum)) (PreH2 : ((Znth row xs 0) >= row_minimum)) (PreH3 : (row <> (last_row + step ))) (PreH4 : (1 <= smaller_length)) (PreH5 : (smaller_length <= 500000)) (PreH6 : (1 <= larger_length)) (PreH7 : (larger_length <= 500000)) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH9 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH10 : (0 <= first_row)) (PreH11 : (first_row < smaller_length)) (PreH12 : (0 <= last_row)) (PreH13 : (last_row < smaller_length)) (PreH14 : (0 <= first_column)) (PreH15 : (first_column < larger_length)) (PreH16 : (0 <= last_column)) (PreH17 : (last_column < larger_length)) (PreH18 : ((step * step ) = 1)) (PreH19 : (0 <= (step * (last_row - first_row ) ))) (PreH20 : (0 <= (step * (last_column - first_column ) ))) (PreH21 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH22 : ((-1) <= row)) (PreH23 : (row <= smaller_length)) (PreH24 : ((-1) <= column)) (PreH25 : (column <= larger_length)) (PreH26 : (step = 1)) (PreH27 : (first_row <= row)) (PreH28 : (row <= (last_row + 1 ))) (PreH29 : (first_column <= column)) (PreH30 : (column <= (last_column + 1 ))) (PreH31 : (0 <= row_minimum)) (PreH32 : (row_minimum <= 1000000000)) (PreH33 : ((-1) <= column_maximum)) (PreH34 : (column_maximum < 1000000000)) (PreH35 : (column <> first_column)) (PreH36 : (((@Znth Z) (column) (ys) (0)) <= row_minimum)) (PreH37 : (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum )),
  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
|--
  “ (0 = 0) ”
  &&  “ ~((LessPath xs ys first_row first_column step last_row last_column )) ”
  &&  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
) \/
(
forall (xs: (@list Z)) (ys: (@list Z)) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (column_maximum: Z)  (PreH1 : ((Znth row xs 0) >= column_maximum)) (PreH2 : ((Znth row xs 0) >= row_minimum)) (PreH3 : (row <> (last_row + step ))) (PreH4 : (1 <= smaller_length)) (PreH5 : (smaller_length <= 500000)) (PreH6 : (1 <= larger_length)) (PreH7 : (larger_length <= 500000)) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH9 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH10 : (0 <= first_row)) (PreH11 : (first_row < smaller_length)) (PreH12 : (0 <= last_row)) (PreH13 : (last_row < smaller_length)) (PreH14 : (0 <= first_column)) (PreH15 : (first_column < larger_length)) (PreH16 : (0 <= last_column)) (PreH17 : (last_column < larger_length)) (PreH18 : ((step * step ) = 1)) (PreH19 : (0 <= (step * (last_row - first_row ) ))) (PreH20 : (0 <= (step * (last_column - first_column ) ))) (PreH21 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH22 : ((-1) <= row)) (PreH23 : (row <= smaller_length)) (PreH24 : ((-1) <= column)) (PreH25 : (column <= larger_length)) (PreH26 : (step = 1)) (PreH27 : (first_row <= row)) (PreH28 : (row <= (last_row + 1 ))) (PreH29 : (first_column <= column)) (PreH30 : (column <= (last_column + 1 ))) (PreH31 : (0 <= row_minimum)) (PreH32 : (row_minimum <= 1000000000)) (PreH33 : ((-1) <= column_maximum)) (PreH34 : (column_maximum < 1000000000)) (PreH35 : (column <> first_column)) (PreH36 : (((@Znth Z) (column) (ys) (0)) <= row_minimum)) (PreH37 : (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum )),
  TT && emp 
|--
  “ ~((LessPath xs ys first_row first_column 1 last_row last_column )) ”
  &&  emp
).

Definition scan_less_path_return_wit_20_split_goal_1 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (column_maximum: Z)  (PreH1 : ((Znth row xs 0) >= column_maximum)) (PreH2 : ((Znth row xs 0) >= row_minimum)) (PreH3 : (row <> (last_row + step ))) (PreH4 : (1 <= smaller_length)) (PreH5 : (smaller_length <= 500000)) (PreH6 : (1 <= larger_length)) (PreH7 : (larger_length <= 500000)) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH9 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH10 : (0 <= first_row)) (PreH11 : (first_row < smaller_length)) (PreH12 : (0 <= last_row)) (PreH13 : (last_row < smaller_length)) (PreH14 : (0 <= first_column)) (PreH15 : (first_column < larger_length)) (PreH16 : (0 <= last_column)) (PreH17 : (last_column < larger_length)) (PreH18 : ((step * step ) = 1)) (PreH19 : (0 <= (step * (last_row - first_row ) ))) (PreH20 : (0 <= (step * (last_column - first_column ) ))) (PreH21 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH22 : ((-1) <= row)) (PreH23 : (row <= smaller_length)) (PreH24 : ((-1) <= column)) (PreH25 : (column <= larger_length)) (PreH26 : (step = 1)) (PreH27 : (first_row <= row)) (PreH28 : (row <= (last_row + 1 ))) (PreH29 : (first_column <= column)) (PreH30 : (column <= (last_column + 1 ))) (PreH31 : (0 <= row_minimum)) (PreH32 : (row_minimum <= 1000000000)) (PreH33 : ((-1) <= column_maximum)) (PreH34 : (column_maximum < 1000000000)) (PreH35 : (column <> first_column)) (PreH36 : (((@Znth Z) (column) (ys) (0)) <= row_minimum)) (PreH37 : (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum )),
  ~((LessPath xs ys first_row first_column 1 last_row last_column ))
.

Definition scan_less_path_return_wit_21 :=
(
forall (xs: (@list Z)) (ys: (@list Z)) (smaller: Z) (larger: Z) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (column_maximum: Z)  (PreH1 : ((Znth row xs 0) >= column_maximum)) (PreH2 : ((Znth row xs 0) >= row_minimum)) (PreH3 : (row <> (last_row + step ))) (PreH4 : (1 <= smaller_length)) (PreH5 : (smaller_length <= 500000)) (PreH6 : (1 <= larger_length)) (PreH7 : (larger_length <= 500000)) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH9 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH10 : (0 <= first_row)) (PreH11 : (first_row < smaller_length)) (PreH12 : (0 <= last_row)) (PreH13 : (last_row < smaller_length)) (PreH14 : (0 <= first_column)) (PreH15 : (first_column < larger_length)) (PreH16 : (0 <= last_column)) (PreH17 : (last_column < larger_length)) (PreH18 : ((step * step ) = 1)) (PreH19 : (0 <= (step * (last_row - first_row ) ))) (PreH20 : (0 <= (step * (last_column - first_column ) ))) (PreH21 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH22 : ((-1) <= row)) (PreH23 : (row <= smaller_length)) (PreH24 : ((-1) <= column)) (PreH25 : (column <= larger_length)) (PreH26 : (step = 1)) (PreH27 : (first_row <= row)) (PreH28 : (row <= (last_row + 1 ))) (PreH29 : (first_column <= column)) (PreH30 : (column <= (last_column + 1 ))) (PreH31 : (0 <= row_minimum)) (PreH32 : (row_minimum <= 1000000000)) (PreH33 : ((-1) <= column_maximum)) (PreH34 : (column_maximum < 1000000000)) (PreH35 : (column <> first_column)) (PreH36 : (column = (last_column + step ))) (PreH37 : (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum )),
  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
|--
  “ (0 = 0) ”
  &&  “ ~((LessPath xs ys first_row first_column step last_row last_column )) ”
  &&  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
) \/
(
forall (xs: (@list Z)) (ys: (@list Z)) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (column_maximum: Z)  (PreH1 : ((Znth row xs 0) >= column_maximum)) (PreH2 : ((Znth row xs 0) >= row_minimum)) (PreH3 : (row <> (last_row + step ))) (PreH4 : (1 <= smaller_length)) (PreH5 : (smaller_length <= 500000)) (PreH6 : (1 <= larger_length)) (PreH7 : (larger_length <= 500000)) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH9 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH10 : (0 <= first_row)) (PreH11 : (first_row < smaller_length)) (PreH12 : (0 <= last_row)) (PreH13 : (last_row < smaller_length)) (PreH14 : (0 <= first_column)) (PreH15 : (first_column < larger_length)) (PreH16 : (0 <= last_column)) (PreH17 : (last_column < larger_length)) (PreH18 : ((step * step ) = 1)) (PreH19 : (0 <= (step * (last_row - first_row ) ))) (PreH20 : (0 <= (step * (last_column - first_column ) ))) (PreH21 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH22 : ((-1) <= row)) (PreH23 : (row <= smaller_length)) (PreH24 : ((-1) <= column)) (PreH25 : (column <= larger_length)) (PreH26 : (step = 1)) (PreH27 : (first_row <= row)) (PreH28 : (row <= (last_row + 1 ))) (PreH29 : (first_column <= column)) (PreH30 : (column <= (last_column + 1 ))) (PreH31 : (0 <= row_minimum)) (PreH32 : (row_minimum <= 1000000000)) (PreH33 : ((-1) <= column_maximum)) (PreH34 : (column_maximum < 1000000000)) (PreH35 : (column <> first_column)) (PreH36 : (column = (last_column + step ))) (PreH37 : (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum )),
  TT && emp 
|--
  “ ~((LessPath xs ys first_row first_column 1 last_row last_column )) ”
  &&  emp
).

Definition scan_less_path_return_wit_21_split_goal_1 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (column_maximum: Z)  (PreH1 : ((Znth row xs 0) >= column_maximum)) (PreH2 : ((Znth row xs 0) >= row_minimum)) (PreH3 : (row <> (last_row + step ))) (PreH4 : (1 <= smaller_length)) (PreH5 : (smaller_length <= 500000)) (PreH6 : (1 <= larger_length)) (PreH7 : (larger_length <= 500000)) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH9 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH10 : (0 <= first_row)) (PreH11 : (first_row < smaller_length)) (PreH12 : (0 <= last_row)) (PreH13 : (last_row < smaller_length)) (PreH14 : (0 <= first_column)) (PreH15 : (first_column < larger_length)) (PreH16 : (0 <= last_column)) (PreH17 : (last_column < larger_length)) (PreH18 : ((step * step ) = 1)) (PreH19 : (0 <= (step * (last_row - first_row ) ))) (PreH20 : (0 <= (step * (last_column - first_column ) ))) (PreH21 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH22 : ((-1) <= row)) (PreH23 : (row <= smaller_length)) (PreH24 : ((-1) <= column)) (PreH25 : (column <= larger_length)) (PreH26 : (step = 1)) (PreH27 : (first_row <= row)) (PreH28 : (row <= (last_row + 1 ))) (PreH29 : (first_column <= column)) (PreH30 : (column <= (last_column + 1 ))) (PreH31 : (0 <= row_minimum)) (PreH32 : (row_minimum <= 1000000000)) (PreH33 : ((-1) <= column_maximum)) (PreH34 : (column_maximum < 1000000000)) (PreH35 : (column <> first_column)) (PreH36 : (column = (last_column + step ))) (PreH37 : (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum )),
  ~((LessPath xs ys first_row first_column 1 last_row last_column ))
.

Definition scan_less_path_partial_solve_wit_1 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller: Z) (larger: Z) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (column_maximum: Z)  (PreH1 : (row <> (last_row + step ))) (PreH2 : (1 <= smaller_length)) (PreH3 : (smaller_length <= 500000)) (PreH4 : (1 <= larger_length)) (PreH5 : (larger_length <= 500000)) (PreH6 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH7 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH8 : (0 <= first_row)) (PreH9 : (first_row < smaller_length)) (PreH10 : (0 <= last_row)) (PreH11 : (last_row < smaller_length)) (PreH12 : (0 <= first_column)) (PreH13 : (first_column < larger_length)) (PreH14 : (0 <= last_column)) (PreH15 : (last_column < larger_length)) (PreH16 : ((step * step ) = 1)) (PreH17 : (0 <= (step * (last_row - first_row ) ))) (PreH18 : (0 <= (step * (last_column - first_column ) ))) (PreH19 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH20 : ((-1) <= row)) (PreH21 : (row <= smaller_length)) (PreH22 : ((-1) <= column)) (PreH23 : (column <= larger_length)) (PreH24 : (step = (-1))) (PreH25 : (first_row >= row)) (PreH26 : (row >= (last_row - 1 ))) (PreH27 : (first_column >= column)) (PreH28 : (column >= (last_column - 1 ))) (PreH29 : (0 <= row_minimum)) (PreH30 : (row_minimum <= 1000000000)) (PreH31 : ((-1) <= column_maximum)) (PreH32 : (column_maximum < 1000000000)) (PreH33 : (row = first_row)) (PreH34 : (((@Znth Z) (column) (ys) (0)) <= row_minimum)) (PreH35 : (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum )),
  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
|--
  “ (row <> (last_row + step )) ”
  &&  “ (1 <= smaller_length) ”
  &&  “ (smaller_length <= 500000) ”
  &&  “ (1 <= larger_length) ”
  &&  “ (larger_length <= 500000) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000))) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000))) ”
  &&  “ (0 <= first_row) ”
  &&  “ (first_row < smaller_length) ”
  &&  “ (0 <= last_row) ”
  &&  “ (last_row < smaller_length) ”
  &&  “ (0 <= first_column) ”
  &&  “ (first_column < larger_length) ”
  &&  “ (0 <= last_column) ”
  &&  “ (last_column < larger_length) ”
  &&  “ ((step * step ) = 1) ”
  &&  “ (0 <= (step * (last_row - first_row ) )) ”
  &&  “ (0 <= (step * (last_column - first_column ) )) ”
  &&  “ (DirectedExtremum xs smaller_length (-1) last_row ) ”
  &&  “ ((-1) <= row) ”
  &&  “ (row <= smaller_length) ”
  &&  “ ((-1) <= column) ”
  &&  “ (column <= larger_length) ”
  &&  “ (step = (-1)) ”
  &&  “ (first_row >= row) ”
  &&  “ (row >= (last_row - 1 )) ”
  &&  “ (first_column >= column) ”
  &&  “ (column >= (last_column - 1 )) ”
  &&  “ (0 <= row_minimum) ”
  &&  “ (row_minimum <= 1000000000) ”
  &&  “ ((-1) <= column_maximum) ”
  &&  “ (column_maximum < 1000000000) ”
  &&  “ (row = first_row) ”
  &&  “ (((@Znth Z) (column) (ys) (0)) <= row_minimum) ”
  &&  “ (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum ) ”
  &&  (((smaller + (row * sizeof(INT)))) # Int  |-> (Znth row xs 0))
  **  (IntArray.missing_i smaller row 0 smaller_length xs )
  **  (IntArray.full larger larger_length ys )
.

Definition scan_less_path_partial_solve_wit_2 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller: Z) (larger: Z) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (column_maximum: Z)  (PreH1 : (row <> (last_row + step ))) (PreH2 : (1 <= smaller_length)) (PreH3 : (smaller_length <= 500000)) (PreH4 : (1 <= larger_length)) (PreH5 : (larger_length <= 500000)) (PreH6 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH7 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH8 : (0 <= first_row)) (PreH9 : (first_row < smaller_length)) (PreH10 : (0 <= last_row)) (PreH11 : (last_row < smaller_length)) (PreH12 : (0 <= first_column)) (PreH13 : (first_column < larger_length)) (PreH14 : (0 <= last_column)) (PreH15 : (last_column < larger_length)) (PreH16 : ((step * step ) = 1)) (PreH17 : (0 <= (step * (last_row - first_row ) ))) (PreH18 : (0 <= (step * (last_column - first_column ) ))) (PreH19 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH20 : ((-1) <= row)) (PreH21 : (row <= smaller_length)) (PreH22 : ((-1) <= column)) (PreH23 : (column <= larger_length)) (PreH24 : (step = (-1))) (PreH25 : (first_row >= row)) (PreH26 : (row >= (last_row - 1 ))) (PreH27 : (first_column >= column)) (PreH28 : (column >= (last_column - 1 ))) (PreH29 : (0 <= row_minimum)) (PreH30 : (row_minimum <= 1000000000)) (PreH31 : ((-1) <= column_maximum)) (PreH32 : (column_maximum < 1000000000)) (PreH33 : (row = first_row)) (PreH34 : (column = (last_column + step ))) (PreH35 : (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum )),
  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
|--
  “ (row <> (last_row + step )) ”
  &&  “ (1 <= smaller_length) ”
  &&  “ (smaller_length <= 500000) ”
  &&  “ (1 <= larger_length) ”
  &&  “ (larger_length <= 500000) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000))) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000))) ”
  &&  “ (0 <= first_row) ”
  &&  “ (first_row < smaller_length) ”
  &&  “ (0 <= last_row) ”
  &&  “ (last_row < smaller_length) ”
  &&  “ (0 <= first_column) ”
  &&  “ (first_column < larger_length) ”
  &&  “ (0 <= last_column) ”
  &&  “ (last_column < larger_length) ”
  &&  “ ((step * step ) = 1) ”
  &&  “ (0 <= (step * (last_row - first_row ) )) ”
  &&  “ (0 <= (step * (last_column - first_column ) )) ”
  &&  “ (DirectedExtremum xs smaller_length (-1) last_row ) ”
  &&  “ ((-1) <= row) ”
  &&  “ (row <= smaller_length) ”
  &&  “ ((-1) <= column) ”
  &&  “ (column <= larger_length) ”
  &&  “ (step = (-1)) ”
  &&  “ (first_row >= row) ”
  &&  “ (row >= (last_row - 1 )) ”
  &&  “ (first_column >= column) ”
  &&  “ (column >= (last_column - 1 )) ”
  &&  “ (0 <= row_minimum) ”
  &&  “ (row_minimum <= 1000000000) ”
  &&  “ ((-1) <= column_maximum) ”
  &&  “ (column_maximum < 1000000000) ”
  &&  “ (row = first_row) ”
  &&  “ (column = (last_column + step )) ”
  &&  “ (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum ) ”
  &&  (((smaller + (row * sizeof(INT)))) # Int  |-> (Znth row xs 0))
  **  (IntArray.missing_i smaller row 0 smaller_length xs )
  **  (IntArray.full larger larger_length ys )
.

Definition scan_less_path_partial_solve_wit_3 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller: Z) (larger: Z) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (column_maximum: Z)  (PreH1 : (row <> (last_row + step ))) (PreH2 : (1 <= smaller_length)) (PreH3 : (smaller_length <= 500000)) (PreH4 : (1 <= larger_length)) (PreH5 : (larger_length <= 500000)) (PreH6 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH7 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH8 : (0 <= first_row)) (PreH9 : (first_row < smaller_length)) (PreH10 : (0 <= last_row)) (PreH11 : (last_row < smaller_length)) (PreH12 : (0 <= first_column)) (PreH13 : (first_column < larger_length)) (PreH14 : (0 <= last_column)) (PreH15 : (last_column < larger_length)) (PreH16 : ((step * step ) = 1)) (PreH17 : (0 <= (step * (last_row - first_row ) ))) (PreH18 : (0 <= (step * (last_column - first_column ) ))) (PreH19 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH20 : ((-1) <= row)) (PreH21 : (row <= smaller_length)) (PreH22 : ((-1) <= column)) (PreH23 : (column <= larger_length)) (PreH24 : (step = (-1))) (PreH25 : (first_row >= row)) (PreH26 : (row >= (last_row - 1 ))) (PreH27 : (first_column >= column)) (PreH28 : (column >= (last_column - 1 ))) (PreH29 : (0 <= row_minimum)) (PreH30 : (row_minimum <= 1000000000)) (PreH31 : ((-1) <= column_maximum)) (PreH32 : (column_maximum < 1000000000)) (PreH33 : (column <> first_column)) (PreH34 : (((@Znth Z) (column) (ys) (0)) <= row_minimum)) (PreH35 : (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum )),
  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
|--
  “ (row <> (last_row + step )) ”
  &&  “ (1 <= smaller_length) ”
  &&  “ (smaller_length <= 500000) ”
  &&  “ (1 <= larger_length) ”
  &&  “ (larger_length <= 500000) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000))) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000))) ”
  &&  “ (0 <= first_row) ”
  &&  “ (first_row < smaller_length) ”
  &&  “ (0 <= last_row) ”
  &&  “ (last_row < smaller_length) ”
  &&  “ (0 <= first_column) ”
  &&  “ (first_column < larger_length) ”
  &&  “ (0 <= last_column) ”
  &&  “ (last_column < larger_length) ”
  &&  “ ((step * step ) = 1) ”
  &&  “ (0 <= (step * (last_row - first_row ) )) ”
  &&  “ (0 <= (step * (last_column - first_column ) )) ”
  &&  “ (DirectedExtremum xs smaller_length (-1) last_row ) ”
  &&  “ ((-1) <= row) ”
  &&  “ (row <= smaller_length) ”
  &&  “ ((-1) <= column) ”
  &&  “ (column <= larger_length) ”
  &&  “ (step = (-1)) ”
  &&  “ (first_row >= row) ”
  &&  “ (row >= (last_row - 1 )) ”
  &&  “ (first_column >= column) ”
  &&  “ (column >= (last_column - 1 )) ”
  &&  “ (0 <= row_minimum) ”
  &&  “ (row_minimum <= 1000000000) ”
  &&  “ ((-1) <= column_maximum) ”
  &&  “ (column_maximum < 1000000000) ”
  &&  “ (column <> first_column) ”
  &&  “ (((@Znth Z) (column) (ys) (0)) <= row_minimum) ”
  &&  “ (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum ) ”
  &&  (((smaller + (row * sizeof(INT)))) # Int  |-> (Znth row xs 0))
  **  (IntArray.missing_i smaller row 0 smaller_length xs )
  **  (IntArray.full larger larger_length ys )
.

Definition scan_less_path_partial_solve_wit_4 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller: Z) (larger: Z) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (column_maximum: Z)  (PreH1 : (row <> (last_row + step ))) (PreH2 : (1 <= smaller_length)) (PreH3 : (smaller_length <= 500000)) (PreH4 : (1 <= larger_length)) (PreH5 : (larger_length <= 500000)) (PreH6 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH7 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH8 : (0 <= first_row)) (PreH9 : (first_row < smaller_length)) (PreH10 : (0 <= last_row)) (PreH11 : (last_row < smaller_length)) (PreH12 : (0 <= first_column)) (PreH13 : (first_column < larger_length)) (PreH14 : (0 <= last_column)) (PreH15 : (last_column < larger_length)) (PreH16 : ((step * step ) = 1)) (PreH17 : (0 <= (step * (last_row - first_row ) ))) (PreH18 : (0 <= (step * (last_column - first_column ) ))) (PreH19 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH20 : ((-1) <= row)) (PreH21 : (row <= smaller_length)) (PreH22 : ((-1) <= column)) (PreH23 : (column <= larger_length)) (PreH24 : (step = (-1))) (PreH25 : (first_row >= row)) (PreH26 : (row >= (last_row - 1 ))) (PreH27 : (first_column >= column)) (PreH28 : (column >= (last_column - 1 ))) (PreH29 : (0 <= row_minimum)) (PreH30 : (row_minimum <= 1000000000)) (PreH31 : ((-1) <= column_maximum)) (PreH32 : (column_maximum < 1000000000)) (PreH33 : (column <> first_column)) (PreH34 : (column = (last_column + step ))) (PreH35 : (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum )),
  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
|--
  “ (row <> (last_row + step )) ”
  &&  “ (1 <= smaller_length) ”
  &&  “ (smaller_length <= 500000) ”
  &&  “ (1 <= larger_length) ”
  &&  “ (larger_length <= 500000) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000))) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000))) ”
  &&  “ (0 <= first_row) ”
  &&  “ (first_row < smaller_length) ”
  &&  “ (0 <= last_row) ”
  &&  “ (last_row < smaller_length) ”
  &&  “ (0 <= first_column) ”
  &&  “ (first_column < larger_length) ”
  &&  “ (0 <= last_column) ”
  &&  “ (last_column < larger_length) ”
  &&  “ ((step * step ) = 1) ”
  &&  “ (0 <= (step * (last_row - first_row ) )) ”
  &&  “ (0 <= (step * (last_column - first_column ) )) ”
  &&  “ (DirectedExtremum xs smaller_length (-1) last_row ) ”
  &&  “ ((-1) <= row) ”
  &&  “ (row <= smaller_length) ”
  &&  “ ((-1) <= column) ”
  &&  “ (column <= larger_length) ”
  &&  “ (step = (-1)) ”
  &&  “ (first_row >= row) ”
  &&  “ (row >= (last_row - 1 )) ”
  &&  “ (first_column >= column) ”
  &&  “ (column >= (last_column - 1 )) ”
  &&  “ (0 <= row_minimum) ”
  &&  “ (row_minimum <= 1000000000) ”
  &&  “ ((-1) <= column_maximum) ”
  &&  “ (column_maximum < 1000000000) ”
  &&  “ (column <> first_column) ”
  &&  “ (column = (last_column + step )) ”
  &&  “ (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum ) ”
  &&  (((smaller + (row * sizeof(INT)))) # Int  |-> (Znth row xs 0))
  **  (IntArray.missing_i smaller row 0 smaller_length xs )
  **  (IntArray.full larger larger_length ys )
.

Definition scan_less_path_partial_solve_wit_5 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller: Z) (larger: Z) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (column_maximum: Z)  (PreH1 : (row <> (last_row + step ))) (PreH2 : (1 <= smaller_length)) (PreH3 : (smaller_length <= 500000)) (PreH4 : (1 <= larger_length)) (PreH5 : (larger_length <= 500000)) (PreH6 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH7 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH8 : (0 <= first_row)) (PreH9 : (first_row < smaller_length)) (PreH10 : (0 <= last_row)) (PreH11 : (last_row < smaller_length)) (PreH12 : (0 <= first_column)) (PreH13 : (first_column < larger_length)) (PreH14 : (0 <= last_column)) (PreH15 : (last_column < larger_length)) (PreH16 : ((step * step ) = 1)) (PreH17 : (0 <= (step * (last_row - first_row ) ))) (PreH18 : (0 <= (step * (last_column - first_column ) ))) (PreH19 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH20 : ((-1) <= row)) (PreH21 : (row <= smaller_length)) (PreH22 : ((-1) <= column)) (PreH23 : (column <= larger_length)) (PreH24 : (step = 1)) (PreH25 : (first_row <= row)) (PreH26 : (row <= (last_row + 1 ))) (PreH27 : (first_column <= column)) (PreH28 : (column <= (last_column + 1 ))) (PreH29 : (0 <= row_minimum)) (PreH30 : (row_minimum <= 1000000000)) (PreH31 : ((-1) <= column_maximum)) (PreH32 : (column_maximum < 1000000000)) (PreH33 : (row = first_row)) (PreH34 : (((@Znth Z) (column) (ys) (0)) <= row_minimum)) (PreH35 : (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum )),
  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
|--
  “ (row <> (last_row + step )) ”
  &&  “ (1 <= smaller_length) ”
  &&  “ (smaller_length <= 500000) ”
  &&  “ (1 <= larger_length) ”
  &&  “ (larger_length <= 500000) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000))) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000))) ”
  &&  “ (0 <= first_row) ”
  &&  “ (first_row < smaller_length) ”
  &&  “ (0 <= last_row) ”
  &&  “ (last_row < smaller_length) ”
  &&  “ (0 <= first_column) ”
  &&  “ (first_column < larger_length) ”
  &&  “ (0 <= last_column) ”
  &&  “ (last_column < larger_length) ”
  &&  “ ((step * step ) = 1) ”
  &&  “ (0 <= (step * (last_row - first_row ) )) ”
  &&  “ (0 <= (step * (last_column - first_column ) )) ”
  &&  “ (DirectedExtremum xs smaller_length (-1) last_row ) ”
  &&  “ ((-1) <= row) ”
  &&  “ (row <= smaller_length) ”
  &&  “ ((-1) <= column) ”
  &&  “ (column <= larger_length) ”
  &&  “ (step = 1) ”
  &&  “ (first_row <= row) ”
  &&  “ (row <= (last_row + 1 )) ”
  &&  “ (first_column <= column) ”
  &&  “ (column <= (last_column + 1 )) ”
  &&  “ (0 <= row_minimum) ”
  &&  “ (row_minimum <= 1000000000) ”
  &&  “ ((-1) <= column_maximum) ”
  &&  “ (column_maximum < 1000000000) ”
  &&  “ (row = first_row) ”
  &&  “ (((@Znth Z) (column) (ys) (0)) <= row_minimum) ”
  &&  “ (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum ) ”
  &&  (((smaller + (row * sizeof(INT)))) # Int  |-> (Znth row xs 0))
  **  (IntArray.missing_i smaller row 0 smaller_length xs )
  **  (IntArray.full larger larger_length ys )
.

Definition scan_less_path_partial_solve_wit_6 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller: Z) (larger: Z) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (column_maximum: Z)  (PreH1 : (row <> (last_row + step ))) (PreH2 : (1 <= smaller_length)) (PreH3 : (smaller_length <= 500000)) (PreH4 : (1 <= larger_length)) (PreH5 : (larger_length <= 500000)) (PreH6 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH7 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH8 : (0 <= first_row)) (PreH9 : (first_row < smaller_length)) (PreH10 : (0 <= last_row)) (PreH11 : (last_row < smaller_length)) (PreH12 : (0 <= first_column)) (PreH13 : (first_column < larger_length)) (PreH14 : (0 <= last_column)) (PreH15 : (last_column < larger_length)) (PreH16 : ((step * step ) = 1)) (PreH17 : (0 <= (step * (last_row - first_row ) ))) (PreH18 : (0 <= (step * (last_column - first_column ) ))) (PreH19 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH20 : ((-1) <= row)) (PreH21 : (row <= smaller_length)) (PreH22 : ((-1) <= column)) (PreH23 : (column <= larger_length)) (PreH24 : (step = 1)) (PreH25 : (first_row <= row)) (PreH26 : (row <= (last_row + 1 ))) (PreH27 : (first_column <= column)) (PreH28 : (column <= (last_column + 1 ))) (PreH29 : (0 <= row_minimum)) (PreH30 : (row_minimum <= 1000000000)) (PreH31 : ((-1) <= column_maximum)) (PreH32 : (column_maximum < 1000000000)) (PreH33 : (row = first_row)) (PreH34 : (column = (last_column + step ))) (PreH35 : (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum )),
  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
|--
  “ (row <> (last_row + step )) ”
  &&  “ (1 <= smaller_length) ”
  &&  “ (smaller_length <= 500000) ”
  &&  “ (1 <= larger_length) ”
  &&  “ (larger_length <= 500000) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000))) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000))) ”
  &&  “ (0 <= first_row) ”
  &&  “ (first_row < smaller_length) ”
  &&  “ (0 <= last_row) ”
  &&  “ (last_row < smaller_length) ”
  &&  “ (0 <= first_column) ”
  &&  “ (first_column < larger_length) ”
  &&  “ (0 <= last_column) ”
  &&  “ (last_column < larger_length) ”
  &&  “ ((step * step ) = 1) ”
  &&  “ (0 <= (step * (last_row - first_row ) )) ”
  &&  “ (0 <= (step * (last_column - first_column ) )) ”
  &&  “ (DirectedExtremum xs smaller_length (-1) last_row ) ”
  &&  “ ((-1) <= row) ”
  &&  “ (row <= smaller_length) ”
  &&  “ ((-1) <= column) ”
  &&  “ (column <= larger_length) ”
  &&  “ (step = 1) ”
  &&  “ (first_row <= row) ”
  &&  “ (row <= (last_row + 1 )) ”
  &&  “ (first_column <= column) ”
  &&  “ (column <= (last_column + 1 )) ”
  &&  “ (0 <= row_minimum) ”
  &&  “ (row_minimum <= 1000000000) ”
  &&  “ ((-1) <= column_maximum) ”
  &&  “ (column_maximum < 1000000000) ”
  &&  “ (row = first_row) ”
  &&  “ (column = (last_column + step )) ”
  &&  “ (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum ) ”
  &&  (((smaller + (row * sizeof(INT)))) # Int  |-> (Znth row xs 0))
  **  (IntArray.missing_i smaller row 0 smaller_length xs )
  **  (IntArray.full larger larger_length ys )
.

Definition scan_less_path_partial_solve_wit_7 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller: Z) (larger: Z) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (column_maximum: Z)  (PreH1 : (row <> (last_row + step ))) (PreH2 : (1 <= smaller_length)) (PreH3 : (smaller_length <= 500000)) (PreH4 : (1 <= larger_length)) (PreH5 : (larger_length <= 500000)) (PreH6 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH7 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH8 : (0 <= first_row)) (PreH9 : (first_row < smaller_length)) (PreH10 : (0 <= last_row)) (PreH11 : (last_row < smaller_length)) (PreH12 : (0 <= first_column)) (PreH13 : (first_column < larger_length)) (PreH14 : (0 <= last_column)) (PreH15 : (last_column < larger_length)) (PreH16 : ((step * step ) = 1)) (PreH17 : (0 <= (step * (last_row - first_row ) ))) (PreH18 : (0 <= (step * (last_column - first_column ) ))) (PreH19 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH20 : ((-1) <= row)) (PreH21 : (row <= smaller_length)) (PreH22 : ((-1) <= column)) (PreH23 : (column <= larger_length)) (PreH24 : (step = 1)) (PreH25 : (first_row <= row)) (PreH26 : (row <= (last_row + 1 ))) (PreH27 : (first_column <= column)) (PreH28 : (column <= (last_column + 1 ))) (PreH29 : (0 <= row_minimum)) (PreH30 : (row_minimum <= 1000000000)) (PreH31 : ((-1) <= column_maximum)) (PreH32 : (column_maximum < 1000000000)) (PreH33 : (column <> first_column)) (PreH34 : (((@Znth Z) (column) (ys) (0)) <= row_minimum)) (PreH35 : (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum )),
  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
|--
  “ (row <> (last_row + step )) ”
  &&  “ (1 <= smaller_length) ”
  &&  “ (smaller_length <= 500000) ”
  &&  “ (1 <= larger_length) ”
  &&  “ (larger_length <= 500000) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000))) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000))) ”
  &&  “ (0 <= first_row) ”
  &&  “ (first_row < smaller_length) ”
  &&  “ (0 <= last_row) ”
  &&  “ (last_row < smaller_length) ”
  &&  “ (0 <= first_column) ”
  &&  “ (first_column < larger_length) ”
  &&  “ (0 <= last_column) ”
  &&  “ (last_column < larger_length) ”
  &&  “ ((step * step ) = 1) ”
  &&  “ (0 <= (step * (last_row - first_row ) )) ”
  &&  “ (0 <= (step * (last_column - first_column ) )) ”
  &&  “ (DirectedExtremum xs smaller_length (-1) last_row ) ”
  &&  “ ((-1) <= row) ”
  &&  “ (row <= smaller_length) ”
  &&  “ ((-1) <= column) ”
  &&  “ (column <= larger_length) ”
  &&  “ (step = 1) ”
  &&  “ (first_row <= row) ”
  &&  “ (row <= (last_row + 1 )) ”
  &&  “ (first_column <= column) ”
  &&  “ (column <= (last_column + 1 )) ”
  &&  “ (0 <= row_minimum) ”
  &&  “ (row_minimum <= 1000000000) ”
  &&  “ ((-1) <= column_maximum) ”
  &&  “ (column_maximum < 1000000000) ”
  &&  “ (column <> first_column) ”
  &&  “ (((@Znth Z) (column) (ys) (0)) <= row_minimum) ”
  &&  “ (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum ) ”
  &&  (((smaller + (row * sizeof(INT)))) # Int  |-> (Znth row xs 0))
  **  (IntArray.missing_i smaller row 0 smaller_length xs )
  **  (IntArray.full larger larger_length ys )
.

Definition scan_less_path_partial_solve_wit_8 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller: Z) (larger: Z) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (column_maximum: Z)  (PreH1 : (row <> (last_row + step ))) (PreH2 : (1 <= smaller_length)) (PreH3 : (smaller_length <= 500000)) (PreH4 : (1 <= larger_length)) (PreH5 : (larger_length <= 500000)) (PreH6 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH7 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH8 : (0 <= first_row)) (PreH9 : (first_row < smaller_length)) (PreH10 : (0 <= last_row)) (PreH11 : (last_row < smaller_length)) (PreH12 : (0 <= first_column)) (PreH13 : (first_column < larger_length)) (PreH14 : (0 <= last_column)) (PreH15 : (last_column < larger_length)) (PreH16 : ((step * step ) = 1)) (PreH17 : (0 <= (step * (last_row - first_row ) ))) (PreH18 : (0 <= (step * (last_column - first_column ) ))) (PreH19 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH20 : ((-1) <= row)) (PreH21 : (row <= smaller_length)) (PreH22 : ((-1) <= column)) (PreH23 : (column <= larger_length)) (PreH24 : (step = 1)) (PreH25 : (first_row <= row)) (PreH26 : (row <= (last_row + 1 ))) (PreH27 : (first_column <= column)) (PreH28 : (column <= (last_column + 1 ))) (PreH29 : (0 <= row_minimum)) (PreH30 : (row_minimum <= 1000000000)) (PreH31 : ((-1) <= column_maximum)) (PreH32 : (column_maximum < 1000000000)) (PreH33 : (column <> first_column)) (PreH34 : (column = (last_column + step ))) (PreH35 : (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum )),
  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
|--
  “ (row <> (last_row + step )) ”
  &&  “ (1 <= smaller_length) ”
  &&  “ (smaller_length <= 500000) ”
  &&  “ (1 <= larger_length) ”
  &&  “ (larger_length <= 500000) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000))) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000))) ”
  &&  “ (0 <= first_row) ”
  &&  “ (first_row < smaller_length) ”
  &&  “ (0 <= last_row) ”
  &&  “ (last_row < smaller_length) ”
  &&  “ (0 <= first_column) ”
  &&  “ (first_column < larger_length) ”
  &&  “ (0 <= last_column) ”
  &&  “ (last_column < larger_length) ”
  &&  “ ((step * step ) = 1) ”
  &&  “ (0 <= (step * (last_row - first_row ) )) ”
  &&  “ (0 <= (step * (last_column - first_column ) )) ”
  &&  “ (DirectedExtremum xs smaller_length (-1) last_row ) ”
  &&  “ ((-1) <= row) ”
  &&  “ (row <= smaller_length) ”
  &&  “ ((-1) <= column) ”
  &&  “ (column <= larger_length) ”
  &&  “ (step = 1) ”
  &&  “ (first_row <= row) ”
  &&  “ (row <= (last_row + 1 )) ”
  &&  “ (first_column <= column) ”
  &&  “ (column <= (last_column + 1 )) ”
  &&  “ (0 <= row_minimum) ”
  &&  “ (row_minimum <= 1000000000) ”
  &&  “ ((-1) <= column_maximum) ”
  &&  “ (column_maximum < 1000000000) ”
  &&  “ (column <> first_column) ”
  &&  “ (column = (last_column + step )) ”
  &&  “ (AlignmentFrontier xs ys first_row first_column row column step row_minimum column_maximum ) ”
  &&  (((smaller + (row * sizeof(INT)))) # Int  |-> (Znth row xs 0))
  **  (IntArray.missing_i smaller row 0 smaller_length xs )
  **  (IntArray.full larger larger_length ys )
.

Definition scan_less_path_partial_solve_wit_9 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller: Z) (larger: Z) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (current: Z) (column_maximum: Z)  (PreH1 : (column <> (last_column + step ))) (PreH2 : (1 <= smaller_length)) (PreH3 : (smaller_length <= 500000)) (PreH4 : (1 <= larger_length)) (PreH5 : (larger_length <= 500000)) (PreH6 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH7 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH8 : (0 <= first_row)) (PreH9 : (first_row < smaller_length)) (PreH10 : (0 <= last_row)) (PreH11 : (last_row < smaller_length)) (PreH12 : (0 <= first_column)) (PreH13 : (first_column < larger_length)) (PreH14 : (0 <= last_column)) (PreH15 : (last_column < larger_length)) (PreH16 : ((step * step ) = 1)) (PreH17 : (0 <= (step * (last_row - first_row ) ))) (PreH18 : (0 <= (step * (last_column - first_column ) ))) (PreH19 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH20 : ((-1) <= row)) (PreH21 : (row <= smaller_length)) (PreH22 : ((-1) <= column)) (PreH23 : (column <= larger_length)) (PreH24 : (step = (-1))) (PreH25 : (first_row >= row)) (PreH26 : (row >= last_row)) (PreH27 : (first_column >= column)) (PreH28 : (column >= (last_column - 1 ))) (PreH29 : (0 <= row)) (PreH30 : (row < smaller_length)) (PreH31 : (row_minimum = current)) (PreH32 : (current = ((@Znth Z) (row) (xs) (0)))) (PreH33 : (0 <= current)) (PreH34 : (current < 1000000000)) (PreH35 : ((column = first_column) -> (row = first_row))) (PreH36 : ((-1) <= column_maximum)) (PreH37 : (column_maximum < 1000000000)) (PreH38 : (AlignmentFrontier xs ys first_row first_column (row + step ) column step row_minimum column_maximum )),
  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
|--
  “ (column <> (last_column + step )) ”
  &&  “ (1 <= smaller_length) ”
  &&  “ (smaller_length <= 500000) ”
  &&  “ (1 <= larger_length) ”
  &&  “ (larger_length <= 500000) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000))) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000))) ”
  &&  “ (0 <= first_row) ”
  &&  “ (first_row < smaller_length) ”
  &&  “ (0 <= last_row) ”
  &&  “ (last_row < smaller_length) ”
  &&  “ (0 <= first_column) ”
  &&  “ (first_column < larger_length) ”
  &&  “ (0 <= last_column) ”
  &&  “ (last_column < larger_length) ”
  &&  “ ((step * step ) = 1) ”
  &&  “ (0 <= (step * (last_row - first_row ) )) ”
  &&  “ (0 <= (step * (last_column - first_column ) )) ”
  &&  “ (DirectedExtremum xs smaller_length (-1) last_row ) ”
  &&  “ ((-1) <= row) ”
  &&  “ (row <= smaller_length) ”
  &&  “ ((-1) <= column) ”
  &&  “ (column <= larger_length) ”
  &&  “ (step = (-1)) ”
  &&  “ (first_row >= row) ”
  &&  “ (row >= last_row) ”
  &&  “ (first_column >= column) ”
  &&  “ (column >= (last_column - 1 )) ”
  &&  “ (0 <= row) ”
  &&  “ (row < smaller_length) ”
  &&  “ (row_minimum = current) ”
  &&  “ (current = ((@Znth Z) (row) (xs) (0))) ”
  &&  “ (0 <= current) ”
  &&  “ (current < 1000000000) ”
  &&  “ ((column = first_column) -> (row = first_row)) ”
  &&  “ ((-1) <= column_maximum) ”
  &&  “ (column_maximum < 1000000000) ”
  &&  “ (AlignmentFrontier xs ys first_row first_column (row + step ) column step row_minimum column_maximum ) ”
  &&  (((larger + (column * sizeof(INT)))) # Int  |-> (Znth column ys 0))
  **  (IntArray.missing_i larger column 0 larger_length ys )
  **  (IntArray.full smaller smaller_length xs )
.

Definition scan_less_path_partial_solve_wit_10 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller: Z) (larger: Z) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (current: Z) (column_maximum: Z)  (PreH1 : (column <> (last_column + step ))) (PreH2 : (1 <= smaller_length)) (PreH3 : (smaller_length <= 500000)) (PreH4 : (1 <= larger_length)) (PreH5 : (larger_length <= 500000)) (PreH6 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH7 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH8 : (0 <= first_row)) (PreH9 : (first_row < smaller_length)) (PreH10 : (0 <= last_row)) (PreH11 : (last_row < smaller_length)) (PreH12 : (0 <= first_column)) (PreH13 : (first_column < larger_length)) (PreH14 : (0 <= last_column)) (PreH15 : (last_column < larger_length)) (PreH16 : ((step * step ) = 1)) (PreH17 : (0 <= (step * (last_row - first_row ) ))) (PreH18 : (0 <= (step * (last_column - first_column ) ))) (PreH19 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH20 : ((-1) <= row)) (PreH21 : (row <= smaller_length)) (PreH22 : ((-1) <= column)) (PreH23 : (column <= larger_length)) (PreH24 : (step = 1)) (PreH25 : (first_row <= row)) (PreH26 : (row <= last_row)) (PreH27 : (first_column <= column)) (PreH28 : (column <= (last_column + 1 ))) (PreH29 : (0 <= row)) (PreH30 : (row < smaller_length)) (PreH31 : (row_minimum = current)) (PreH32 : (current = ((@Znth Z) (row) (xs) (0)))) (PreH33 : (0 <= current)) (PreH34 : (current < 1000000000)) (PreH35 : ((column = first_column) -> (row = first_row))) (PreH36 : ((-1) <= column_maximum)) (PreH37 : (column_maximum < 1000000000)) (PreH38 : (AlignmentFrontier xs ys first_row first_column (row + step ) column step row_minimum column_maximum )),
  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
|--
  “ (column <> (last_column + step )) ”
  &&  “ (1 <= smaller_length) ”
  &&  “ (smaller_length <= 500000) ”
  &&  “ (1 <= larger_length) ”
  &&  “ (larger_length <= 500000) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000))) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000))) ”
  &&  “ (0 <= first_row) ”
  &&  “ (first_row < smaller_length) ”
  &&  “ (0 <= last_row) ”
  &&  “ (last_row < smaller_length) ”
  &&  “ (0 <= first_column) ”
  &&  “ (first_column < larger_length) ”
  &&  “ (0 <= last_column) ”
  &&  “ (last_column < larger_length) ”
  &&  “ ((step * step ) = 1) ”
  &&  “ (0 <= (step * (last_row - first_row ) )) ”
  &&  “ (0 <= (step * (last_column - first_column ) )) ”
  &&  “ (DirectedExtremum xs smaller_length (-1) last_row ) ”
  &&  “ ((-1) <= row) ”
  &&  “ (row <= smaller_length) ”
  &&  “ ((-1) <= column) ”
  &&  “ (column <= larger_length) ”
  &&  “ (step = 1) ”
  &&  “ (first_row <= row) ”
  &&  “ (row <= last_row) ”
  &&  “ (first_column <= column) ”
  &&  “ (column <= (last_column + 1 )) ”
  &&  “ (0 <= row) ”
  &&  “ (row < smaller_length) ”
  &&  “ (row_minimum = current) ”
  &&  “ (current = ((@Znth Z) (row) (xs) (0))) ”
  &&  “ (0 <= current) ”
  &&  “ (current < 1000000000) ”
  &&  “ ((column = first_column) -> (row = first_row)) ”
  &&  “ ((-1) <= column_maximum) ”
  &&  “ (column_maximum < 1000000000) ”
  &&  “ (AlignmentFrontier xs ys first_row first_column (row + step ) column step row_minimum column_maximum ) ”
  &&  (((larger + (column * sizeof(INT)))) # Int  |-> (Znth column ys 0))
  **  (IntArray.missing_i larger column 0 larger_length ys )
  **  (IntArray.full smaller smaller_length xs )
.

Definition scan_less_path_partial_solve_wit_11 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller: Z) (larger: Z) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (current: Z) (column_maximum: Z)  (PreH1 : ((Znth column ys 0) > row_minimum)) (PreH2 : (column <> (last_column + step ))) (PreH3 : (1 <= smaller_length)) (PreH4 : (smaller_length <= 500000)) (PreH5 : (1 <= larger_length)) (PreH6 : (larger_length <= 500000)) (PreH7 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH9 : (0 <= first_row)) (PreH10 : (first_row < smaller_length)) (PreH11 : (0 <= last_row)) (PreH12 : (last_row < smaller_length)) (PreH13 : (0 <= first_column)) (PreH14 : (first_column < larger_length)) (PreH15 : (0 <= last_column)) (PreH16 : (last_column < larger_length)) (PreH17 : ((step * step ) = 1)) (PreH18 : (0 <= (step * (last_row - first_row ) ))) (PreH19 : (0 <= (step * (last_column - first_column ) ))) (PreH20 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH21 : ((-1) <= row)) (PreH22 : (row <= smaller_length)) (PreH23 : ((-1) <= column)) (PreH24 : (column <= larger_length)) (PreH25 : (step = 1)) (PreH26 : (first_row <= row)) (PreH27 : (row <= last_row)) (PreH28 : (first_column <= column)) (PreH29 : (column <= (last_column + 1 ))) (PreH30 : (0 <= row)) (PreH31 : (row < smaller_length)) (PreH32 : (row_minimum = current)) (PreH33 : (current = ((@Znth Z) (row) (xs) (0)))) (PreH34 : (0 <= current)) (PreH35 : (current < 1000000000)) (PreH36 : ((column = first_column) -> (row = first_row))) (PreH37 : ((-1) <= column_maximum)) (PreH38 : (column_maximum < 1000000000)) (PreH39 : (AlignmentFrontier xs ys first_row first_column (row + step ) column step row_minimum column_maximum )),
  (IntArray.full larger larger_length ys )
  **  (IntArray.full smaller smaller_length xs )
|--
  “ ((Znth column ys 0) > row_minimum) ”
  &&  “ (column <> (last_column + step )) ”
  &&  “ (1 <= smaller_length) ”
  &&  “ (smaller_length <= 500000) ”
  &&  “ (1 <= larger_length) ”
  &&  “ (larger_length <= 500000) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000))) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000))) ”
  &&  “ (0 <= first_row) ”
  &&  “ (first_row < smaller_length) ”
  &&  “ (0 <= last_row) ”
  &&  “ (last_row < smaller_length) ”
  &&  “ (0 <= first_column) ”
  &&  “ (first_column < larger_length) ”
  &&  “ (0 <= last_column) ”
  &&  “ (last_column < larger_length) ”
  &&  “ ((step * step ) = 1) ”
  &&  “ (0 <= (step * (last_row - first_row ) )) ”
  &&  “ (0 <= (step * (last_column - first_column ) )) ”
  &&  “ (DirectedExtremum xs smaller_length (-1) last_row ) ”
  &&  “ ((-1) <= row) ”
  &&  “ (row <= smaller_length) ”
  &&  “ ((-1) <= column) ”
  &&  “ (column <= larger_length) ”
  &&  “ (step = 1) ”
  &&  “ (first_row <= row) ”
  &&  “ (row <= last_row) ”
  &&  “ (first_column <= column) ”
  &&  “ (column <= (last_column + 1 )) ”
  &&  “ (0 <= row) ”
  &&  “ (row < smaller_length) ”
  &&  “ (row_minimum = current) ”
  &&  “ (current = ((@Znth Z) (row) (xs) (0))) ”
  &&  “ (0 <= current) ”
  &&  “ (current < 1000000000) ”
  &&  “ ((column = first_column) -> (row = first_row)) ”
  &&  “ ((-1) <= column_maximum) ”
  &&  “ (column_maximum < 1000000000) ”
  &&  “ (AlignmentFrontier xs ys first_row first_column (row + step ) column step row_minimum column_maximum ) ”
  &&  (((larger + (column * sizeof(INT)))) # Int  |-> (Znth column ys 0))
  **  (IntArray.missing_i larger column 0 larger_length ys )
  **  (IntArray.full smaller smaller_length xs )
.

Definition scan_less_path_partial_solve_wit_12 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller: Z) (larger: Z) (smaller_length: Z) (larger_length: Z) (first_row: Z) (first_column: Z) (last_row: Z) (last_column: Z) (step: Z) (row: Z) (column: Z) (row_minimum: Z) (current: Z) (column_maximum: Z)  (PreH1 : ((Znth column ys 0) > row_minimum)) (PreH2 : (column <> (last_column + step ))) (PreH3 : (1 <= smaller_length)) (PreH4 : (smaller_length <= 500000)) (PreH5 : (1 <= larger_length)) (PreH6 : (larger_length <= 500000)) (PreH7 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))) (PreH9 : (0 <= first_row)) (PreH10 : (first_row < smaller_length)) (PreH11 : (0 <= last_row)) (PreH12 : (last_row < smaller_length)) (PreH13 : (0 <= first_column)) (PreH14 : (first_column < larger_length)) (PreH15 : (0 <= last_column)) (PreH16 : (last_column < larger_length)) (PreH17 : ((step * step ) = 1)) (PreH18 : (0 <= (step * (last_row - first_row ) ))) (PreH19 : (0 <= (step * (last_column - first_column ) ))) (PreH20 : (DirectedExtremum xs smaller_length (-1) last_row )) (PreH21 : ((-1) <= row)) (PreH22 : (row <= smaller_length)) (PreH23 : ((-1) <= column)) (PreH24 : (column <= larger_length)) (PreH25 : (step = (-1))) (PreH26 : (first_row >= row)) (PreH27 : (row >= last_row)) (PreH28 : (first_column >= column)) (PreH29 : (column >= (last_column - 1 ))) (PreH30 : (0 <= row)) (PreH31 : (row < smaller_length)) (PreH32 : (row_minimum = current)) (PreH33 : (current = ((@Znth Z) (row) (xs) (0)))) (PreH34 : (0 <= current)) (PreH35 : (current < 1000000000)) (PreH36 : ((column = first_column) -> (row = first_row))) (PreH37 : ((-1) <= column_maximum)) (PreH38 : (column_maximum < 1000000000)) (PreH39 : (AlignmentFrontier xs ys first_row first_column (row + step ) column step row_minimum column_maximum )),
  (IntArray.full larger larger_length ys )
  **  (IntArray.full smaller smaller_length xs )
|--
  “ ((Znth column ys 0) > row_minimum) ”
  &&  “ (column <> (last_column + step )) ”
  &&  “ (1 <= smaller_length) ”
  &&  “ (smaller_length <= 500000) ”
  &&  “ (1 <= larger_length) ”
  &&  “ (larger_length <= 500000) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000))) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000))) ”
  &&  “ (0 <= first_row) ”
  &&  “ (first_row < smaller_length) ”
  &&  “ (0 <= last_row) ”
  &&  “ (last_row < smaller_length) ”
  &&  “ (0 <= first_column) ”
  &&  “ (first_column < larger_length) ”
  &&  “ (0 <= last_column) ”
  &&  “ (last_column < larger_length) ”
  &&  “ ((step * step ) = 1) ”
  &&  “ (0 <= (step * (last_row - first_row ) )) ”
  &&  “ (0 <= (step * (last_column - first_column ) )) ”
  &&  “ (DirectedExtremum xs smaller_length (-1) last_row ) ”
  &&  “ ((-1) <= row) ”
  &&  “ (row <= smaller_length) ”
  &&  “ ((-1) <= column) ”
  &&  “ (column <= larger_length) ”
  &&  “ (step = (-1)) ”
  &&  “ (first_row >= row) ”
  &&  “ (row >= last_row) ”
  &&  “ (first_column >= column) ”
  &&  “ (column >= (last_column - 1 )) ”
  &&  “ (0 <= row) ”
  &&  “ (row < smaller_length) ”
  &&  “ (row_minimum = current) ”
  &&  “ (current = ((@Znth Z) (row) (xs) (0))) ”
  &&  “ (0 <= current) ”
  &&  “ (current < 1000000000) ”
  &&  “ ((column = first_column) -> (row = first_row)) ”
  &&  “ ((-1) <= column_maximum) ”
  &&  “ (column_maximum < 1000000000) ”
  &&  “ (AlignmentFrontier xs ys first_row first_column (row + step ) column step row_minimum column_maximum ) ”
  &&  (((larger + (column * sizeof(INT)))) # Int  |-> (Znth column ys 0))
  **  (IntArray.missing_i larger column 0 larger_length ys )
  **  (IntArray.full smaller smaller_length xs )
.

(*----- Function ordered_expansion_exists -----*)

Definition ordered_expansion_exists_safety_wit_1 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller: Z) (larger: Z) (smaller_length: Z) (larger_length: Z)  (PreH1 : (1 <= smaller_length)) (PreH2 : (smaller_length <= 500000)) (PreH3 : (1 <= larger_length)) (PreH4 : (larger_length <= 500000)) (PreH5 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH6 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))),
  ((( &( "minimum_position" ) )) # Int  |->_)
  **  ((( &( "smaller" ) )) # Ptr  |-> smaller)
  **  ((( &( "larger" ) )) # Ptr  |-> larger)
  **  ((( &( "smaller_length" ) )) # Int  |-> smaller_length)
  **  ((( &( "larger_length" ) )) # Int  |-> larger_length)
  **  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition ordered_expansion_exists_safety_wit_2 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller: Z) (larger: Z) (smaller_length: Z) (larger_length: Z)  (PreH1 : (1 <= smaller_length)) (PreH2 : (smaller_length <= 500000)) (PreH3 : (1 <= larger_length)) (PreH4 : (larger_length <= 500000)) (PreH5 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH6 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))),
  ((( &( "minimum_position" ) )) # Int  |->_)
  **  ((( &( "smaller" ) )) # Ptr  |-> smaller)
  **  ((( &( "larger" ) )) # Ptr  |-> larger)
  **  ((( &( "smaller_length" ) )) # Int  |-> smaller_length)
  **  ((( &( "larger_length" ) )) # Int  |-> larger_length)
  **  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition ordered_expansion_exists_safety_wit_3 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller: Z) (larger: Z) (smaller_length: Z) (larger_length: Z) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval < smaller_length)) (PreH3 : (DirectedExtremum xs smaller_length (-1) retval )) (PreH4 : (1 <= smaller_length)) (PreH5 : (smaller_length <= 500000)) (PreH6 : (1 <= larger_length)) (PreH7 : (larger_length <= 500000)) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH9 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))),
  ((( &( "maximum_position" ) )) # Int  |->_)
  **  (IntArray.full smaller smaller_length xs )
  **  ((( &( "minimum_position" ) )) # Int  |-> retval)
  **  ((( &( "smaller" ) )) # Ptr  |-> smaller)
  **  ((( &( "larger" ) )) # Ptr  |-> larger)
  **  ((( &( "smaller_length" ) )) # Int  |-> smaller_length)
  **  ((( &( "larger_length" ) )) # Int  |-> larger_length)
  **  (IntArray.full larger larger_length ys )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition ordered_expansion_exists_safety_wit_4 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller: Z) (larger: Z) (smaller_length: Z) (larger_length: Z) (retval: Z) (retval_2: Z)  (PreH1 : (0 <= retval_2)) (PreH2 : (retval_2 < larger_length)) (PreH3 : (DirectedExtremum ys larger_length 1 retval_2 )) (PreH4 : (0 <= retval)) (PreH5 : (retval < smaller_length)) (PreH6 : (DirectedExtremum xs smaller_length (-1) retval )) (PreH7 : (1 <= smaller_length)) (PreH8 : (smaller_length <= 500000)) (PreH9 : (1 <= larger_length)) (PreH10 : (larger_length <= 500000)) (PreH11 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH12 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))),
  (IntArray.full larger larger_length ys )
  **  ((( &( "maximum_position" ) )) # Int  |-> retval_2)
  **  (IntArray.full smaller smaller_length xs )
  **  ((( &( "minimum_position" ) )) # Int  |-> retval)
  **  ((( &( "smaller" ) )) # Ptr  |-> smaller)
  **  ((( &( "larger" ) )) # Ptr  |-> larger)
  **  ((( &( "smaller_length" ) )) # Int  |-> smaller_length)
  **  ((( &( "larger_length" ) )) # Int  |-> larger_length)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition ordered_expansion_exists_safety_wit_5 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller: Z) (larger: Z) (smaller_length: Z) (larger_length: Z) (retval: Z) (retval_2: Z)  (PreH1 : (0 <= retval_2)) (PreH2 : (retval_2 < larger_length)) (PreH3 : (DirectedExtremum ys larger_length 1 retval_2 )) (PreH4 : (0 <= retval)) (PreH5 : (retval < smaller_length)) (PreH6 : (DirectedExtremum xs smaller_length (-1) retval )) (PreH7 : (1 <= smaller_length)) (PreH8 : (smaller_length <= 500000)) (PreH9 : (1 <= larger_length)) (PreH10 : (larger_length <= 500000)) (PreH11 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH12 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))),
  (IntArray.full larger larger_length ys )
  **  ((( &( "maximum_position" ) )) # Int  |-> retval_2)
  **  (IntArray.full smaller smaller_length xs )
  **  ((( &( "minimum_position" ) )) # Int  |-> retval)
  **  ((( &( "smaller" ) )) # Ptr  |-> smaller)
  **  ((( &( "larger" ) )) # Ptr  |-> larger)
  **  ((( &( "smaller_length" ) )) # Int  |-> smaller_length)
  **  ((( &( "larger_length" ) )) # Int  |-> larger_length)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition ordered_expansion_exists_safety_wit_6 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller: Z) (larger: Z) (smaller_length: Z) (larger_length: Z) (retval: Z) (retval_2: Z)  (PreH1 : (0 <= retval_2)) (PreH2 : (retval_2 < larger_length)) (PreH3 : (DirectedExtremum ys larger_length 1 retval_2 )) (PreH4 : (0 <= retval)) (PreH5 : (retval < smaller_length)) (PreH6 : (DirectedExtremum xs smaller_length (-1) retval )) (PreH7 : (1 <= smaller_length)) (PreH8 : (smaller_length <= 500000)) (PreH9 : (1 <= larger_length)) (PreH10 : (larger_length <= 500000)) (PreH11 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH12 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))),
  (IntArray.full larger larger_length ys )
  **  ((( &( "maximum_position" ) )) # Int  |-> retval_2)
  **  (IntArray.full smaller smaller_length xs )
  **  ((( &( "minimum_position" ) )) # Int  |-> retval)
  **  ((( &( "smaller" ) )) # Ptr  |-> smaller)
  **  ((( &( "larger" ) )) # Ptr  |-> larger)
  **  ((( &( "smaller_length" ) )) # Int  |-> smaller_length)
  **  ((( &( "larger_length" ) )) # Int  |-> larger_length)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition ordered_expansion_exists_safety_wit_7 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller: Z) (larger: Z) (smaller_length: Z) (larger_length: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 = 0)) (PreH2 : ~((LessPath xs ys 0 0 1 retval retval_2 ))) (PreH3 : (0 <= retval_2)) (PreH4 : (retval_2 < larger_length)) (PreH5 : (DirectedExtremum ys larger_length 1 retval_2 )) (PreH6 : (0 <= retval)) (PreH7 : (retval < smaller_length)) (PreH8 : (DirectedExtremum xs smaller_length (-1) retval )) (PreH9 : (1 <= smaller_length)) (PreH10 : (smaller_length <= 500000)) (PreH11 : (1 <= larger_length)) (PreH12 : (larger_length <= 500000)) (PreH13 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH14 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))),
  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
  **  ((( &( "maximum_position" ) )) # Int  |-> retval_2)
  **  ((( &( "minimum_position" ) )) # Int  |-> retval)
  **  ((( &( "smaller" ) )) # Ptr  |-> smaller)
  **  ((( &( "larger" ) )) # Ptr  |-> larger)
  **  ((( &( "smaller_length" ) )) # Int  |-> smaller_length)
  **  ((( &( "larger_length" ) )) # Int  |-> larger_length)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition ordered_expansion_exists_safety_wit_8 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller: Z) (larger: Z) (smaller_length: Z) (larger_length: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 = 1)) (PreH2 : (LessPath xs ys 0 0 1 retval retval_2 )) (PreH3 : (0 <= retval_2)) (PreH4 : (retval_2 < larger_length)) (PreH5 : (DirectedExtremum ys larger_length 1 retval_2 )) (PreH6 : (0 <= retval)) (PreH7 : (retval < smaller_length)) (PreH8 : (DirectedExtremum xs smaller_length (-1) retval )) (PreH9 : (1 <= smaller_length)) (PreH10 : (smaller_length <= 500000)) (PreH11 : (1 <= larger_length)) (PreH12 : (larger_length <= 500000)) (PreH13 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH14 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))),
  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
  **  ((( &( "maximum_position" ) )) # Int  |-> retval_2)
  **  ((( &( "minimum_position" ) )) # Int  |-> retval)
  **  ((( &( "smaller" ) )) # Ptr  |-> smaller)
  **  ((( &( "larger" ) )) # Ptr  |-> larger)
  **  ((( &( "smaller_length" ) )) # Int  |-> smaller_length)
  **  ((( &( "larger_length" ) )) # Int  |-> larger_length)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition ordered_expansion_exists_safety_wit_9 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller: Z) (larger: Z) (smaller_length: Z) (larger_length: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_3 = 0)) (PreH3 : ~((LessPath xs ys 0 0 1 retval retval_2 ))) (PreH4 : (0 <= retval_2)) (PreH5 : (retval_2 < larger_length)) (PreH6 : (DirectedExtremum ys larger_length 1 retval_2 )) (PreH7 : (0 <= retval)) (PreH8 : (retval < smaller_length)) (PreH9 : (DirectedExtremum xs smaller_length (-1) retval )) (PreH10 : (1 <= smaller_length)) (PreH11 : (smaller_length <= 500000)) (PreH12 : (1 <= larger_length)) (PreH13 : (larger_length <= 500000)) (PreH14 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH15 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))),
  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
  **  ((( &( "maximum_position" ) )) # Int  |-> retval_2)
  **  ((( &( "minimum_position" ) )) # Int  |-> retval)
  **  ((( &( "smaller" ) )) # Ptr  |-> smaller)
  **  ((( &( "larger" ) )) # Ptr  |-> larger)
  **  ((( &( "smaller_length" ) )) # Int  |-> smaller_length)
  **  ((( &( "larger_length" ) )) # Int  |-> larger_length)
|--
  “ False ”
.

Definition ordered_expansion_exists_safety_wit_10 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller: Z) (larger: Z) (smaller_length: Z) (larger_length: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 = 0)) (PreH2 : (retval_3 = 1)) (PreH3 : (LessPath xs ys 0 0 1 retval retval_2 )) (PreH4 : (0 <= retval_2)) (PreH5 : (retval_2 < larger_length)) (PreH6 : (DirectedExtremum ys larger_length 1 retval_2 )) (PreH7 : (0 <= retval)) (PreH8 : (retval < smaller_length)) (PreH9 : (DirectedExtremum xs smaller_length (-1) retval )) (PreH10 : (1 <= smaller_length)) (PreH11 : (smaller_length <= 500000)) (PreH12 : (1 <= larger_length)) (PreH13 : (larger_length <= 500000)) (PreH14 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH15 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))),
  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
  **  ((( &( "maximum_position" ) )) # Int  |-> retval_2)
  **  ((( &( "minimum_position" ) )) # Int  |-> retval)
  **  ((( &( "smaller" ) )) # Ptr  |-> smaller)
  **  ((( &( "larger" ) )) # Ptr  |-> larger)
  **  ((( &( "smaller_length" ) )) # Int  |-> smaller_length)
  **  ((( &( "larger_length" ) )) # Int  |-> larger_length)
|--
  “ False ”
.

Definition ordered_expansion_exists_safety_wit_11 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller: Z) (larger: Z) (smaller_length: Z) (larger_length: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 = 0)) (PreH2 : (retval_3 = 0)) (PreH3 : ~((LessPath xs ys 0 0 1 retval retval_2 ))) (PreH4 : (0 <= retval_2)) (PreH5 : (retval_2 < larger_length)) (PreH6 : (DirectedExtremum ys larger_length 1 retval_2 )) (PreH7 : (0 <= retval)) (PreH8 : (retval < smaller_length)) (PreH9 : (DirectedExtremum xs smaller_length (-1) retval )) (PreH10 : (1 <= smaller_length)) (PreH11 : (smaller_length <= 500000)) (PreH12 : (1 <= larger_length)) (PreH13 : (larger_length <= 500000)) (PreH14 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH15 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))),
  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
  **  ((( &( "maximum_position" ) )) # Int  |-> retval_2)
  **  ((( &( "minimum_position" ) )) # Int  |-> retval)
  **  ((( &( "smaller" ) )) # Ptr  |-> smaller)
  **  ((( &( "larger" ) )) # Ptr  |-> larger)
  **  ((( &( "smaller_length" ) )) # Int  |-> smaller_length)
  **  ((( &( "larger_length" ) )) # Int  |-> larger_length)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition ordered_expansion_exists_safety_wit_12 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller: Z) (larger: Z) (smaller_length: Z) (larger_length: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_3 = 1)) (PreH3 : (LessPath xs ys 0 0 1 retval retval_2 )) (PreH4 : (0 <= retval_2)) (PreH5 : (retval_2 < larger_length)) (PreH6 : (DirectedExtremum ys larger_length 1 retval_2 )) (PreH7 : (0 <= retval)) (PreH8 : (retval < smaller_length)) (PreH9 : (DirectedExtremum xs smaller_length (-1) retval )) (PreH10 : (1 <= smaller_length)) (PreH11 : (smaller_length <= 500000)) (PreH12 : (1 <= larger_length)) (PreH13 : (larger_length <= 500000)) (PreH14 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH15 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))),
  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
  **  ((( &( "maximum_position" ) )) # Int  |-> retval_2)
  **  ((( &( "minimum_position" ) )) # Int  |-> retval)
  **  ((( &( "smaller" ) )) # Ptr  |-> smaller)
  **  ((( &( "larger" ) )) # Ptr  |-> larger)
  **  ((( &( "smaller_length" ) )) # Int  |-> smaller_length)
  **  ((( &( "larger_length" ) )) # Int  |-> larger_length)
|--
  “ (1 <> (INT_MIN)) ”
.

Definition ordered_expansion_exists_safety_wit_13 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller: Z) (larger: Z) (smaller_length: Z) (larger_length: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_3 = 1)) (PreH3 : (LessPath xs ys 0 0 1 retval retval_2 )) (PreH4 : (0 <= retval_2)) (PreH5 : (retval_2 < larger_length)) (PreH6 : (DirectedExtremum ys larger_length 1 retval_2 )) (PreH7 : (0 <= retval)) (PreH8 : (retval < smaller_length)) (PreH9 : (DirectedExtremum xs smaller_length (-1) retval )) (PreH10 : (1 <= smaller_length)) (PreH11 : (smaller_length <= 500000)) (PreH12 : (1 <= larger_length)) (PreH13 : (larger_length <= 500000)) (PreH14 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH15 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))),
  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
  **  ((( &( "maximum_position" ) )) # Int  |-> retval_2)
  **  ((( &( "minimum_position" ) )) # Int  |-> retval)
  **  ((( &( "smaller" ) )) # Ptr  |-> smaller)
  **  ((( &( "larger" ) )) # Ptr  |-> larger)
  **  ((( &( "smaller_length" ) )) # Int  |-> smaller_length)
  **  ((( &( "larger_length" ) )) # Int  |-> larger_length)
|--
  “ ((larger_length - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (larger_length - 1 )) ”
.

Definition ordered_expansion_exists_safety_wit_14 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller: Z) (larger: Z) (smaller_length: Z) (larger_length: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_3 = 1)) (PreH3 : (LessPath xs ys 0 0 1 retval retval_2 )) (PreH4 : (0 <= retval_2)) (PreH5 : (retval_2 < larger_length)) (PreH6 : (DirectedExtremum ys larger_length 1 retval_2 )) (PreH7 : (0 <= retval)) (PreH8 : (retval < smaller_length)) (PreH9 : (DirectedExtremum xs smaller_length (-1) retval )) (PreH10 : (1 <= smaller_length)) (PreH11 : (smaller_length <= 500000)) (PreH12 : (1 <= larger_length)) (PreH13 : (larger_length <= 500000)) (PreH14 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH15 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))),
  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
  **  ((( &( "maximum_position" ) )) # Int  |-> retval_2)
  **  ((( &( "minimum_position" ) )) # Int  |-> retval)
  **  ((( &( "smaller" ) )) # Ptr  |-> smaller)
  **  ((( &( "larger" ) )) # Ptr  |-> larger)
  **  ((( &( "smaller_length" ) )) # Int  |-> smaller_length)
  **  ((( &( "larger_length" ) )) # Int  |-> larger_length)
|--
  “ ((smaller_length - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (smaller_length - 1 )) ”
.

Definition ordered_expansion_exists_safety_wit_15 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller: Z) (larger: Z) (smaller_length: Z) (larger_length: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_3 = 1)) (PreH3 : (LessPath xs ys 0 0 1 retval retval_2 )) (PreH4 : (0 <= retval_2)) (PreH5 : (retval_2 < larger_length)) (PreH6 : (DirectedExtremum ys larger_length 1 retval_2 )) (PreH7 : (0 <= retval)) (PreH8 : (retval < smaller_length)) (PreH9 : (DirectedExtremum xs smaller_length (-1) retval )) (PreH10 : (1 <= smaller_length)) (PreH11 : (smaller_length <= 500000)) (PreH12 : (1 <= larger_length)) (PreH13 : (larger_length <= 500000)) (PreH14 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH15 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))),
  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
  **  ((( &( "maximum_position" ) )) # Int  |-> retval_2)
  **  ((( &( "minimum_position" ) )) # Int  |-> retval)
  **  ((( &( "smaller" ) )) # Ptr  |-> smaller)
  **  ((( &( "larger" ) )) # Ptr  |-> larger)
  **  ((( &( "smaller_length" ) )) # Int  |-> smaller_length)
  **  ((( &( "larger_length" ) )) # Int  |-> larger_length)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition ordered_expansion_exists_safety_wit_16 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller: Z) (larger: Z) (smaller_length: Z) (larger_length: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_3 = 1)) (PreH3 : (LessPath xs ys 0 0 1 retval retval_2 )) (PreH4 : (0 <= retval_2)) (PreH5 : (retval_2 < larger_length)) (PreH6 : (DirectedExtremum ys larger_length 1 retval_2 )) (PreH7 : (0 <= retval)) (PreH8 : (retval < smaller_length)) (PreH9 : (DirectedExtremum xs smaller_length (-1) retval )) (PreH10 : (1 <= smaller_length)) (PreH11 : (smaller_length <= 500000)) (PreH12 : (1 <= larger_length)) (PreH13 : (larger_length <= 500000)) (PreH14 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH15 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))),
  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
  **  ((( &( "maximum_position" ) )) # Int  |-> retval_2)
  **  ((( &( "minimum_position" ) )) # Int  |-> retval)
  **  ((( &( "smaller" ) )) # Ptr  |-> smaller)
  **  ((( &( "larger" ) )) # Ptr  |-> larger)
  **  ((( &( "smaller_length" ) )) # Int  |-> smaller_length)
  **  ((( &( "larger_length" ) )) # Int  |-> larger_length)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition ordered_expansion_exists_safety_wit_17 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller: Z) (larger: Z) (smaller_length: Z) (larger_length: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_3 = 1)) (PreH3 : (LessPath xs ys 0 0 1 retval retval_2 )) (PreH4 : (0 <= retval_2)) (PreH5 : (retval_2 < larger_length)) (PreH6 : (DirectedExtremum ys larger_length 1 retval_2 )) (PreH7 : (0 <= retval)) (PreH8 : (retval < smaller_length)) (PreH9 : (DirectedExtremum xs smaller_length (-1) retval )) (PreH10 : (1 <= smaller_length)) (PreH11 : (smaller_length <= 500000)) (PreH12 : (1 <= larger_length)) (PreH13 : (larger_length <= 500000)) (PreH14 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH15 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))),
  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
  **  ((( &( "maximum_position" ) )) # Int  |-> retval_2)
  **  ((( &( "minimum_position" ) )) # Int  |-> retval)
  **  ((( &( "smaller" ) )) # Ptr  |-> smaller)
  **  ((( &( "larger" ) )) # Ptr  |-> larger)
  **  ((( &( "smaller_length" ) )) # Int  |-> smaller_length)
  **  ((( &( "larger_length" ) )) # Int  |-> larger_length)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition ordered_expansion_exists_return_wit_1 :=
(
forall (xs: (@list Z)) (ys: (@list Z)) (smaller: Z) (larger: Z) (smaller_length: Z) (larger_length: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 = 0)) (PreH2 : ~((LessPath xs ys (smaller_length - 1 ) (larger_length - 1 ) (-1) retval retval_2 ))) (PreH3 : (retval_3 <> 0)) (PreH4 : (retval_3 = 1)) (PreH5 : (LessPath xs ys 0 0 1 retval retval_2 )) (PreH6 : (0 <= retval_2)) (PreH7 : (retval_2 < larger_length)) (PreH8 : (DirectedExtremum ys larger_length 1 retval_2 )) (PreH9 : (0 <= retval)) (PreH10 : (retval < smaller_length)) (PreH11 : (DirectedExtremum xs smaller_length (-1) retval )) (PreH12 : (1 <= smaller_length)) (PreH13 : (smaller_length <= 500000)) (PreH14 : (1 <= larger_length)) (PreH15 : (larger_length <= 500000)) (PreH16 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH17 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))),
  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
|--
  “ (retval_4 = 0) ”
  &&  “ ~((LessPath xs ys 0 0 1 (smaller_length - 1 ) (larger_length - 1 ) )) ”
  &&  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
) \/
(
forall (xs: (@list Z)) (ys: (@list Z)) (smaller_length: Z) (larger_length: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 = 0)) (PreH2 : ~((LessPath xs ys (smaller_length - 1 ) (larger_length - 1 ) (-1) retval retval_2 ))) (PreH3 : (retval_3 <> 0)) (PreH4 : (retval_3 = 1)) (PreH5 : (LessPath xs ys 0 0 1 retval retval_2 )) (PreH6 : (0 <= retval_2)) (PreH7 : (retval_2 < larger_length)) (PreH8 : (DirectedExtremum ys larger_length 1 retval_2 )) (PreH9 : (0 <= retval)) (PreH10 : (retval < smaller_length)) (PreH11 : (DirectedExtremum xs smaller_length (-1) retval )) (PreH12 : (1 <= smaller_length)) (PreH13 : (smaller_length <= 500000)) (PreH14 : (1 <= larger_length)) (PreH15 : (larger_length <= 500000)) (PreH16 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH17 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))),
  TT && emp 
|--
  “ ~((LessPath xs ys 0 0 1 (smaller_length - 1 ) (larger_length - 1 ) )) ”
  &&  emp
).

Definition ordered_expansion_exists_return_wit_1_split_goal_1 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller_length: Z) (larger_length: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 = 0)) (PreH2 : ~((LessPath xs ys (smaller_length - 1 ) (larger_length - 1 ) (-1) retval retval_2 ))) (PreH3 : (retval_3 <> 0)) (PreH4 : (retval_3 = 1)) (PreH5 : (LessPath xs ys 0 0 1 retval retval_2 )) (PreH6 : (0 <= retval_2)) (PreH7 : (retval_2 < larger_length)) (PreH8 : (DirectedExtremum ys larger_length 1 retval_2 )) (PreH9 : (0 <= retval)) (PreH10 : (retval < smaller_length)) (PreH11 : (DirectedExtremum xs smaller_length (-1) retval )) (PreH12 : (1 <= smaller_length)) (PreH13 : (smaller_length <= 500000)) (PreH14 : (1 <= larger_length)) (PreH15 : (larger_length <= 500000)) (PreH16 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH17 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))),
  ~((LessPath xs ys 0 0 1 (smaller_length - 1 ) (larger_length - 1 ) ))
.

Definition ordered_expansion_exists_return_wit_2 :=
(
forall (xs: (@list Z)) (ys: (@list Z)) (smaller: Z) (larger: Z) (smaller_length: Z) (larger_length: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 = 1)) (PreH2 : (LessPath xs ys (smaller_length - 1 ) (larger_length - 1 ) (-1) retval retval_2 )) (PreH3 : (retval_3 <> 0)) (PreH4 : (retval_3 = 1)) (PreH5 : (LessPath xs ys 0 0 1 retval retval_2 )) (PreH6 : (0 <= retval_2)) (PreH7 : (retval_2 < larger_length)) (PreH8 : (DirectedExtremum ys larger_length 1 retval_2 )) (PreH9 : (0 <= retval)) (PreH10 : (retval < smaller_length)) (PreH11 : (DirectedExtremum xs smaller_length (-1) retval )) (PreH12 : (1 <= smaller_length)) (PreH13 : (smaller_length <= 500000)) (PreH14 : (1 <= larger_length)) (PreH15 : (larger_length <= 500000)) (PreH16 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH17 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))),
  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
|--
  “ (retval_4 = 1) ”
  &&  “ (LessPath xs ys 0 0 1 (smaller_length - 1 ) (larger_length - 1 ) ) ”
  &&  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
) \/
(
forall (xs: (@list Z)) (ys: (@list Z)) (smaller_length: Z) (larger_length: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 = 1)) (PreH2 : (LessPath xs ys (smaller_length - 1 ) (larger_length - 1 ) (-1) retval retval_2 )) (PreH3 : (retval_3 <> 0)) (PreH4 : (retval_3 = 1)) (PreH5 : (LessPath xs ys 0 0 1 retval retval_2 )) (PreH6 : (0 <= retval_2)) (PreH7 : (retval_2 < larger_length)) (PreH8 : (DirectedExtremum ys larger_length 1 retval_2 )) (PreH9 : (0 <= retval)) (PreH10 : (retval < smaller_length)) (PreH11 : (DirectedExtremum xs smaller_length (-1) retval )) (PreH12 : (1 <= smaller_length)) (PreH13 : (smaller_length <= 500000)) (PreH14 : (1 <= larger_length)) (PreH15 : (larger_length <= 500000)) (PreH16 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH17 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))),
  TT && emp 
|--
  “ (LessPath xs ys 0 0 1 (smaller_length - 1 ) (larger_length - 1 ) ) ”
  &&  emp
).

Definition ordered_expansion_exists_return_wit_2_split_goal_1 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller_length: Z) (larger_length: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 = 1)) (PreH2 : (LessPath xs ys (smaller_length - 1 ) (larger_length - 1 ) (-1) retval retval_2 )) (PreH3 : (retval_3 <> 0)) (PreH4 : (retval_3 = 1)) (PreH5 : (LessPath xs ys 0 0 1 retval retval_2 )) (PreH6 : (0 <= retval_2)) (PreH7 : (retval_2 < larger_length)) (PreH8 : (DirectedExtremum ys larger_length 1 retval_2 )) (PreH9 : (0 <= retval)) (PreH10 : (retval < smaller_length)) (PreH11 : (DirectedExtremum xs smaller_length (-1) retval )) (PreH12 : (1 <= smaller_length)) (PreH13 : (smaller_length <= 500000)) (PreH14 : (1 <= larger_length)) (PreH15 : (larger_length <= 500000)) (PreH16 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH17 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))),
  (LessPath xs ys 0 0 1 (smaller_length - 1 ) (larger_length - 1 ) )
.

Definition ordered_expansion_exists_return_wit_3 :=
(
forall (xs: (@list Z)) (ys: (@list Z)) (smaller: Z) (larger: Z) (smaller_length: Z) (larger_length: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 = 0)) (PreH2 : (retval_3 = 0)) (PreH3 : ~((LessPath xs ys 0 0 1 retval retval_2 ))) (PreH4 : (0 <= retval_2)) (PreH5 : (retval_2 < larger_length)) (PreH6 : (DirectedExtremum ys larger_length 1 retval_2 )) (PreH7 : (0 <= retval)) (PreH8 : (retval < smaller_length)) (PreH9 : (DirectedExtremum xs smaller_length (-1) retval )) (PreH10 : (1 <= smaller_length)) (PreH11 : (smaller_length <= 500000)) (PreH12 : (1 <= larger_length)) (PreH13 : (larger_length <= 500000)) (PreH14 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH15 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))),
  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
|--
  “ (0 = 0) ”
  &&  “ ~((LessPath xs ys 0 0 1 (smaller_length - 1 ) (larger_length - 1 ) )) ”
  &&  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
) \/
(
forall (xs: (@list Z)) (ys: (@list Z)) (smaller_length: Z) (larger_length: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 = 0)) (PreH2 : (retval_3 = 0)) (PreH3 : ~((LessPath xs ys 0 0 1 retval retval_2 ))) (PreH4 : (0 <= retval_2)) (PreH5 : (retval_2 < larger_length)) (PreH6 : (DirectedExtremum ys larger_length 1 retval_2 )) (PreH7 : (0 <= retval)) (PreH8 : (retval < smaller_length)) (PreH9 : (DirectedExtremum xs smaller_length (-1) retval )) (PreH10 : (1 <= smaller_length)) (PreH11 : (smaller_length <= 500000)) (PreH12 : (1 <= larger_length)) (PreH13 : (larger_length <= 500000)) (PreH14 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH15 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))),
  TT && emp 
|--
  “ ~((LessPath xs ys 0 0 1 (smaller_length - 1 ) (larger_length - 1 ) )) ”
  &&  emp
).

Definition ordered_expansion_exists_return_wit_3_split_goal_1 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller_length: Z) (larger_length: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 = 0)) (PreH2 : (retval_3 = 0)) (PreH3 : ~((LessPath xs ys 0 0 1 retval retval_2 ))) (PreH4 : (0 <= retval_2)) (PreH5 : (retval_2 < larger_length)) (PreH6 : (DirectedExtremum ys larger_length 1 retval_2 )) (PreH7 : (0 <= retval)) (PreH8 : (retval < smaller_length)) (PreH9 : (DirectedExtremum xs smaller_length (-1) retval )) (PreH10 : (1 <= smaller_length)) (PreH11 : (smaller_length <= 500000)) (PreH12 : (1 <= larger_length)) (PreH13 : (larger_length <= 500000)) (PreH14 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH15 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))),
  ~((LessPath xs ys 0 0 1 (smaller_length - 1 ) (larger_length - 1 ) ))
.

Definition ordered_expansion_exists_partial_solve_wit_1 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller: Z) (larger: Z) (smaller_length: Z) (larger_length: Z)  (PreH1 : (1 <= smaller_length)) (PreH2 : (smaller_length <= 500000)) (PreH3 : (1 <= larger_length)) (PreH4 : (larger_length <= 500000)) (PreH5 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH6 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))),
  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
|--
  “ (1 <= smaller_length) ”
  &&  “ (smaller_length <= 500000) ”
  &&  “ (((-1) * (-1) ) = 1) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000))) ”
  &&  “ (1 <= smaller_length) ”
  &&  “ (smaller_length <= 500000) ”
  &&  “ (1 <= larger_length) ”
  &&  “ (larger_length <= 500000) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000))) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000))) ”
  &&  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
.

Definition ordered_expansion_exists_partial_solve_wit_2 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller: Z) (larger: Z) (smaller_length: Z) (larger_length: Z) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval < smaller_length)) (PreH3 : (DirectedExtremum xs smaller_length (-1) retval )) (PreH4 : (1 <= smaller_length)) (PreH5 : (smaller_length <= 500000)) (PreH6 : (1 <= larger_length)) (PreH7 : (larger_length <= 500000)) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH9 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))),
  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
|--
  “ (1 <= larger_length) ”
  &&  “ (larger_length <= 500000) ”
  &&  “ ((1 * 1 ) = 1) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000))) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval < smaller_length) ”
  &&  “ (DirectedExtremum xs smaller_length (-1) retval ) ”
  &&  “ (1 <= smaller_length) ”
  &&  “ (smaller_length <= 500000) ”
  &&  “ (1 <= larger_length) ”
  &&  “ (larger_length <= 500000) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000))) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000))) ”
  &&  (IntArray.full larger larger_length ys )
  **  (IntArray.full smaller smaller_length xs )
.

Definition ordered_expansion_exists_partial_solve_wit_3 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller: Z) (larger: Z) (smaller_length: Z) (larger_length: Z) (retval: Z) (retval_2: Z)  (PreH1 : (0 <= retval_2)) (PreH2 : (retval_2 < larger_length)) (PreH3 : (DirectedExtremum ys larger_length 1 retval_2 )) (PreH4 : (0 <= retval)) (PreH5 : (retval < smaller_length)) (PreH6 : (DirectedExtremum xs smaller_length (-1) retval )) (PreH7 : (1 <= smaller_length)) (PreH8 : (smaller_length <= 500000)) (PreH9 : (1 <= larger_length)) (PreH10 : (larger_length <= 500000)) (PreH11 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH12 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))),
  (IntArray.full larger larger_length ys )
  **  (IntArray.full smaller smaller_length xs )
|--
  “ (1 <= smaller_length) ”
  &&  “ (smaller_length <= 500000) ”
  &&  “ (1 <= larger_length) ”
  &&  “ (larger_length <= 500000) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000))) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 < smaller_length) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval < smaller_length) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 < larger_length) ”
  &&  “ (0 <= retval_2) ”
  &&  “ (retval_2 < larger_length) ”
  &&  “ ((1 * 1 ) = 1) ”
  &&  “ (0 <= (1 * (retval - 0 ) )) ”
  &&  “ (0 <= (1 * (retval_2 - 0 ) )) ”
  &&  “ (DirectedExtremum xs smaller_length (-1) retval ) ”
  &&  “ (0 <= retval_2) ”
  &&  “ (retval_2 < larger_length) ”
  &&  “ (DirectedExtremum ys larger_length 1 retval_2 ) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval < smaller_length) ”
  &&  “ (DirectedExtremum xs smaller_length (-1) retval ) ”
  &&  “ (1 <= smaller_length) ”
  &&  “ (smaller_length <= 500000) ”
  &&  “ (1 <= larger_length) ”
  &&  “ (larger_length <= 500000) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000))) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000))) ”
  &&  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
.

Definition ordered_expansion_exists_partial_solve_wit_4_pure :=
(
forall (xs: (@list Z)) (ys: (@list Z)) (smaller: Z) (larger: Z) (smaller_length: Z) (larger_length: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_3 = 1)) (PreH3 : (LessPath xs ys 0 0 1 retval retval_2 )) (PreH4 : (0 <= retval_2)) (PreH5 : (retval_2 < larger_length)) (PreH6 : (DirectedExtremum ys larger_length 1 retval_2 )) (PreH7 : (0 <= retval)) (PreH8 : (retval < smaller_length)) (PreH9 : (DirectedExtremum xs smaller_length (-1) retval )) (PreH10 : (1 <= smaller_length)) (PreH11 : (smaller_length <= 500000)) (PreH12 : (1 <= larger_length)) (PreH13 : (larger_length <= 500000)) (PreH14 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH15 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))),
  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
  **  ((( &( "maximum_position" ) )) # Int  |-> retval_2)
  **  ((( &( "minimum_position" ) )) # Int  |-> retval)
  **  ((( &( "smaller" ) )) # Ptr  |-> smaller)
  **  ((( &( "larger" ) )) # Ptr  |-> larger)
  **  ((( &( "smaller_length" ) )) # Int  |-> smaller_length)
  **  ((( &( "larger_length" ) )) # Int  |-> larger_length)
|--
  “ (0 <= ((-1) * (retval_2 - (larger_length - 1 ) ) )) ”
  &&  “ (0 <= ((-1) * (retval - (smaller_length - 1 ) ) )) ”
) \/
(
forall (xs: (@list Z)) (ys: (@list Z)) (smaller: Z) (larger: Z) (smaller_length: Z) (larger_length: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (larger_length <= INT_MAX)) (PreH2 : (smaller_length <= INT_MAX)) (PreH3 : (retval <= INT_MAX)) (PreH4 : (retval_2 <= INT_MAX)) (PreH5 : (larger_length >= INT_MIN)) (PreH6 : (smaller_length >= INT_MIN)) (PreH7 : (retval >= INT_MIN)) (PreH8 : (retval_2 >= INT_MIN)) (PreH9 : (retval_3 <> 0)) (PreH10 : (retval_3 = 1)) (PreH11 : (LessPath xs ys 0 0 1 retval retval_2 )) (PreH12 : (0 <= retval_2)) (PreH13 : (retval_2 < larger_length)) (PreH14 : (DirectedExtremum ys larger_length 1 retval_2 )) (PreH15 : (0 <= retval)) (PreH16 : (retval < smaller_length)) (PreH17 : (DirectedExtremum xs smaller_length (-1) retval )) (PreH18 : (1 <= smaller_length)) (PreH19 : (smaller_length <= 500000)) (PreH20 : (1 <= larger_length)) (PreH21 : (larger_length <= 500000)) (PreH22 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH23 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))),
  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
  **  ((( &( "maximum_position" ) )) # Int  |-> retval_2)
  **  ((( &( "minimum_position" ) )) # Int  |-> retval)
  **  ((( &( "smaller" ) )) # Ptr  |-> smaller)
  **  ((( &( "larger" ) )) # Ptr  |-> larger)
  **  ((( &( "smaller_length" ) )) # Int  |-> smaller_length)
  **  ((( &( "larger_length" ) )) # Int  |-> larger_length)
|--
  “ (0 <= ((-1) * (retval - (smaller_length - 1 ) ) )) ”
  &&  “ (0 <= ((-1) * (retval_2 - (larger_length - 1 ) ) )) ”
).

Definition ordered_expansion_exists_partial_solve_wit_4_pure_split_goal_1 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller: Z) (larger: Z) (smaller_length: Z) (larger_length: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (larger_length <= INT_MAX)) (PreH2 : (smaller_length <= INT_MAX)) (PreH3 : (retval <= INT_MAX)) (PreH4 : (retval_2 <= INT_MAX)) (PreH5 : (larger_length >= INT_MIN)) (PreH6 : (smaller_length >= INT_MIN)) (PreH7 : (retval >= INT_MIN)) (PreH8 : (retval_2 >= INT_MIN)) (PreH9 : (retval_3 <> 0)) (PreH10 : (retval_3 = 1)) (PreH11 : (LessPath xs ys 0 0 1 retval retval_2 )) (PreH12 : (0 <= retval_2)) (PreH13 : (retval_2 < larger_length)) (PreH14 : (DirectedExtremum ys larger_length 1 retval_2 )) (PreH15 : (0 <= retval)) (PreH16 : (retval < smaller_length)) (PreH17 : (DirectedExtremum xs smaller_length (-1) retval )) (PreH18 : (1 <= smaller_length)) (PreH19 : (smaller_length <= 500000)) (PreH20 : (1 <= larger_length)) (PreH21 : (larger_length <= 500000)) (PreH22 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH23 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))),
  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
  **  ((( &( "maximum_position" ) )) # Int  |-> retval_2)
  **  ((( &( "minimum_position" ) )) # Int  |-> retval)
  **  ((( &( "smaller" ) )) # Ptr  |-> smaller)
  **  ((( &( "larger" ) )) # Ptr  |-> larger)
  **  ((( &( "smaller_length" ) )) # Int  |-> smaller_length)
  **  ((( &( "larger_length" ) )) # Int  |-> larger_length)
|--
  “ (0 <= ((-1) * (retval - (smaller_length - 1 ) ) )) ”
.

Definition ordered_expansion_exists_partial_solve_wit_4_pure_split_goal_2 :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller: Z) (larger: Z) (smaller_length: Z) (larger_length: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (larger_length <= INT_MAX)) (PreH2 : (smaller_length <= INT_MAX)) (PreH3 : (retval <= INT_MAX)) (PreH4 : (retval_2 <= INT_MAX)) (PreH5 : (larger_length >= INT_MIN)) (PreH6 : (smaller_length >= INT_MIN)) (PreH7 : (retval >= INT_MIN)) (PreH8 : (retval_2 >= INT_MIN)) (PreH9 : (retval_3 <> 0)) (PreH10 : (retval_3 = 1)) (PreH11 : (LessPath xs ys 0 0 1 retval retval_2 )) (PreH12 : (0 <= retval_2)) (PreH13 : (retval_2 < larger_length)) (PreH14 : (DirectedExtremum ys larger_length 1 retval_2 )) (PreH15 : (0 <= retval)) (PreH16 : (retval < smaller_length)) (PreH17 : (DirectedExtremum xs smaller_length (-1) retval )) (PreH18 : (1 <= smaller_length)) (PreH19 : (smaller_length <= 500000)) (PreH20 : (1 <= larger_length)) (PreH21 : (larger_length <= 500000)) (PreH22 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH23 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))),
  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
  **  ((( &( "maximum_position" ) )) # Int  |-> retval_2)
  **  ((( &( "minimum_position" ) )) # Int  |-> retval)
  **  ((( &( "smaller" ) )) # Ptr  |-> smaller)
  **  ((( &( "larger" ) )) # Ptr  |-> larger)
  **  ((( &( "smaller_length" ) )) # Int  |-> smaller_length)
  **  ((( &( "larger_length" ) )) # Int  |-> larger_length)
|--
  “ (0 <= ((-1) * (retval_2 - (larger_length - 1 ) ) )) ”
.

Definition ordered_expansion_exists_partial_solve_wit_4_aux :=
forall (xs: (@list Z)) (ys: (@list Z)) (smaller: Z) (larger: Z) (smaller_length: Z) (larger_length: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_3 = 1)) (PreH3 : (LessPath xs ys 0 0 1 retval retval_2 )) (PreH4 : (0 <= retval_2)) (PreH5 : (retval_2 < larger_length)) (PreH6 : (DirectedExtremum ys larger_length 1 retval_2 )) (PreH7 : (0 <= retval)) (PreH8 : (retval < smaller_length)) (PreH9 : (DirectedExtremum xs smaller_length (-1) retval )) (PreH10 : (1 <= smaller_length)) (PreH11 : (smaller_length <= 500000)) (PreH12 : (1 <= larger_length)) (PreH13 : (larger_length <= 500000)) (PreH14 : forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH15 : forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))),
  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
|--
  “ (1 <= smaller_length) ”
  &&  “ (smaller_length <= 500000) ”
  &&  “ (1 <= larger_length) ”
  &&  “ (larger_length <= 500000) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000))) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000))) ”
  &&  “ (0 <= (smaller_length - 1 )) ”
  &&  “ ((smaller_length - 1 ) < smaller_length) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval < smaller_length) ”
  &&  “ (0 <= (larger_length - 1 )) ”
  &&  “ ((larger_length - 1 ) < larger_length) ”
  &&  “ (0 <= retval_2) ”
  &&  “ (retval_2 < larger_length) ”
  &&  “ (((-1) * (-1) ) = 1) ”
  &&  “ (0 <= ((-1) * (retval - (smaller_length - 1 ) ) )) ”
  &&  “ (0 <= ((-1) * (retval_2 - (larger_length - 1 ) ) )) ”
  &&  “ (DirectedExtremum xs smaller_length (-1) retval ) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_3 = 1) ”
  &&  “ (LessPath xs ys 0 0 1 retval retval_2 ) ”
  &&  “ (0 <= retval_2) ”
  &&  “ (retval_2 < larger_length) ”
  &&  “ (DirectedExtremum ys larger_length 1 retval_2 ) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval < smaller_length) ”
  &&  “ (DirectedExtremum xs smaller_length (-1) retval ) ”
  &&  “ (1 <= smaller_length) ”
  &&  “ (smaller_length <= 500000) ”
  &&  “ (1 <= larger_length) ”
  &&  “ (larger_length <= 500000) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000))) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000))) ”
  &&  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )
.

Definition ordered_expansion_exists_partial_solve_wit_4 := ordered_expansion_exists_partial_solve_wit_4_pure -> ordered_expansion_exists_partial_solve_wit_4_aux.

(*----- Function expansion_exists -----*)

Definition expansion_exists_safety_wit_1 :=
forall (xs: (@list Z)) (ys: (@list Z)) (left: Z) (right: Z) (left_length: Z) (right_length: Z)  (PreH1 : (1 <= left_length)) (PreH2 : (left_length <= 500000)) (PreH3 : (1 <= right_length)) (PreH4 : (right_length <= 500000)) (PreH5 : forall (index : Z), (((0 <= index) /\ (index < left_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH6 : forall (index : Z), (((0 <= index) /\ (index < right_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))),
  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "left_length" ) )) # Int  |-> left_length)
  **  ((( &( "right_length" ) )) # Int  |-> right_length)
  **  (IntArray.full left left_length xs )
  **  (IntArray.full right right_length ys )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition expansion_exists_safety_wit_2 :=
forall (xs: (@list Z)) (ys: (@list Z)) (left: Z) (right: Z) (left_length: Z) (right_length: Z)  (PreH1 : (1 <= left_length)) (PreH2 : (left_length <= 500000)) (PreH3 : (1 <= right_length)) (PreH4 : (right_length <= 500000)) (PreH5 : forall (index : Z), (((0 <= index) /\ (index < left_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH6 : forall (index : Z), (((0 <= index) /\ (index < right_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))),
  (IntArray.full left left_length xs )
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "left_length" ) )) # Int  |-> left_length)
  **  ((( &( "right_length" ) )) # Int  |-> right_length)
  **  (IntArray.full right right_length ys )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition expansion_exists_safety_wit_3 :=
forall (xs: (@list Z)) (ys: (@list Z)) (left: Z) (right: Z) (left_length: Z) (right_length: Z)  (PreH1 : ((Znth 0 xs 0) >= (Znth 0 ys 0))) (PreH2 : (1 <= left_length)) (PreH3 : (left_length <= 500000)) (PreH4 : (1 <= right_length)) (PreH5 : (right_length <= 500000)) (PreH6 : forall (index : Z), (((0 <= index) /\ (index < left_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH7 : forall (index : Z), (((0 <= index) /\ (index < right_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))),
  (IntArray.full right right_length ys )
  **  (IntArray.full left left_length xs )
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "left_length" ) )) # Int  |-> left_length)
  **  ((( &( "right_length" ) )) # Int  |-> right_length)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition expansion_exists_safety_wit_4 :=
forall (xs: (@list Z)) (ys: (@list Z)) (left: Z) (right: Z) (left_length: Z) (right_length: Z)  (PreH1 : ((Znth 0 xs 0) >= (Znth 0 ys 0))) (PreH2 : (1 <= left_length)) (PreH3 : (left_length <= 500000)) (PreH4 : (1 <= right_length)) (PreH5 : (right_length <= 500000)) (PreH6 : forall (index : Z), (((0 <= index) /\ (index < left_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH7 : forall (index : Z), (((0 <= index) /\ (index < right_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))),
  (IntArray.full right right_length ys )
  **  (IntArray.full left left_length xs )
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "left_length" ) )) # Int  |-> left_length)
  **  ((( &( "right_length" ) )) # Int  |-> right_length)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition expansion_exists_safety_wit_5 :=
forall (xs: (@list Z)) (ys: (@list Z)) (left: Z) (right: Z) (left_length: Z) (right_length: Z)  (PreH1 : ((Znth 0 ys 0) >= (Znth 0 xs 0))) (PreH2 : ((Znth 0 xs 0) >= (Znth 0 ys 0))) (PreH3 : (1 <= left_length)) (PreH4 : (left_length <= 500000)) (PreH5 : (1 <= right_length)) (PreH6 : (right_length <= 500000)) (PreH7 : forall (index : Z), (((0 <= index) /\ (index < left_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < right_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))),
  (IntArray.full left left_length xs )
  **  (IntArray.full right right_length ys )
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "left_length" ) )) # Int  |-> left_length)
  **  ((( &( "right_length" ) )) # Int  |-> right_length)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition expansion_exists_return_wit_1 :=
(
forall (xs: (@list Z)) (ys: (@list Z)) (left: Z) (right: Z) (left_length: Z) (right_length: Z)  (PreH1 : ((Znth 0 ys 0) >= (Znth 0 xs 0))) (PreH2 : ((Znth 0 xs 0) >= (Znth 0 ys 0))) (PreH3 : (1 <= left_length)) (PreH4 : (left_length <= 500000)) (PreH5 : (1 <= right_length)) (PreH6 : (right_length <= 500000)) (PreH7 : forall (index : Z), (((0 <= index) /\ (index < left_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < right_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))),
  (IntArray.full left left_length xs )
  **  (IntArray.full right right_length ys )
|--
  “ (0 = 0) ”
  &&  “ ~((ConstantSignExpansion xs ys )) ”
  &&  (IntArray.full left left_length xs )
  **  (IntArray.full right right_length ys )
) \/
(
forall (xs: (@list Z)) (ys: (@list Z)) (left_length: Z) (right_length: Z)  (PreH1 : ((Znth 0 ys 0) >= (Znth 0 xs 0))) (PreH2 : ((Znth 0 xs 0) >= (Znth 0 ys 0))) (PreH3 : (1 <= left_length)) (PreH4 : (left_length <= 500000)) (PreH5 : (1 <= right_length)) (PreH6 : (right_length <= 500000)) (PreH7 : forall (index : Z), (((0 <= index) /\ (index < left_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < right_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))),
  TT && emp 
|--
  “ ~((ConstantSignExpansion xs ys )) ”
  &&  emp
).

Definition expansion_exists_return_wit_1_split_goal_1 :=
forall (xs: (@list Z)) (ys: (@list Z)) (left_length: Z) (right_length: Z)  (PreH1 : ((Znth 0 ys 0) >= (Znth 0 xs 0))) (PreH2 : ((Znth 0 xs 0) >= (Znth 0 ys 0))) (PreH3 : (1 <= left_length)) (PreH4 : (left_length <= 500000)) (PreH5 : (1 <= right_length)) (PreH6 : (right_length <= 500000)) (PreH7 : forall (index : Z), (((0 <= index) /\ (index < left_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < right_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))),
  ~((ConstantSignExpansion xs ys ))
.

Definition expansion_exists_return_wit_2 :=
(
forall (xs: (@list Z)) (ys: (@list Z)) (left: Z) (right: Z) (left_length: Z) (right_length: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : ~((LessPath ys xs 0 0 1 (right_length - 1 ) (left_length - 1 ) ))) (PreH3 : ((Znth 0 ys 0) < (Znth 0 xs 0))) (PreH4 : ((Znth 0 xs 0) >= (Znth 0 ys 0))) (PreH5 : (1 <= left_length)) (PreH6 : (left_length <= 500000)) (PreH7 : (1 <= right_length)) (PreH8 : (right_length <= 500000)) (PreH9 : forall (index : Z), (((0 <= index) /\ (index < left_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH10 : forall (index : Z), (((0 <= index) /\ (index < right_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))),
  (IntArray.full right right_length ys )
  **  (IntArray.full left left_length xs )
|--
  “ (retval = 0) ”
  &&  “ ~((ConstantSignExpansion xs ys )) ”
  &&  (IntArray.full left left_length xs )
  **  (IntArray.full right right_length ys )
) \/
(
forall (xs: (@list Z)) (ys: (@list Z)) (left_length: Z) (right_length: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : ~((LessPath ys xs 0 0 1 (right_length - 1 ) (left_length - 1 ) ))) (PreH3 : ((Znth 0 ys 0) < (Znth 0 xs 0))) (PreH4 : ((Znth 0 xs 0) >= (Znth 0 ys 0))) (PreH5 : (1 <= left_length)) (PreH6 : (left_length <= 500000)) (PreH7 : (1 <= right_length)) (PreH8 : (right_length <= 500000)) (PreH9 : forall (index : Z), (((0 <= index) /\ (index < left_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH10 : forall (index : Z), (((0 <= index) /\ (index < right_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))),
  TT && emp 
|--
  “ ~((ConstantSignExpansion xs ys )) ”
  &&  emp
).

Definition expansion_exists_return_wit_2_split_goal_1 :=
forall (xs: (@list Z)) (ys: (@list Z)) (left_length: Z) (right_length: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : ~((LessPath ys xs 0 0 1 (right_length - 1 ) (left_length - 1 ) ))) (PreH3 : ((Znth 0 ys 0) < (Znth 0 xs 0))) (PreH4 : ((Znth 0 xs 0) >= (Znth 0 ys 0))) (PreH5 : (1 <= left_length)) (PreH6 : (left_length <= 500000)) (PreH7 : (1 <= right_length)) (PreH8 : (right_length <= 500000)) (PreH9 : forall (index : Z), (((0 <= index) /\ (index < left_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH10 : forall (index : Z), (((0 <= index) /\ (index < right_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))),
  ~((ConstantSignExpansion xs ys ))
.

Definition expansion_exists_return_wit_3 :=
(
forall (xs: (@list Z)) (ys: (@list Z)) (left: Z) (right: Z) (left_length: Z) (right_length: Z) (retval: Z)  (PreH1 : (retval = 1)) (PreH2 : (LessPath ys xs 0 0 1 (right_length - 1 ) (left_length - 1 ) )) (PreH3 : ((Znth 0 ys 0) < (Znth 0 xs 0))) (PreH4 : ((Znth 0 xs 0) >= (Znth 0 ys 0))) (PreH5 : (1 <= left_length)) (PreH6 : (left_length <= 500000)) (PreH7 : (1 <= right_length)) (PreH8 : (right_length <= 500000)) (PreH9 : forall (index : Z), (((0 <= index) /\ (index < left_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH10 : forall (index : Z), (((0 <= index) /\ (index < right_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))),
  (IntArray.full right right_length ys )
  **  (IntArray.full left left_length xs )
|--
  “ (retval = 1) ”
  &&  “ (ConstantSignExpansion xs ys ) ”
  &&  (IntArray.full left left_length xs )
  **  (IntArray.full right right_length ys )
) \/
(
forall (xs: (@list Z)) (ys: (@list Z)) (left_length: Z) (right_length: Z) (retval: Z)  (PreH1 : (retval = 1)) (PreH2 : (LessPath ys xs 0 0 1 (right_length - 1 ) (left_length - 1 ) )) (PreH3 : ((Znth 0 ys 0) < (Znth 0 xs 0))) (PreH4 : ((Znth 0 xs 0) >= (Znth 0 ys 0))) (PreH5 : (1 <= left_length)) (PreH6 : (left_length <= 500000)) (PreH7 : (1 <= right_length)) (PreH8 : (right_length <= 500000)) (PreH9 : forall (index : Z), (((0 <= index) /\ (index < left_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH10 : forall (index : Z), (((0 <= index) /\ (index < right_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))),
  TT && emp 
|--
  “ (ConstantSignExpansion xs ys ) ”
  &&  emp
).

Definition expansion_exists_return_wit_3_split_goal_1 :=
forall (xs: (@list Z)) (ys: (@list Z)) (left_length: Z) (right_length: Z) (retval: Z)  (PreH1 : (retval = 1)) (PreH2 : (LessPath ys xs 0 0 1 (right_length - 1 ) (left_length - 1 ) )) (PreH3 : ((Znth 0 ys 0) < (Znth 0 xs 0))) (PreH4 : ((Znth 0 xs 0) >= (Znth 0 ys 0))) (PreH5 : (1 <= left_length)) (PreH6 : (left_length <= 500000)) (PreH7 : (1 <= right_length)) (PreH8 : (right_length <= 500000)) (PreH9 : forall (index : Z), (((0 <= index) /\ (index < left_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH10 : forall (index : Z), (((0 <= index) /\ (index < right_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))),
  (ConstantSignExpansion xs ys )
.

Definition expansion_exists_return_wit_4 :=
(
forall (xs: (@list Z)) (ys: (@list Z)) (left: Z) (right: Z) (left_length: Z) (right_length: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : ~((LessPath xs ys 0 0 1 (left_length - 1 ) (right_length - 1 ) ))) (PreH3 : ((Znth 0 xs 0) < (Znth 0 ys 0))) (PreH4 : (1 <= left_length)) (PreH5 : (left_length <= 500000)) (PreH6 : (1 <= right_length)) (PreH7 : (right_length <= 500000)) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < left_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH9 : forall (index : Z), (((0 <= index) /\ (index < right_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))),
  (IntArray.full left left_length xs )
  **  (IntArray.full right right_length ys )
|--
  “ (retval = 0) ”
  &&  “ ~((ConstantSignExpansion xs ys )) ”
  &&  (IntArray.full left left_length xs )
  **  (IntArray.full right right_length ys )
) \/
(
forall (xs: (@list Z)) (ys: (@list Z)) (left_length: Z) (right_length: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : ~((LessPath xs ys 0 0 1 (left_length - 1 ) (right_length - 1 ) ))) (PreH3 : ((Znth 0 xs 0) < (Znth 0 ys 0))) (PreH4 : (1 <= left_length)) (PreH5 : (left_length <= 500000)) (PreH6 : (1 <= right_length)) (PreH7 : (right_length <= 500000)) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < left_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH9 : forall (index : Z), (((0 <= index) /\ (index < right_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))),
  TT && emp 
|--
  “ ~((ConstantSignExpansion xs ys )) ”
  &&  emp
).

Definition expansion_exists_return_wit_4_split_goal_1 :=
forall (xs: (@list Z)) (ys: (@list Z)) (left_length: Z) (right_length: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : ~((LessPath xs ys 0 0 1 (left_length - 1 ) (right_length - 1 ) ))) (PreH3 : ((Znth 0 xs 0) < (Znth 0 ys 0))) (PreH4 : (1 <= left_length)) (PreH5 : (left_length <= 500000)) (PreH6 : (1 <= right_length)) (PreH7 : (right_length <= 500000)) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < left_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH9 : forall (index : Z), (((0 <= index) /\ (index < right_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))),
  ~((ConstantSignExpansion xs ys ))
.

Definition expansion_exists_return_wit_5 :=
(
forall (xs: (@list Z)) (ys: (@list Z)) (left: Z) (right: Z) (left_length: Z) (right_length: Z) (retval: Z)  (PreH1 : (retval = 1)) (PreH2 : (LessPath xs ys 0 0 1 (left_length - 1 ) (right_length - 1 ) )) (PreH3 : ((Znth 0 xs 0) < (Znth 0 ys 0))) (PreH4 : (1 <= left_length)) (PreH5 : (left_length <= 500000)) (PreH6 : (1 <= right_length)) (PreH7 : (right_length <= 500000)) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < left_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH9 : forall (index : Z), (((0 <= index) /\ (index < right_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))),
  (IntArray.full left left_length xs )
  **  (IntArray.full right right_length ys )
|--
  “ (retval = 1) ”
  &&  “ (ConstantSignExpansion xs ys ) ”
  &&  (IntArray.full left left_length xs )
  **  (IntArray.full right right_length ys )
) \/
(
forall (xs: (@list Z)) (ys: (@list Z)) (left_length: Z) (right_length: Z) (retval: Z)  (PreH1 : (retval = 1)) (PreH2 : (LessPath xs ys 0 0 1 (left_length - 1 ) (right_length - 1 ) )) (PreH3 : ((Znth 0 xs 0) < (Znth 0 ys 0))) (PreH4 : (1 <= left_length)) (PreH5 : (left_length <= 500000)) (PreH6 : (1 <= right_length)) (PreH7 : (right_length <= 500000)) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < left_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH9 : forall (index : Z), (((0 <= index) /\ (index < right_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))),
  TT && emp 
|--
  “ (ConstantSignExpansion xs ys ) ”
  &&  emp
).

Definition expansion_exists_return_wit_5_split_goal_1 :=
forall (xs: (@list Z)) (ys: (@list Z)) (left_length: Z) (right_length: Z) (retval: Z)  (PreH1 : (retval = 1)) (PreH2 : (LessPath xs ys 0 0 1 (left_length - 1 ) (right_length - 1 ) )) (PreH3 : ((Znth 0 xs 0) < (Znth 0 ys 0))) (PreH4 : (1 <= left_length)) (PreH5 : (left_length <= 500000)) (PreH6 : (1 <= right_length)) (PreH7 : (right_length <= 500000)) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < left_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH9 : forall (index : Z), (((0 <= index) /\ (index < right_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))),
  (ConstantSignExpansion xs ys )
.

Definition expansion_exists_partial_solve_wit_1 :=
forall (xs: (@list Z)) (ys: (@list Z)) (left: Z) (right: Z) (left_length: Z) (right_length: Z)  (PreH1 : (1 <= left_length)) (PreH2 : (left_length <= 500000)) (PreH3 : (1 <= right_length)) (PreH4 : (right_length <= 500000)) (PreH5 : forall (index : Z), (((0 <= index) /\ (index < left_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH6 : forall (index : Z), (((0 <= index) /\ (index < right_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))),
  (IntArray.full left left_length xs )
  **  (IntArray.full right right_length ys )
|--
  “ (1 <= left_length) ”
  &&  “ (left_length <= 500000) ”
  &&  “ (1 <= right_length) ”
  &&  “ (right_length <= 500000) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < left_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000))) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < right_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000))) ”
  &&  (((left + (0 * sizeof(INT)))) # Int  |-> (Znth 0 xs 0))
  **  (IntArray.missing_i left 0 0 left_length xs )
  **  (IntArray.full right right_length ys )
.

Definition expansion_exists_partial_solve_wit_2 :=
forall (xs: (@list Z)) (ys: (@list Z)) (left: Z) (right: Z) (left_length: Z) (right_length: Z)  (PreH1 : (1 <= left_length)) (PreH2 : (left_length <= 500000)) (PreH3 : (1 <= right_length)) (PreH4 : (right_length <= 500000)) (PreH5 : forall (index : Z), (((0 <= index) /\ (index < left_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH6 : forall (index : Z), (((0 <= index) /\ (index < right_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))),
  (IntArray.full left left_length xs )
  **  (IntArray.full right right_length ys )
|--
  “ (1 <= left_length) ”
  &&  “ (left_length <= 500000) ”
  &&  “ (1 <= right_length) ”
  &&  “ (right_length <= 500000) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < left_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000))) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < right_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000))) ”
  &&  (((right + (0 * sizeof(INT)))) # Int  |-> (Znth 0 ys 0))
  **  (IntArray.missing_i right 0 0 right_length ys )
  **  (IntArray.full left left_length xs )
.

Definition expansion_exists_partial_solve_wit_3 :=
forall (xs: (@list Z)) (ys: (@list Z)) (left: Z) (right: Z) (left_length: Z) (right_length: Z)  (PreH1 : ((Znth 0 xs 0) < (Znth 0 ys 0))) (PreH2 : (1 <= left_length)) (PreH3 : (left_length <= 500000)) (PreH4 : (1 <= right_length)) (PreH5 : (right_length <= 500000)) (PreH6 : forall (index : Z), (((0 <= index) /\ (index < left_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH7 : forall (index : Z), (((0 <= index) /\ (index < right_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))),
  (IntArray.full right right_length ys )
  **  (IntArray.full left left_length xs )
|--
  “ (1 <= left_length) ”
  &&  “ (left_length <= 500000) ”
  &&  “ (1 <= right_length) ”
  &&  “ (right_length <= 500000) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < left_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000))) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < right_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000))) ”
  &&  “ ((Znth 0 xs 0) < (Znth 0 ys 0)) ”
  &&  “ (1 <= left_length) ”
  &&  “ (left_length <= 500000) ”
  &&  “ (1 <= right_length) ”
  &&  “ (right_length <= 500000) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < left_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000))) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < right_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000))) ”
  &&  (IntArray.full left left_length xs )
  **  (IntArray.full right right_length ys )
.

Definition expansion_exists_partial_solve_wit_4 :=
forall (xs: (@list Z)) (ys: (@list Z)) (left: Z) (right: Z) (left_length: Z) (right_length: Z)  (PreH1 : ((Znth 0 xs 0) >= (Znth 0 ys 0))) (PreH2 : (1 <= left_length)) (PreH3 : (left_length <= 500000)) (PreH4 : (1 <= right_length)) (PreH5 : (right_length <= 500000)) (PreH6 : forall (index : Z), (((0 <= index) /\ (index < left_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH7 : forall (index : Z), (((0 <= index) /\ (index < right_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))),
  (IntArray.full right right_length ys )
  **  (IntArray.full left left_length xs )
|--
  “ ((Znth 0 xs 0) >= (Znth 0 ys 0)) ”
  &&  “ (1 <= left_length) ”
  &&  “ (left_length <= 500000) ”
  &&  “ (1 <= right_length) ”
  &&  “ (right_length <= 500000) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < left_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000))) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < right_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000))) ”
  &&  (((right + (0 * sizeof(INT)))) # Int  |-> (Znth 0 ys 0))
  **  (IntArray.missing_i right 0 0 right_length ys )
  **  (IntArray.full left left_length xs )
.

Definition expansion_exists_partial_solve_wit_5 :=
forall (xs: (@list Z)) (ys: (@list Z)) (left: Z) (right: Z) (left_length: Z) (right_length: Z)  (PreH1 : ((Znth 0 xs 0) >= (Znth 0 ys 0))) (PreH2 : (1 <= left_length)) (PreH3 : (left_length <= 500000)) (PreH4 : (1 <= right_length)) (PreH5 : (right_length <= 500000)) (PreH6 : forall (index : Z), (((0 <= index) /\ (index < left_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH7 : forall (index : Z), (((0 <= index) /\ (index < right_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))),
  (IntArray.full right right_length ys )
  **  (IntArray.full left left_length xs )
|--
  “ ((Znth 0 xs 0) >= (Znth 0 ys 0)) ”
  &&  “ (1 <= left_length) ”
  &&  “ (left_length <= 500000) ”
  &&  “ (1 <= right_length) ”
  &&  “ (right_length <= 500000) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < left_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000))) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < right_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000))) ”
  &&  (((left + (0 * sizeof(INT)))) # Int  |-> (Znth 0 xs 0))
  **  (IntArray.missing_i left 0 0 left_length xs )
  **  (IntArray.full right right_length ys )
.

Definition expansion_exists_partial_solve_wit_6 :=
forall (xs: (@list Z)) (ys: (@list Z)) (left: Z) (right: Z) (left_length: Z) (right_length: Z)  (PreH1 : ((Znth 0 ys 0) < (Znth 0 xs 0))) (PreH2 : ((Znth 0 xs 0) >= (Znth 0 ys 0))) (PreH3 : (1 <= left_length)) (PreH4 : (left_length <= 500000)) (PreH5 : (1 <= right_length)) (PreH6 : (right_length <= 500000)) (PreH7 : forall (index : Z), (((0 <= index) /\ (index < left_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000)))) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < right_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000)))),
  (IntArray.full left left_length xs )
  **  (IntArray.full right right_length ys )
|--
  “ (1 <= right_length) ”
  &&  “ (right_length <= 500000) ”
  &&  “ (1 <= left_length) ”
  &&  “ (left_length <= 500000) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < right_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000))) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < left_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000))) ”
  &&  “ ((Znth 0 ys 0) < (Znth 0 xs 0)) ”
  &&  “ ((Znth 0 xs 0) >= (Znth 0 ys 0)) ”
  &&  “ (1 <= left_length) ”
  &&  “ (left_length <= 500000) ”
  &&  “ (1 <= right_length) ”
  &&  “ (right_length <= 500000) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < left_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000))) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < right_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000))) ”
  &&  (IntArray.full right right_length ys )
  **  (IntArray.full left left_length xs )
.

Module Type VC_Correct.


Axiom proof_of_extreme_position_safety_wit_1 : extreme_position_safety_wit_1.
Axiom proof_of_extreme_position_safety_wit_2 : extreme_position_safety_wit_2.
Axiom proof_of_extreme_position_safety_wit_3 : extreme_position_safety_wit_3.
Axiom proof_of_extreme_position_safety_wit_4 : extreme_position_safety_wit_4.
Axiom proof_of_extreme_position_safety_wit_5 : extreme_position_safety_wit_5.
Axiom proof_of_extreme_position_safety_wit_6 : extreme_position_safety_wit_6.
Axiom proof_of_extreme_position_safety_wit_7 : extreme_position_safety_wit_7.
Axiom proof_of_extreme_position_safety_wit_8 : extreme_position_safety_wit_8.
Axiom proof_of_extreme_position_safety_wit_9 : extreme_position_safety_wit_9.
Axiom proof_of_extreme_position_entail_wit_1 : extreme_position_entail_wit_1.
Axiom proof_of_extreme_position_entail_wit_2_1 : extreme_position_entail_wit_2_1.
Axiom proof_of_extreme_position_entail_wit_2_2 : extreme_position_entail_wit_2_2.
Axiom proof_of_extreme_position_return_wit_1 : extreme_position_return_wit_1.
Axiom proof_of_extreme_position_partial_solve_wit_1 : extreme_position_partial_solve_wit_1.
Axiom proof_of_extreme_position_partial_solve_wit_2 : extreme_position_partial_solve_wit_2.
Axiom proof_of_scan_less_path_safety_wit_1 : scan_less_path_safety_wit_1.
Axiom proof_of_scan_less_path_safety_wit_2 : scan_less_path_safety_wit_2.
Axiom proof_of_scan_less_path_safety_wit_3 : scan_less_path_safety_wit_3.
Axiom proof_of_scan_less_path_safety_wit_4 : scan_less_path_safety_wit_4.
Axiom proof_of_scan_less_path_safety_wit_5 : scan_less_path_safety_wit_5.
Axiom proof_of_scan_less_path_safety_wit_6 : scan_less_path_safety_wit_6.
Axiom proof_of_scan_less_path_safety_wit_7 : scan_less_path_safety_wit_7.
Axiom proof_of_scan_less_path_safety_wit_8 : scan_less_path_safety_wit_8.
Axiom proof_of_scan_less_path_safety_wit_9 : scan_less_path_safety_wit_9.
Axiom proof_of_scan_less_path_safety_wit_10 : scan_less_path_safety_wit_10.
Axiom proof_of_scan_less_path_safety_wit_11 : scan_less_path_safety_wit_11.
Axiom proof_of_scan_less_path_safety_wit_12 : scan_less_path_safety_wit_12.
Axiom proof_of_scan_less_path_safety_wit_13 : scan_less_path_safety_wit_13.
Axiom proof_of_scan_less_path_safety_wit_14 : scan_less_path_safety_wit_14.
Axiom proof_of_scan_less_path_safety_wit_15 : scan_less_path_safety_wit_15.
Axiom proof_of_scan_less_path_safety_wit_16 : scan_less_path_safety_wit_16.
Axiom proof_of_scan_less_path_safety_wit_17 : scan_less_path_safety_wit_17.
Axiom proof_of_scan_less_path_safety_wit_18 : scan_less_path_safety_wit_18.
Axiom proof_of_scan_less_path_safety_wit_19 : scan_less_path_safety_wit_19.
Axiom proof_of_scan_less_path_safety_wit_20 : scan_less_path_safety_wit_20.
Axiom proof_of_scan_less_path_safety_wit_21 : scan_less_path_safety_wit_21.
Axiom proof_of_scan_less_path_safety_wit_22 : scan_less_path_safety_wit_22.
Axiom proof_of_scan_less_path_safety_wit_23 : scan_less_path_safety_wit_23.
Axiom proof_of_scan_less_path_safety_wit_24 : scan_less_path_safety_wit_24.
Axiom proof_of_scan_less_path_safety_wit_25 : scan_less_path_safety_wit_25.
Axiom proof_of_scan_less_path_safety_wit_26 : scan_less_path_safety_wit_26.
Axiom proof_of_scan_less_path_safety_wit_27 : scan_less_path_safety_wit_27.
Axiom proof_of_scan_less_path_safety_wit_28 : scan_less_path_safety_wit_28.
Axiom proof_of_scan_less_path_safety_wit_29 : scan_less_path_safety_wit_29.
Axiom proof_of_scan_less_path_safety_wit_30 : scan_less_path_safety_wit_30.
Axiom proof_of_scan_less_path_safety_wit_31 : scan_less_path_safety_wit_31.
Axiom proof_of_scan_less_path_safety_wit_32 : scan_less_path_safety_wit_32.
Axiom proof_of_scan_less_path_safety_wit_33 : scan_less_path_safety_wit_33.
Axiom proof_of_scan_less_path_safety_wit_34 : scan_less_path_safety_wit_34.
Axiom proof_of_scan_less_path_safety_wit_35 : scan_less_path_safety_wit_35.
Axiom proof_of_scan_less_path_safety_wit_36 : scan_less_path_safety_wit_36.
Axiom proof_of_scan_less_path_safety_wit_37 : scan_less_path_safety_wit_37.
Axiom proof_of_scan_less_path_safety_wit_38 : scan_less_path_safety_wit_38.
Axiom proof_of_scan_less_path_safety_wit_39 : scan_less_path_safety_wit_39.
Axiom proof_of_scan_less_path_safety_wit_40 : scan_less_path_safety_wit_40.
Axiom proof_of_scan_less_path_safety_wit_41 : scan_less_path_safety_wit_41.
Axiom proof_of_scan_less_path_safety_wit_42 : scan_less_path_safety_wit_42.
Axiom proof_of_scan_less_path_safety_wit_43 : scan_less_path_safety_wit_43.
Axiom proof_of_scan_less_path_safety_wit_44 : scan_less_path_safety_wit_44.
Axiom proof_of_scan_less_path_safety_wit_45 : scan_less_path_safety_wit_45.
Axiom proof_of_scan_less_path_safety_wit_46 : scan_less_path_safety_wit_46.
Axiom proof_of_scan_less_path_safety_wit_47 : scan_less_path_safety_wit_47.
Axiom proof_of_scan_less_path_safety_wit_48 : scan_less_path_safety_wit_48.
Axiom proof_of_scan_less_path_safety_wit_49 : scan_less_path_safety_wit_49.
Axiom proof_of_scan_less_path_safety_wit_50 : scan_less_path_safety_wit_50.
Axiom proof_of_scan_less_path_safety_wit_51 : scan_less_path_safety_wit_51.
Axiom proof_of_scan_less_path_safety_wit_52 : scan_less_path_safety_wit_52.
Axiom proof_of_scan_less_path_entail_wit_1 : scan_less_path_entail_wit_1.
Axiom proof_of_scan_less_path_entail_wit_2_1 : scan_less_path_entail_wit_2_1.
Axiom proof_of_scan_less_path_entail_wit_2_2 : scan_less_path_entail_wit_2_2.
Axiom proof_of_scan_less_path_entail_wit_2_3 : scan_less_path_entail_wit_2_3.
Axiom proof_of_scan_less_path_entail_wit_2_4 : scan_less_path_entail_wit_2_4.
Axiom proof_of_scan_less_path_entail_wit_2_5 : scan_less_path_entail_wit_2_5.
Axiom proof_of_scan_less_path_entail_wit_2_6 : scan_less_path_entail_wit_2_6.
Axiom proof_of_scan_less_path_entail_wit_2_7 : scan_less_path_entail_wit_2_7.
Axiom proof_of_scan_less_path_entail_wit_2_8 : scan_less_path_entail_wit_2_8.
Axiom proof_of_scan_less_path_entail_wit_3_1 : scan_less_path_entail_wit_3_1.
Axiom proof_of_scan_less_path_entail_wit_3_2 : scan_less_path_entail_wit_3_2.
Axiom proof_of_scan_less_path_entail_wit_3_3 : scan_less_path_entail_wit_3_3.
Axiom proof_of_scan_less_path_entail_wit_3_4 : scan_less_path_entail_wit_3_4.
Axiom proof_of_scan_less_path_entail_wit_4_1 : scan_less_path_entail_wit_4_1.
Axiom proof_of_scan_less_path_entail_wit_4_2 : scan_less_path_entail_wit_4_2.
Axiom proof_of_scan_less_path_entail_wit_4_3 : scan_less_path_entail_wit_4_3.
Axiom proof_of_scan_less_path_entail_wit_4_4 : scan_less_path_entail_wit_4_4.
Axiom proof_of_scan_less_path_entail_wit_4_5 : scan_less_path_entail_wit_4_5.
Axiom proof_of_scan_less_path_entail_wit_4_6 : scan_less_path_entail_wit_4_6.
Axiom proof_of_scan_less_path_entail_wit_4_7 : scan_less_path_entail_wit_4_7.
Axiom proof_of_scan_less_path_entail_wit_4_8 : scan_less_path_entail_wit_4_8.
Axiom proof_of_scan_less_path_entail_wit_4_9 : scan_less_path_entail_wit_4_9.
Axiom proof_of_scan_less_path_entail_wit_4_10 : scan_less_path_entail_wit_4_10.
Axiom proof_of_scan_less_path_entail_wit_4_11 : scan_less_path_entail_wit_4_11.
Axiom proof_of_scan_less_path_entail_wit_4_12 : scan_less_path_entail_wit_4_12.
Axiom proof_of_scan_less_path_return_wit_1 : scan_less_path_return_wit_1.
Axiom proof_of_scan_less_path_return_wit_2 : scan_less_path_return_wit_2.
Axiom proof_of_scan_less_path_return_wit_3 : scan_less_path_return_wit_3.
Axiom proof_of_scan_less_path_return_wit_4 : scan_less_path_return_wit_4.
Axiom proof_of_scan_less_path_return_wit_5 : scan_less_path_return_wit_5.
Axiom proof_of_scan_less_path_return_wit_6 : scan_less_path_return_wit_6.
Axiom proof_of_scan_less_path_return_wit_7 : scan_less_path_return_wit_7.
Axiom proof_of_scan_less_path_return_wit_8 : scan_less_path_return_wit_8.
Axiom proof_of_scan_less_path_return_wit_9 : scan_less_path_return_wit_9.
Axiom proof_of_scan_less_path_return_wit_10 : scan_less_path_return_wit_10.
Axiom proof_of_scan_less_path_return_wit_11 : scan_less_path_return_wit_11.
Axiom proof_of_scan_less_path_return_wit_12 : scan_less_path_return_wit_12.
Axiom proof_of_scan_less_path_return_wit_13 : scan_less_path_return_wit_13.
Axiom proof_of_scan_less_path_return_wit_14 : scan_less_path_return_wit_14.
Axiom proof_of_scan_less_path_return_wit_15 : scan_less_path_return_wit_15.
Axiom proof_of_scan_less_path_return_wit_16 : scan_less_path_return_wit_16.
Axiom proof_of_scan_less_path_return_wit_17 : scan_less_path_return_wit_17.
Axiom proof_of_scan_less_path_return_wit_18 : scan_less_path_return_wit_18.
Axiom proof_of_scan_less_path_return_wit_19 : scan_less_path_return_wit_19.
Axiom proof_of_scan_less_path_return_wit_20 : scan_less_path_return_wit_20.
Axiom proof_of_scan_less_path_return_wit_21 : scan_less_path_return_wit_21.
Axiom proof_of_scan_less_path_partial_solve_wit_1 : scan_less_path_partial_solve_wit_1.
Axiom proof_of_scan_less_path_partial_solve_wit_2 : scan_less_path_partial_solve_wit_2.
Axiom proof_of_scan_less_path_partial_solve_wit_3 : scan_less_path_partial_solve_wit_3.
Axiom proof_of_scan_less_path_partial_solve_wit_4 : scan_less_path_partial_solve_wit_4.
Axiom proof_of_scan_less_path_partial_solve_wit_5 : scan_less_path_partial_solve_wit_5.
Axiom proof_of_scan_less_path_partial_solve_wit_6 : scan_less_path_partial_solve_wit_6.
Axiom proof_of_scan_less_path_partial_solve_wit_7 : scan_less_path_partial_solve_wit_7.
Axiom proof_of_scan_less_path_partial_solve_wit_8 : scan_less_path_partial_solve_wit_8.
Axiom proof_of_scan_less_path_partial_solve_wit_9 : scan_less_path_partial_solve_wit_9.
Axiom proof_of_scan_less_path_partial_solve_wit_10 : scan_less_path_partial_solve_wit_10.
Axiom proof_of_scan_less_path_partial_solve_wit_11 : scan_less_path_partial_solve_wit_11.
Axiom proof_of_scan_less_path_partial_solve_wit_12 : scan_less_path_partial_solve_wit_12.
Axiom proof_of_ordered_expansion_exists_safety_wit_1 : ordered_expansion_exists_safety_wit_1.
Axiom proof_of_ordered_expansion_exists_safety_wit_2 : ordered_expansion_exists_safety_wit_2.
Axiom proof_of_ordered_expansion_exists_safety_wit_3 : ordered_expansion_exists_safety_wit_3.
Axiom proof_of_ordered_expansion_exists_safety_wit_4 : ordered_expansion_exists_safety_wit_4.
Axiom proof_of_ordered_expansion_exists_safety_wit_5 : ordered_expansion_exists_safety_wit_5.
Axiom proof_of_ordered_expansion_exists_safety_wit_6 : ordered_expansion_exists_safety_wit_6.
Axiom proof_of_ordered_expansion_exists_safety_wit_7 : ordered_expansion_exists_safety_wit_7.
Axiom proof_of_ordered_expansion_exists_safety_wit_8 : ordered_expansion_exists_safety_wit_8.
Axiom proof_of_ordered_expansion_exists_safety_wit_9 : ordered_expansion_exists_safety_wit_9.
Axiom proof_of_ordered_expansion_exists_safety_wit_10 : ordered_expansion_exists_safety_wit_10.
Axiom proof_of_ordered_expansion_exists_safety_wit_11 : ordered_expansion_exists_safety_wit_11.
Axiom proof_of_ordered_expansion_exists_safety_wit_12 : ordered_expansion_exists_safety_wit_12.
Axiom proof_of_ordered_expansion_exists_safety_wit_13 : ordered_expansion_exists_safety_wit_13.
Axiom proof_of_ordered_expansion_exists_safety_wit_14 : ordered_expansion_exists_safety_wit_14.
Axiom proof_of_ordered_expansion_exists_safety_wit_15 : ordered_expansion_exists_safety_wit_15.
Axiom proof_of_ordered_expansion_exists_safety_wit_16 : ordered_expansion_exists_safety_wit_16.
Axiom proof_of_ordered_expansion_exists_safety_wit_17 : ordered_expansion_exists_safety_wit_17.
Axiom proof_of_ordered_expansion_exists_return_wit_1 : ordered_expansion_exists_return_wit_1.
Axiom proof_of_ordered_expansion_exists_return_wit_2 : ordered_expansion_exists_return_wit_2.
Axiom proof_of_ordered_expansion_exists_return_wit_3 : ordered_expansion_exists_return_wit_3.
Axiom proof_of_ordered_expansion_exists_partial_solve_wit_1 : ordered_expansion_exists_partial_solve_wit_1.
Axiom proof_of_ordered_expansion_exists_partial_solve_wit_2 : ordered_expansion_exists_partial_solve_wit_2.
Axiom proof_of_ordered_expansion_exists_partial_solve_wit_3 : ordered_expansion_exists_partial_solve_wit_3.
Axiom proof_of_ordered_expansion_exists_partial_solve_wit_4_pure : ordered_expansion_exists_partial_solve_wit_4_pure.
Axiom proof_of_ordered_expansion_exists_partial_solve_wit_4 : ordered_expansion_exists_partial_solve_wit_4.
Axiom proof_of_expansion_exists_safety_wit_1 : expansion_exists_safety_wit_1.
Axiom proof_of_expansion_exists_safety_wit_2 : expansion_exists_safety_wit_2.
Axiom proof_of_expansion_exists_safety_wit_3 : expansion_exists_safety_wit_3.
Axiom proof_of_expansion_exists_safety_wit_4 : expansion_exists_safety_wit_4.
Axiom proof_of_expansion_exists_safety_wit_5 : expansion_exists_safety_wit_5.
Axiom proof_of_expansion_exists_return_wit_1 : expansion_exists_return_wit_1.
Axiom proof_of_expansion_exists_return_wit_2 : expansion_exists_return_wit_2.
Axiom proof_of_expansion_exists_return_wit_3 : expansion_exists_return_wit_3.
Axiom proof_of_expansion_exists_return_wit_4 : expansion_exists_return_wit_4.
Axiom proof_of_expansion_exists_return_wit_5 : expansion_exists_return_wit_5.
Axiom proof_of_expansion_exists_partial_solve_wit_1 : expansion_exists_partial_solve_wit_1.
Axiom proof_of_expansion_exists_partial_solve_wit_2 : expansion_exists_partial_solve_wit_2.
Axiom proof_of_expansion_exists_partial_solve_wit_3 : expansion_exists_partial_solve_wit_3.
Axiom proof_of_expansion_exists_partial_solve_wit_4 : expansion_exists_partial_solve_wit_4.
Axiom proof_of_expansion_exists_partial_solve_wit_5 : expansion_exists_partial_solve_wit_5.
Axiom proof_of_expansion_exists_partial_solve_wit_6 : expansion_exists_partial_solve_wit_6.

End VC_Correct.
