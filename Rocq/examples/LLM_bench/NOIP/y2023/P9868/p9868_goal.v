From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.NOIP.y2023.P9868 Require Import p9868_c_program.
From SimpleC.Verification Require Import array2_strategy_goal.
From SimpleC.Verification Require Import array2_strategy_proof.
From SimpleC.EE.LLM_bench.NOIP.y2023.P9868 Require Import p9868_c_program_spec.
Import p9868_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2023.P9868.p9868_lib.
Local Open Scope sac_scope.

(*----- Function word_extreme -----*)

Definition word_extreme_safety_wit_1 :=
forall (dictionary: (@list (@list Z))) (words: Z) (row: Z) (width: Z) (find_maximum: Z)  (PreH1 : (0 <= row)) (PreH2 : (row < 3000)) (PreH3 : (1 <= width)) (PreH4 : (width <= 3000)) (PreH5 : (0 <= find_maximum)) (PreH6 : (find_maximum <= 1)),
  ((( &( "extreme" ) )) # Int  |->_)
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "find_maximum" ) )) # Int  |-> find_maximum)
  **  (IntArray2.full words 3000 3000 dictionary )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition word_extreme_safety_wit_2 :=
forall (dictionary: (@list (@list Z))) (words: Z) (row: Z) (width: Z) (find_maximum: Z)  `(Inhabited (@list Z)) (PreH1 : (0 <= row)) (PreH2 : (row < 3000)) (PreH3 : (1 <= width)) (PreH4 : (width <= 3000)) (PreH5 : (0 <= find_maximum)) (PreH6 : (find_maximum <= 1)),
  ((( &( "column" ) )) # Int  |->_)
  **  (IntArray2.full words 3000 3000 dictionary )
  **  ((( &( "extreme" ) )) # Int  |-> ((@Znth Z) (0) ((Znth row dictionary inhabitant)) (0)))
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "find_maximum" ) )) # Int  |-> find_maximum)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition word_extreme_safety_wit_3 :=
forall (dictionary: (@list (@list Z))) (words: Z) (row: Z) (width: Z) (find_maximum: Z) (column: Z) (extreme: Z)  `(Inhabited (@list Z)) (PreH1 : (column < width)) (PreH2 : (0 <= row)) (PreH3 : (row < 3000)) (PreH4 : (1 <= column)) (PreH5 : (column <= width)) (PreH6 : (width <= 3000)) (PreH7 : (0 <= find_maximum)) (PreH8 : (find_maximum <= 1)) (PreH9 : (LetterExtreme find_maximum ((@Znth (@list Z)) (row) (dictionary) ((@nil Z))) column extreme )),
  (IntArray2.full words 3000 3000 dictionary )
  **  ((( &( "letter" ) )) # Int  |-> ((@Znth Z) (column) ((Znth row dictionary inhabitant)) (0)))
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "find_maximum" ) )) # Int  |-> find_maximum)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "extreme" ) )) # Int  |-> extreme)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition word_extreme_safety_wit_4 :=
forall (dictionary: (@list (@list Z))) (words: Z) (row: Z) (width: Z) (find_maximum: Z) (column: Z) (extreme: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (column) ((Znth row dictionary inhabitant)) (0)) < extreme)) (PreH2 : (find_maximum = 0)) (PreH3 : (column < width)) (PreH4 : (0 <= row)) (PreH5 : (row < 3000)) (PreH6 : (1 <= column)) (PreH7 : (column <= width)) (PreH8 : (width <= 3000)) (PreH9 : (0 <= find_maximum)) (PreH10 : (find_maximum <= 1)) (PreH11 : (LetterExtreme find_maximum ((@Znth (@list Z)) (row) (dictionary) ((@nil Z))) column extreme )),
  (IntArray2.full words 3000 3000 dictionary )
  **  ((( &( "letter" ) )) # Int  |-> ((@Znth Z) (column) ((Znth row dictionary inhabitant)) (0)))
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "find_maximum" ) )) # Int  |-> find_maximum)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "extreme" ) )) # Int  |-> ((@Znth Z) (column) ((Znth row dictionary inhabitant)) (0)))
|--
  “ ((column + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (column + 1 )) ”
.

Definition word_extreme_safety_wit_5 :=
forall (dictionary: (@list (@list Z))) (words: Z) (row: Z) (width: Z) (find_maximum: Z) (column: Z) (extreme: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (column) ((Znth row dictionary inhabitant)) (0)) < extreme)) (PreH2 : (find_maximum = 0)) (PreH3 : (column < width)) (PreH4 : (0 <= row)) (PreH5 : (row < 3000)) (PreH6 : (1 <= column)) (PreH7 : (column <= width)) (PreH8 : (width <= 3000)) (PreH9 : (0 <= find_maximum)) (PreH10 : (find_maximum <= 1)) (PreH11 : (LetterExtreme find_maximum ((@Znth (@list Z)) (row) (dictionary) ((@nil Z))) column extreme )),
  (IntArray2.full words 3000 3000 dictionary )
  **  ((( &( "letter" ) )) # Int  |-> ((@Znth Z) (column) ((Znth row dictionary inhabitant)) (0)))
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "find_maximum" ) )) # Int  |-> find_maximum)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "extreme" ) )) # Int  |-> ((@Znth Z) (column) ((Znth row dictionary inhabitant)) (0)))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition word_extreme_safety_wit_6 :=
forall (dictionary: (@list (@list Z))) (words: Z) (row: Z) (width: Z) (find_maximum: Z) (column: Z) (extreme: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (column) ((Znth row dictionary inhabitant)) (0)) >= extreme)) (PreH2 : (find_maximum = 0)) (PreH3 : (column < width)) (PreH4 : (0 <= row)) (PreH5 : (row < 3000)) (PreH6 : (1 <= column)) (PreH7 : (column <= width)) (PreH8 : (width <= 3000)) (PreH9 : (0 <= find_maximum)) (PreH10 : (find_maximum <= 1)) (PreH11 : (LetterExtreme find_maximum ((@Znth (@list Z)) (row) (dictionary) ((@nil Z))) column extreme )),
  (IntArray2.full words 3000 3000 dictionary )
  **  ((( &( "letter" ) )) # Int  |-> ((@Znth Z) (column) ((Znth row dictionary inhabitant)) (0)))
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "find_maximum" ) )) # Int  |-> find_maximum)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "extreme" ) )) # Int  |-> extreme)
|--
  “ ((column + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (column + 1 )) ”
.

Definition word_extreme_safety_wit_7 :=
forall (dictionary: (@list (@list Z))) (words: Z) (row: Z) (width: Z) (find_maximum: Z) (column: Z) (extreme: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (column) ((Znth row dictionary inhabitant)) (0)) >= extreme)) (PreH2 : (find_maximum = 0)) (PreH3 : (column < width)) (PreH4 : (0 <= row)) (PreH5 : (row < 3000)) (PreH6 : (1 <= column)) (PreH7 : (column <= width)) (PreH8 : (width <= 3000)) (PreH9 : (0 <= find_maximum)) (PreH10 : (find_maximum <= 1)) (PreH11 : (LetterExtreme find_maximum ((@Znth (@list Z)) (row) (dictionary) ((@nil Z))) column extreme )),
  (IntArray2.full words 3000 3000 dictionary )
  **  ((( &( "letter" ) )) # Int  |-> ((@Znth Z) (column) ((Znth row dictionary inhabitant)) (0)))
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "find_maximum" ) )) # Int  |-> find_maximum)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "extreme" ) )) # Int  |-> extreme)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition word_extreme_safety_wit_8 :=
forall (dictionary: (@list (@list Z))) (words: Z) (row: Z) (width: Z) (find_maximum: Z) (column: Z) (extreme: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (column) ((Znth row dictionary inhabitant)) (0)) > extreme)) (PreH2 : (find_maximum <> 0)) (PreH3 : (column < width)) (PreH4 : (0 <= row)) (PreH5 : (row < 3000)) (PreH6 : (1 <= column)) (PreH7 : (column <= width)) (PreH8 : (width <= 3000)) (PreH9 : (0 <= find_maximum)) (PreH10 : (find_maximum <= 1)) (PreH11 : (LetterExtreme find_maximum ((@Znth (@list Z)) (row) (dictionary) ((@nil Z))) column extreme )),
  (IntArray2.full words 3000 3000 dictionary )
  **  ((( &( "letter" ) )) # Int  |-> ((@Znth Z) (column) ((Znth row dictionary inhabitant)) (0)))
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "find_maximum" ) )) # Int  |-> find_maximum)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "extreme" ) )) # Int  |-> ((@Znth Z) (column) ((Znth row dictionary inhabitant)) (0)))
|--
  “ ((column + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (column + 1 )) ”
.

Definition word_extreme_safety_wit_9 :=
forall (dictionary: (@list (@list Z))) (words: Z) (row: Z) (width: Z) (find_maximum: Z) (column: Z) (extreme: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (column) ((Znth row dictionary inhabitant)) (0)) > extreme)) (PreH2 : (find_maximum <> 0)) (PreH3 : (column < width)) (PreH4 : (0 <= row)) (PreH5 : (row < 3000)) (PreH6 : (1 <= column)) (PreH7 : (column <= width)) (PreH8 : (width <= 3000)) (PreH9 : (0 <= find_maximum)) (PreH10 : (find_maximum <= 1)) (PreH11 : (LetterExtreme find_maximum ((@Znth (@list Z)) (row) (dictionary) ((@nil Z))) column extreme )),
  (IntArray2.full words 3000 3000 dictionary )
  **  ((( &( "letter" ) )) # Int  |-> ((@Znth Z) (column) ((Znth row dictionary inhabitant)) (0)))
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "find_maximum" ) )) # Int  |-> find_maximum)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "extreme" ) )) # Int  |-> ((@Znth Z) (column) ((Znth row dictionary inhabitant)) (0)))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition word_extreme_safety_wit_10 :=
forall (dictionary: (@list (@list Z))) (words: Z) (row: Z) (width: Z) (find_maximum: Z) (column: Z) (extreme: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (column) ((Znth row dictionary inhabitant)) (0)) <= extreme)) (PreH2 : (find_maximum <> 0)) (PreH3 : (column < width)) (PreH4 : (0 <= row)) (PreH5 : (row < 3000)) (PreH6 : (1 <= column)) (PreH7 : (column <= width)) (PreH8 : (width <= 3000)) (PreH9 : (0 <= find_maximum)) (PreH10 : (find_maximum <= 1)) (PreH11 : (LetterExtreme find_maximum ((@Znth (@list Z)) (row) (dictionary) ((@nil Z))) column extreme )),
  (IntArray2.full words 3000 3000 dictionary )
  **  ((( &( "letter" ) )) # Int  |-> ((@Znth Z) (column) ((Znth row dictionary inhabitant)) (0)))
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "find_maximum" ) )) # Int  |-> find_maximum)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "extreme" ) )) # Int  |-> extreme)
|--
  “ ((column + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (column + 1 )) ”
.

Definition word_extreme_safety_wit_11 :=
forall (dictionary: (@list (@list Z))) (words: Z) (row: Z) (width: Z) (find_maximum: Z) (column: Z) (extreme: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (column) ((Znth row dictionary inhabitant)) (0)) <= extreme)) (PreH2 : (find_maximum <> 0)) (PreH3 : (column < width)) (PreH4 : (0 <= row)) (PreH5 : (row < 3000)) (PreH6 : (1 <= column)) (PreH7 : (column <= width)) (PreH8 : (width <= 3000)) (PreH9 : (0 <= find_maximum)) (PreH10 : (find_maximum <= 1)) (PreH11 : (LetterExtreme find_maximum ((@Znth (@list Z)) (row) (dictionary) ((@nil Z))) column extreme )),
  (IntArray2.full words 3000 3000 dictionary )
  **  ((( &( "letter" ) )) # Int  |-> ((@Znth Z) (column) ((Znth row dictionary inhabitant)) (0)))
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "find_maximum" ) )) # Int  |-> find_maximum)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "extreme" ) )) # Int  |-> extreme)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition word_extreme_entail_wit_1 :=
(
forall (dictionary: (@list (@list Z))) (words: Z) (row: Z) (width: Z) (find_maximum: Z)  `(Inhabited (@list Z)) (PreH1 : (0 <= row)) (PreH2 : (row < 3000)) (PreH3 : (1 <= width)) (PreH4 : (width <= 3000)) (PreH5 : (0 <= find_maximum)) (PreH6 : (find_maximum <= 1)),
  (IntArray2.full words 3000 3000 dictionary )
|--
  “ (0 <= row) ”
  &&  “ (row < 3000) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= width) ”
  &&  “ (width <= 3000) ”
  &&  “ (0 <= find_maximum) ”
  &&  “ (find_maximum <= 1) ”
  &&  “ (LetterExtreme find_maximum ((@Znth (@list Z)) (row) (dictionary) ((@nil Z))) 1 ((@Znth Z) (0) ((Znth row dictionary inhabitant)) (0)) ) ”
  &&  (IntArray2.full words 3000 3000 dictionary )
) \/
(
forall (dictionary: (@list (@list Z))) (row: Z) (width: Z) (find_maximum: Z)  `(Inhabited (@list Z)) (PreH1 : (0 <= row)) (PreH2 : (row < 3000)) (PreH3 : (1 <= width)) (PreH4 : (width <= 3000)) (PreH5 : (0 <= find_maximum)) (PreH6 : (find_maximum <= 1)),
  TT && emp 
|--
  “ (LetterExtreme find_maximum ((@Znth (@list Z)) (row) (dictionary) ((@nil Z))) 1 ((@Znth Z) (0) ((Znth row dictionary inhabitant)) (0)) ) ”
  &&  emp
).

Definition word_extreme_entail_wit_1_split_goal_1 :=
forall (dictionary: (@list (@list Z))) (row: Z) (width: Z) (find_maximum: Z)  `(Inhabited (@list Z)) (PreH1 : (0 <= row)) (PreH2 : (row < 3000)) (PreH3 : (1 <= width)) (PreH4 : (width <= 3000)) (PreH5 : (0 <= find_maximum)) (PreH6 : (find_maximum <= 1)),
  (LetterExtreme find_maximum ((@Znth (@list Z)) (row) (dictionary) ((@nil Z))) 1 ((@Znth Z) (0) ((Znth row dictionary inhabitant)) (0)) )
.

Definition word_extreme_entail_wit_2_1 :=
(
forall (dictionary: (@list (@list Z))) (words: Z) (row: Z) (width: Z) (find_maximum: Z) (column: Z) (extreme: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (column) ((Znth row dictionary inhabitant)) (0)) < extreme)) (PreH2 : (find_maximum = 0)) (PreH3 : (column < width)) (PreH4 : (0 <= row)) (PreH5 : (row < 3000)) (PreH6 : (1 <= column)) (PreH7 : (column <= width)) (PreH8 : (width <= 3000)) (PreH9 : (0 <= find_maximum)) (PreH10 : (find_maximum <= 1)) (PreH11 : (LetterExtreme find_maximum ((@Znth (@list Z)) (row) (dictionary) ((@nil Z))) column extreme )),
  (IntArray2.full words 3000 3000 dictionary )
|--
  “ (0 <= row) ”
  &&  “ (row < 3000) ”
  &&  “ (1 <= (column + 1 )) ”
  &&  “ ((column + 1 ) <= width) ”
  &&  “ (width <= 3000) ”
  &&  “ (0 <= find_maximum) ”
  &&  “ (find_maximum <= 1) ”
  &&  “ (LetterExtreme find_maximum ((@Znth (@list Z)) (row) (dictionary) ((@nil Z))) (column + 1 ) ((@Znth Z) (column) ((Znth row dictionary inhabitant)) (0)) ) ”
  &&  (IntArray2.full words 3000 3000 dictionary )
) \/
(
forall (dictionary: (@list (@list Z))) (row: Z) (width: Z) (find_maximum: Z) (column: Z) (extreme: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (column) ((Znth row dictionary inhabitant)) (0)) < extreme)) (PreH2 : (find_maximum = 0)) (PreH3 : (column < width)) (PreH4 : (0 <= row)) (PreH5 : (row < 3000)) (PreH6 : (1 <= column)) (PreH7 : (column <= width)) (PreH8 : (width <= 3000)) (PreH9 : (0 <= find_maximum)) (PreH10 : (find_maximum <= 1)) (PreH11 : (LetterExtreme find_maximum ((@Znth (@list Z)) (row) (dictionary) ((@nil Z))) column extreme )),
  TT && emp 
|--
  “ (LetterExtreme 0 ((@Znth (@list Z)) (row) (dictionary) ((@nil Z))) (column + 1 ) ((@Znth Z) (column) ((Znth row dictionary inhabitant)) (0)) ) ”
  &&  emp
).

Definition word_extreme_entail_wit_2_1_split_goal_1 :=
forall (dictionary: (@list (@list Z))) (row: Z) (width: Z) (find_maximum: Z) (column: Z) (extreme: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (column) ((Znth row dictionary inhabitant)) (0)) < extreme)) (PreH2 : (find_maximum = 0)) (PreH3 : (column < width)) (PreH4 : (0 <= row)) (PreH5 : (row < 3000)) (PreH6 : (1 <= column)) (PreH7 : (column <= width)) (PreH8 : (width <= 3000)) (PreH9 : (0 <= find_maximum)) (PreH10 : (find_maximum <= 1)) (PreH11 : (LetterExtreme find_maximum ((@Znth (@list Z)) (row) (dictionary) ((@nil Z))) column extreme )),
  (LetterExtreme 0 ((@Znth (@list Z)) (row) (dictionary) ((@nil Z))) (column + 1 ) ((@Znth Z) (column) ((Znth row dictionary inhabitant)) (0)) )
.

Definition word_extreme_entail_wit_2_2 :=
(
forall (dictionary: (@list (@list Z))) (words: Z) (row: Z) (width: Z) (find_maximum: Z) (column: Z) (extreme: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (column) ((Znth row dictionary inhabitant)) (0)) >= extreme)) (PreH2 : (find_maximum = 0)) (PreH3 : (column < width)) (PreH4 : (0 <= row)) (PreH5 : (row < 3000)) (PreH6 : (1 <= column)) (PreH7 : (column <= width)) (PreH8 : (width <= 3000)) (PreH9 : (0 <= find_maximum)) (PreH10 : (find_maximum <= 1)) (PreH11 : (LetterExtreme find_maximum ((@Znth (@list Z)) (row) (dictionary) ((@nil Z))) column extreme )),
  (IntArray2.full words 3000 3000 dictionary )
|--
  “ (0 <= row) ”
  &&  “ (row < 3000) ”
  &&  “ (1 <= (column + 1 )) ”
  &&  “ ((column + 1 ) <= width) ”
  &&  “ (width <= 3000) ”
  &&  “ (0 <= find_maximum) ”
  &&  “ (find_maximum <= 1) ”
  &&  “ (LetterExtreme find_maximum ((@Znth (@list Z)) (row) (dictionary) ((@nil Z))) (column + 1 ) extreme ) ”
  &&  (IntArray2.full words 3000 3000 dictionary )
) \/
(
forall (dictionary: (@list (@list Z))) (row: Z) (width: Z) (find_maximum: Z) (column: Z) (extreme: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (column) ((Znth row dictionary inhabitant)) (0)) >= extreme)) (PreH2 : (find_maximum = 0)) (PreH3 : (column < width)) (PreH4 : (0 <= row)) (PreH5 : (row < 3000)) (PreH6 : (1 <= column)) (PreH7 : (column <= width)) (PreH8 : (width <= 3000)) (PreH9 : (0 <= find_maximum)) (PreH10 : (find_maximum <= 1)) (PreH11 : (LetterExtreme find_maximum ((@Znth (@list Z)) (row) (dictionary) ((@nil Z))) column extreme )),
  TT && emp 
|--
  “ (LetterExtreme 0 ((@Znth (@list Z)) (row) (dictionary) ((@nil Z))) (column + 1 ) extreme ) ”
  &&  emp
).

Definition word_extreme_entail_wit_2_2_split_goal_1 :=
forall (dictionary: (@list (@list Z))) (row: Z) (width: Z) (find_maximum: Z) (column: Z) (extreme: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (column) ((Znth row dictionary inhabitant)) (0)) >= extreme)) (PreH2 : (find_maximum = 0)) (PreH3 : (column < width)) (PreH4 : (0 <= row)) (PreH5 : (row < 3000)) (PreH6 : (1 <= column)) (PreH7 : (column <= width)) (PreH8 : (width <= 3000)) (PreH9 : (0 <= find_maximum)) (PreH10 : (find_maximum <= 1)) (PreH11 : (LetterExtreme find_maximum ((@Znth (@list Z)) (row) (dictionary) ((@nil Z))) column extreme )),
  (LetterExtreme 0 ((@Znth (@list Z)) (row) (dictionary) ((@nil Z))) (column + 1 ) extreme )
.

Definition word_extreme_entail_wit_2_3 :=
(
forall (dictionary: (@list (@list Z))) (words: Z) (row: Z) (width: Z) (find_maximum: Z) (column: Z) (extreme: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (column) ((Znth row dictionary inhabitant)) (0)) > extreme)) (PreH2 : (find_maximum <> 0)) (PreH3 : (column < width)) (PreH4 : (0 <= row)) (PreH5 : (row < 3000)) (PreH6 : (1 <= column)) (PreH7 : (column <= width)) (PreH8 : (width <= 3000)) (PreH9 : (0 <= find_maximum)) (PreH10 : (find_maximum <= 1)) (PreH11 : (LetterExtreme find_maximum ((@Znth (@list Z)) (row) (dictionary) ((@nil Z))) column extreme )),
  (IntArray2.full words 3000 3000 dictionary )
|--
  “ (0 <= row) ”
  &&  “ (row < 3000) ”
  &&  “ (1 <= (column + 1 )) ”
  &&  “ ((column + 1 ) <= width) ”
  &&  “ (width <= 3000) ”
  &&  “ (0 <= find_maximum) ”
  &&  “ (find_maximum <= 1) ”
  &&  “ (LetterExtreme find_maximum ((@Znth (@list Z)) (row) (dictionary) ((@nil Z))) (column + 1 ) ((@Znth Z) (column) ((Znth row dictionary inhabitant)) (0)) ) ”
  &&  (IntArray2.full words 3000 3000 dictionary )
) \/
(
forall (dictionary: (@list (@list Z))) (row: Z) (width: Z) (find_maximum: Z) (column: Z) (extreme: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (column) ((Znth row dictionary inhabitant)) (0)) > extreme)) (PreH2 : (find_maximum <> 0)) (PreH3 : (column < width)) (PreH4 : (0 <= row)) (PreH5 : (row < 3000)) (PreH6 : (1 <= column)) (PreH7 : (column <= width)) (PreH8 : (width <= 3000)) (PreH9 : (0 <= find_maximum)) (PreH10 : (find_maximum <= 1)) (PreH11 : (LetterExtreme find_maximum ((@Znth (@list Z)) (row) (dictionary) ((@nil Z))) column extreme )),
  TT && emp 
|--
  “ (LetterExtreme find_maximum ((@Znth (@list Z)) (row) (dictionary) ((@nil Z))) (column + 1 ) ((@Znth Z) (column) ((Znth row dictionary inhabitant)) (0)) ) ”
  &&  emp
).

Definition word_extreme_entail_wit_2_3_split_goal_1 :=
forall (dictionary: (@list (@list Z))) (row: Z) (width: Z) (find_maximum: Z) (column: Z) (extreme: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (column) ((Znth row dictionary inhabitant)) (0)) > extreme)) (PreH2 : (find_maximum <> 0)) (PreH3 : (column < width)) (PreH4 : (0 <= row)) (PreH5 : (row < 3000)) (PreH6 : (1 <= column)) (PreH7 : (column <= width)) (PreH8 : (width <= 3000)) (PreH9 : (0 <= find_maximum)) (PreH10 : (find_maximum <= 1)) (PreH11 : (LetterExtreme find_maximum ((@Znth (@list Z)) (row) (dictionary) ((@nil Z))) column extreme )),
  (LetterExtreme find_maximum ((@Znth (@list Z)) (row) (dictionary) ((@nil Z))) (column + 1 ) ((@Znth Z) (column) ((Znth row dictionary inhabitant)) (0)) )
.

Definition word_extreme_entail_wit_2_4 :=
(
forall (dictionary: (@list (@list Z))) (words: Z) (row: Z) (width: Z) (find_maximum: Z) (column: Z) (extreme: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (column) ((Znth row dictionary inhabitant)) (0)) <= extreme)) (PreH2 : (find_maximum <> 0)) (PreH3 : (column < width)) (PreH4 : (0 <= row)) (PreH5 : (row < 3000)) (PreH6 : (1 <= column)) (PreH7 : (column <= width)) (PreH8 : (width <= 3000)) (PreH9 : (0 <= find_maximum)) (PreH10 : (find_maximum <= 1)) (PreH11 : (LetterExtreme find_maximum ((@Znth (@list Z)) (row) (dictionary) ((@nil Z))) column extreme )),
  (IntArray2.full words 3000 3000 dictionary )
|--
  “ (0 <= row) ”
  &&  “ (row < 3000) ”
  &&  “ (1 <= (column + 1 )) ”
  &&  “ ((column + 1 ) <= width) ”
  &&  “ (width <= 3000) ”
  &&  “ (0 <= find_maximum) ”
  &&  “ (find_maximum <= 1) ”
  &&  “ (LetterExtreme find_maximum ((@Znth (@list Z)) (row) (dictionary) ((@nil Z))) (column + 1 ) extreme ) ”
  &&  (IntArray2.full words 3000 3000 dictionary )
) \/
(
forall (dictionary: (@list (@list Z))) (row: Z) (width: Z) (find_maximum: Z) (column: Z) (extreme: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (column) ((Znth row dictionary inhabitant)) (0)) <= extreme)) (PreH2 : (find_maximum <> 0)) (PreH3 : (column < width)) (PreH4 : (0 <= row)) (PreH5 : (row < 3000)) (PreH6 : (1 <= column)) (PreH7 : (column <= width)) (PreH8 : (width <= 3000)) (PreH9 : (0 <= find_maximum)) (PreH10 : (find_maximum <= 1)) (PreH11 : (LetterExtreme find_maximum ((@Znth (@list Z)) (row) (dictionary) ((@nil Z))) column extreme )),
  TT && emp 
|--
  “ (LetterExtreme find_maximum ((@Znth (@list Z)) (row) (dictionary) ((@nil Z))) (column + 1 ) extreme ) ”
  &&  emp
).

Definition word_extreme_entail_wit_2_4_split_goal_1 :=
forall (dictionary: (@list (@list Z))) (row: Z) (width: Z) (find_maximum: Z) (column: Z) (extreme: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (column) ((Znth row dictionary inhabitant)) (0)) <= extreme)) (PreH2 : (find_maximum <> 0)) (PreH3 : (column < width)) (PreH4 : (0 <= row)) (PreH5 : (row < 3000)) (PreH6 : (1 <= column)) (PreH7 : (column <= width)) (PreH8 : (width <= 3000)) (PreH9 : (0 <= find_maximum)) (PreH10 : (find_maximum <= 1)) (PreH11 : (LetterExtreme find_maximum ((@Znth (@list Z)) (row) (dictionary) ((@nil Z))) column extreme )),
  (LetterExtreme find_maximum ((@Znth (@list Z)) (row) (dictionary) ((@nil Z))) (column + 1 ) extreme )
.

Definition word_extreme_return_wit_1 :=
(
forall (dictionary: (@list (@list Z))) (words: Z) (row: Z) (width: Z) (find_maximum: Z) (column: Z) (extreme: Z)  (PreH1 : (column >= width)) (PreH2 : (0 <= row)) (PreH3 : (row < 3000)) (PreH4 : (1 <= column)) (PreH5 : (column <= width)) (PreH6 : (width <= 3000)) (PreH7 : (0 <= find_maximum)) (PreH8 : (find_maximum <= 1)) (PreH9 : (LetterExtreme find_maximum ((@Znth (@list Z)) (row) (dictionary) ((@nil Z))) column extreme )),
  (IntArray2.full words 3000 3000 dictionary )
|--
  “ (LetterExtreme find_maximum ((@Znth (@list Z)) (row) (dictionary) ((@nil Z))) width extreme ) ”
  &&  (IntArray2.full words 3000 3000 dictionary )
) \/
(
forall (dictionary: (@list (@list Z))) (row: Z) (width: Z) (find_maximum: Z) (column: Z) (extreme: Z)  (PreH1 : (column >= width)) (PreH2 : (0 <= row)) (PreH3 : (row < 3000)) (PreH4 : (1 <= column)) (PreH5 : (column <= width)) (PreH6 : (width <= 3000)) (PreH7 : (0 <= find_maximum)) (PreH8 : (find_maximum <= 1)) (PreH9 : (LetterExtreme find_maximum ((@Znth (@list Z)) (row) (dictionary) ((@nil Z))) column extreme )),
  TT && emp 
|--
  “ (LetterExtreme find_maximum ((@Znth (@list Z)) (row) (dictionary) ((@nil Z))) width extreme ) ”
  &&  emp
).

Definition word_extreme_return_wit_1_split_goal_1 :=
forall (dictionary: (@list (@list Z))) (row: Z) (width: Z) (find_maximum: Z) (column: Z) (extreme: Z)  (PreH1 : (column >= width)) (PreH2 : (0 <= row)) (PreH3 : (row < 3000)) (PreH4 : (1 <= column)) (PreH5 : (column <= width)) (PreH6 : (width <= 3000)) (PreH7 : (0 <= find_maximum)) (PreH8 : (find_maximum <= 1)) (PreH9 : (LetterExtreme find_maximum ((@Znth (@list Z)) (row) (dictionary) ((@nil Z))) column extreme )),
  (LetterExtreme find_maximum ((@Znth (@list Z)) (row) (dictionary) ((@nil Z))) width extreme )
.

Definition word_extreme_partial_solve_wit_1 :=
forall (dictionary: (@list (@list Z))) (words: Z) (row: Z) (width: Z) (find_maximum: Z)  `(Inhabited (@list Z)) (PreH1 : (0 <= row)) (PreH2 : (row < 3000)) (PreH3 : (1 <= width)) (PreH4 : (width <= 3000)) (PreH5 : (0 <= find_maximum)) (PreH6 : (find_maximum <= 1)),
  (IntArray2.full words 3000 3000 dictionary )
|--
  “ (0 <= row) ”
  &&  “ (row < 3000) ”
  &&  “ (1 <= width) ”
  &&  “ (width <= 3000) ”
  &&  “ (0 <= find_maximum) ”
  &&  “ (find_maximum <= 1) ”
  &&  ((((words + (row * (3000 * sizeof(INT)))) + (0 * sizeof(INT)))) # Int  |-> ((@Znth Z) (0) ((Znth row dictionary inhabitant)) (0)))
  **  (IntArray.missing_i (words + (row * (3000 * sizeof(INT)))) 0 0 3000 (Znth row dictionary inhabitant) )
  **  (IntArray2.missing_i words row 0 3000 3000 dictionary )
.

Definition word_extreme_partial_solve_wit_2 :=
forall (dictionary: (@list (@list Z))) (words: Z) (row: Z) (width: Z) (find_maximum: Z) (column: Z) (extreme: Z)  `(Inhabited (@list Z)) (PreH1 : (column < width)) (PreH2 : (0 <= row)) (PreH3 : (row < 3000)) (PreH4 : (1 <= column)) (PreH5 : (column <= width)) (PreH6 : (width <= 3000)) (PreH7 : (0 <= find_maximum)) (PreH8 : (find_maximum <= 1)) (PreH9 : (LetterExtreme find_maximum ((@Znth (@list Z)) (row) (dictionary) ((@nil Z))) column extreme )),
  (IntArray2.full words 3000 3000 dictionary )
|--
  “ (column < width) ”
  &&  “ (0 <= row) ”
  &&  “ (row < 3000) ”
  &&  “ (1 <= column) ”
  &&  “ (column <= width) ”
  &&  “ (width <= 3000) ”
  &&  “ (0 <= find_maximum) ”
  &&  “ (find_maximum <= 1) ”
  &&  “ (LetterExtreme find_maximum ((@Znth (@list Z)) (row) (dictionary) ((@nil Z))) column extreme ) ”
  &&  ((((words + (row * (3000 * sizeof(INT)))) + (column * sizeof(INT)))) # Int  |-> ((@Znth Z) (column) ((Znth row dictionary inhabitant)) (0)))
  **  (IntArray.missing_i (words + (row * (3000 * sizeof(INT)))) column 0 3000 (Znth row dictionary inhabitant) )
  **  (IntArray2.missing_i words row 0 3000 3000 dictionary )
.

(*----- Function dictionary_winners -----*)

Definition dictionary_winners_safety_wit_1 :=
forall (dictionary: (@list (@list Z))) (initial_minimums: (@list Z)) (initial_maximums: (@list Z)) (initial_winners: (@list Z)) (count: Z) (width: Z) (words: Z) (minimum_letters: Z) (maximum_letters: Z) (winners: Z)  (PreH1 : (1 <= count)) (PreH2 : (count <= 3000)) (PreH3 : (1 <= width)) (PreH4 : (width <= 3000)),
  ((( &( "row" ) )) # Int  |->_)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "minimum_letters" ) )) # Ptr  |-> minimum_letters)
  **  ((( &( "maximum_letters" ) )) # Ptr  |-> maximum_letters)
  **  ((( &( "winners" ) )) # Ptr  |-> winners)
  **  (IntArray2.full words 3000 3000 dictionary )
  **  (IntArray.full minimum_letters count initial_minimums )
  **  (IntArray.full maximum_letters count initial_maximums )
  **  (IntArray.full winners count initial_winners )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition dictionary_winners_safety_wit_2 :=
forall (dictionary: (@list (@list Z))) (initial_winners: (@list Z)) (count: Z) (width: Z) (words: Z) (minimum_letters: Z) (maximum_letters: Z) (winners: Z) (minimums: (@list Z)) (maximums: (@list Z)) (row: Z)  (PreH1 : (row < count)) (PreH2 : (0 <= row)) (PreH3 : (row <= count)) (PreH4 : (1 <= count)) (PreH5 : (count <= 3000)) (PreH6 : (1 <= width)) (PreH7 : (width <= 3000)) (PreH8 : (DictionaryExtremaPrefix dictionary width minimums maximums row )),
  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "minimum_letters" ) )) # Ptr  |-> minimum_letters)
  **  ((( &( "maximum_letters" ) )) # Ptr  |-> maximum_letters)
  **  ((( &( "winners" ) )) # Ptr  |-> winners)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  (IntArray2.full words 3000 3000 dictionary )
  **  (IntArray.full minimum_letters count minimums )
  **  (IntArray.full maximum_letters count maximums )
  **  (IntArray.full winners count initial_winners )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition dictionary_winners_safety_wit_3 :=
forall (dictionary: (@list (@list Z))) (initial_winners: (@list Z)) (count: Z) (width: Z) (words: Z) (minimum_letters: Z) (maximum_letters: Z) (winners: Z) (minimums: (@list Z)) (maximums: (@list Z)) (row: Z) (retval: Z)  (PreH1 : (LetterExtreme 0 ((@Znth (@list Z)) (row) (dictionary) ((@nil Z))) width retval )) (PreH2 : (row < count)) (PreH3 : (0 <= row)) (PreH4 : (row <= count)) (PreH5 : (1 <= count)) (PreH6 : (count <= 3000)) (PreH7 : (1 <= width)) (PreH8 : (width <= 3000)) (PreH9 : (DictionaryExtremaPrefix dictionary width minimums maximums row )),
  (IntArray.full minimum_letters count ((@replace_Znth Z) (row) (retval) (minimums)) )
  **  (IntArray2.full words 3000 3000 dictionary )
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "minimum_letters" ) )) # Ptr  |-> minimum_letters)
  **  ((( &( "maximum_letters" ) )) # Ptr  |-> maximum_letters)
  **  ((( &( "winners" ) )) # Ptr  |-> winners)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  (IntArray.full maximum_letters count maximums )
  **  (IntArray.full winners count initial_winners )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition dictionary_winners_safety_wit_4 :=
forall (dictionary: (@list (@list Z))) (initial_winners: (@list Z)) (count: Z) (width: Z) (words: Z) (minimum_letters: Z) (maximum_letters: Z) (winners: Z) (minimums: (@list Z)) (maximums: (@list Z)) (row: Z) (retval: Z) (retval_2: Z)  (PreH1 : (LetterExtreme 1 ((@Znth (@list Z)) (row) (dictionary) ((@nil Z))) width retval_2 )) (PreH2 : (LetterExtreme 0 ((@Znth (@list Z)) (row) (dictionary) ((@nil Z))) width retval )) (PreH3 : (row < count)) (PreH4 : (0 <= row)) (PreH5 : (row <= count)) (PreH6 : (1 <= count)) (PreH7 : (count <= 3000)) (PreH8 : (1 <= width)) (PreH9 : (width <= 3000)) (PreH10 : (DictionaryExtremaPrefix dictionary width minimums maximums row )),
  (IntArray.full maximum_letters count ((@replace_Znth Z) (row) (retval_2) (maximums)) )
  **  (IntArray2.full words 3000 3000 dictionary )
  **  (IntArray.full minimum_letters count ((@replace_Znth Z) (row) (retval) (minimums)) )
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "minimum_letters" ) )) # Ptr  |-> minimum_letters)
  **  ((( &( "maximum_letters" ) )) # Ptr  |-> maximum_letters)
  **  ((( &( "winners" ) )) # Ptr  |-> winners)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  (IntArray.full winners count initial_winners )
|--
  “ ((row + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (row + 1 )) ”
.

Definition dictionary_winners_safety_wit_5 :=
forall (dictionary: (@list (@list Z))) (initial_winners: (@list Z)) (count: Z) (width: Z) (words: Z) (minimum_letters: Z) (maximum_letters: Z) (winners: Z) (minimums: (@list Z)) (maximums: (@list Z)) (row: Z) (retval: Z) (retval_2: Z)  (PreH1 : (LetterExtreme 1 ((@Znth (@list Z)) (row) (dictionary) ((@nil Z))) width retval_2 )) (PreH2 : (LetterExtreme 0 ((@Znth (@list Z)) (row) (dictionary) ((@nil Z))) width retval )) (PreH3 : (row < count)) (PreH4 : (0 <= row)) (PreH5 : (row <= count)) (PreH6 : (1 <= count)) (PreH7 : (count <= 3000)) (PreH8 : (1 <= width)) (PreH9 : (width <= 3000)) (PreH10 : (DictionaryExtremaPrefix dictionary width minimums maximums row )),
  (IntArray.full maximum_letters count ((@replace_Znth Z) (row) (retval_2) (maximums)) )
  **  (IntArray2.full words 3000 3000 dictionary )
  **  (IntArray.full minimum_letters count ((@replace_Znth Z) (row) (retval) (minimums)) )
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "minimum_letters" ) )) # Ptr  |-> minimum_letters)
  **  ((( &( "maximum_letters" ) )) # Ptr  |-> maximum_letters)
  **  ((( &( "winners" ) )) # Ptr  |-> winners)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  (IntArray.full winners count initial_winners )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition dictionary_winners_safety_wit_6 :=
forall (dictionary: (@list (@list Z))) (initial_winners: (@list Z)) (count: Z) (width: Z) (words: Z) (minimum_letters: Z) (maximum_letters: Z) (winners: Z) (minimums: (@list Z)) (maximums: (@list Z)) (row: Z)  (PreH1 : (row >= count)) (PreH2 : (0 <= row)) (PreH3 : (row <= count)) (PreH4 : (1 <= count)) (PreH5 : (count <= 3000)) (PreH6 : (1 <= width)) (PreH7 : (width <= 3000)) (PreH8 : (DictionaryExtremaPrefix dictionary width minimums maximums row )),
  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "minimum_letters" ) )) # Ptr  |-> minimum_letters)
  **  ((( &( "maximum_letters" ) )) # Ptr  |-> maximum_letters)
  **  ((( &( "winners" ) )) # Ptr  |-> winners)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  (IntArray2.full words 3000 3000 dictionary )
  **  (IntArray.full minimum_letters count minimums )
  **  (IntArray.full maximum_letters count maximums )
  **  (IntArray.full winners count initial_winners )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition dictionary_winners_safety_wit_7 :=
forall (dictionary: (@list (@list Z))) (count: Z) (width: Z) (words: Z) (minimum_letters: Z) (maximum_letters: Z) (winners: Z) (minimums: (@list Z)) (maximums: (@list Z)) (flags: (@list Z)) (row: Z)  (PreH1 : (row < count)) (PreH2 : (0 <= row)) (PreH3 : (row <= count)) (PreH4 : (1 <= count)) (PreH5 : (count <= 3000)) (PreH6 : (1 <= width)) (PreH7 : (width <= 3000)) (PreH8 : (DictionaryExtremaPrefix dictionary width minimums maximums count )) (PreH9 : (DictionaryWinnerPrefix dictionary count width flags row )),
  ((( &( "can_win" ) )) # Int  |->_)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "minimum_letters" ) )) # Ptr  |-> minimum_letters)
  **  ((( &( "maximum_letters" ) )) # Ptr  |-> maximum_letters)
  **  ((( &( "winners" ) )) # Ptr  |-> winners)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  (IntArray2.full words 3000 3000 dictionary )
  **  (IntArray.full minimum_letters count minimums )
  **  (IntArray.full maximum_letters count maximums )
  **  (IntArray.full winners count flags )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition dictionary_winners_safety_wit_8 :=
forall (dictionary: (@list (@list Z))) (count: Z) (width: Z) (words: Z) (minimum_letters: Z) (maximum_letters: Z) (winners: Z) (minimums: (@list Z)) (maximums: (@list Z)) (flags: (@list Z)) (row: Z)  (PreH1 : (row < count)) (PreH2 : (0 <= row)) (PreH3 : (row <= count)) (PreH4 : (1 <= count)) (PreH5 : (count <= 3000)) (PreH6 : (1 <= width)) (PreH7 : (width <= 3000)) (PreH8 : (DictionaryExtremaPrefix dictionary width minimums maximums count )) (PreH9 : (DictionaryWinnerPrefix dictionary count width flags row )),
  ((( &( "other" ) )) # Int  |->_)
  **  (IntArray.full minimum_letters count minimums )
  **  ((( &( "candidate_minimum" ) )) # Int  |-> (Znth row minimums 0))
  **  ((( &( "can_win" ) )) # Int  |-> 1)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "minimum_letters" ) )) # Ptr  |-> minimum_letters)
  **  ((( &( "maximum_letters" ) )) # Ptr  |-> maximum_letters)
  **  ((( &( "winners" ) )) # Ptr  |-> winners)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  (IntArray2.full words 3000 3000 dictionary )
  **  (IntArray.full maximum_letters count maximums )
  **  (IntArray.full winners count flags )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition dictionary_winners_safety_wit_9 :=
forall (dictionary: (@list (@list Z))) (count: Z) (width: Z) (words: Z) (minimum_letters: Z) (maximum_letters: Z) (winners: Z) (minimums: (@list Z)) (maximums: (@list Z)) (flags: (@list Z)) (row: Z) (other: Z) (candidate_minimum: Z) (can_win: Z)  (PreH1 : (candidate_minimum >= (Znth other maximums 0))) (PreH2 : (other <> row)) (PreH3 : (other < count)) (PreH4 : (0 <= row)) (PreH5 : (row < count)) (PreH6 : (1 <= count)) (PreH7 : (count <= 3000)) (PreH8 : (0 <= other)) (PreH9 : (other <= count)) (PreH10 : (1 <= width)) (PreH11 : (width <= 3000)) (PreH12 : (candidate_minimum = ((@Znth Z) (row) (minimums) (0)))) (PreH13 : (can_win = 1)) (PreH14 : (SmallerThanOtherMaxima candidate_minimum maximums row other )) (PreH15 : (DictionaryExtremaPrefix dictionary width minimums maximums count )) (PreH16 : (DictionaryWinnerPrefix dictionary count width flags row )),
  (IntArray.full maximum_letters count maximums )
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "minimum_letters" ) )) # Ptr  |-> minimum_letters)
  **  ((( &( "maximum_letters" ) )) # Ptr  |-> maximum_letters)
  **  ((( &( "winners" ) )) # Ptr  |-> winners)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "other" ) )) # Int  |-> other)
  **  ((( &( "candidate_minimum" ) )) # Int  |-> candidate_minimum)
  **  ((( &( "can_win" ) )) # Int  |-> can_win)
  **  (IntArray2.full words 3000 3000 dictionary )
  **  (IntArray.full minimum_letters count minimums )
  **  (IntArray.full winners count flags )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition dictionary_winners_safety_wit_10 :=
forall (dictionary: (@list (@list Z))) (count: Z) (width: Z) (words: Z) (minimum_letters: Z) (maximum_letters: Z) (winners: Z) (minimums: (@list Z)) (maximums: (@list Z)) (flags: (@list Z)) (row: Z) (other: Z) (candidate_minimum: Z) (can_win: Z)  (PreH1 : (candidate_minimum >= (Znth other maximums 0))) (PreH2 : (other <> row)) (PreH3 : (other < count)) (PreH4 : (0 <= row)) (PreH5 : (row < count)) (PreH6 : (1 <= count)) (PreH7 : (count <= 3000)) (PreH8 : (0 <= other)) (PreH9 : (other <= count)) (PreH10 : (1 <= width)) (PreH11 : (width <= 3000)) (PreH12 : (candidate_minimum = ((@Znth Z) (row) (minimums) (0)))) (PreH13 : (can_win = 0)) (PreH14 : ~((SmallerThanOtherMaxima candidate_minimum maximums row other ))) (PreH15 : (DictionaryExtremaPrefix dictionary width minimums maximums count )) (PreH16 : (DictionaryWinnerPrefix dictionary count width flags row )),
  (IntArray.full maximum_letters count maximums )
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "minimum_letters" ) )) # Ptr  |-> minimum_letters)
  **  ((( &( "maximum_letters" ) )) # Ptr  |-> maximum_letters)
  **  ((( &( "winners" ) )) # Ptr  |-> winners)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "other" ) )) # Int  |-> other)
  **  ((( &( "candidate_minimum" ) )) # Int  |-> candidate_minimum)
  **  ((( &( "can_win" ) )) # Int  |-> can_win)
  **  (IntArray2.full words 3000 3000 dictionary )
  **  (IntArray.full minimum_letters count minimums )
  **  (IntArray.full winners count flags )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition dictionary_winners_safety_wit_11 :=
forall (dictionary: (@list (@list Z))) (count: Z) (width: Z) (words: Z) (minimum_letters: Z) (maximum_letters: Z) (winners: Z) (minimums: (@list Z)) (maximums: (@list Z)) (flags: (@list Z)) (row: Z) (other: Z) (candidate_minimum: Z) (can_win: Z)  (PreH1 : (candidate_minimum >= (Znth other maximums 0))) (PreH2 : (other <> row)) (PreH3 : (other < count)) (PreH4 : (0 <= row)) (PreH5 : (row < count)) (PreH6 : (1 <= count)) (PreH7 : (count <= 3000)) (PreH8 : (0 <= other)) (PreH9 : (other <= count)) (PreH10 : (1 <= width)) (PreH11 : (width <= 3000)) (PreH12 : (candidate_minimum = ((@Znth Z) (row) (minimums) (0)))) (PreH13 : (can_win = 1)) (PreH14 : (SmallerThanOtherMaxima candidate_minimum maximums row other )) (PreH15 : (DictionaryExtremaPrefix dictionary width minimums maximums count )) (PreH16 : (DictionaryWinnerPrefix dictionary count width flags row )),
  (IntArray.full maximum_letters count maximums )
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "minimum_letters" ) )) # Ptr  |-> minimum_letters)
  **  ((( &( "maximum_letters" ) )) # Ptr  |-> maximum_letters)
  **  ((( &( "winners" ) )) # Ptr  |-> winners)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "other" ) )) # Int  |-> other)
  **  ((( &( "candidate_minimum" ) )) # Int  |-> candidate_minimum)
  **  ((( &( "can_win" ) )) # Int  |-> 0)
  **  (IntArray2.full words 3000 3000 dictionary )
  **  (IntArray.full minimum_letters count minimums )
  **  (IntArray.full winners count flags )
|--
  “ ((other + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (other + 1 )) ”
.

Definition dictionary_winners_safety_wit_12 :=
forall (dictionary: (@list (@list Z))) (count: Z) (width: Z) (words: Z) (minimum_letters: Z) (maximum_letters: Z) (winners: Z) (minimums: (@list Z)) (maximums: (@list Z)) (flags: (@list Z)) (row: Z) (other: Z) (candidate_minimum: Z) (can_win: Z)  (PreH1 : (candidate_minimum >= (Znth other maximums 0))) (PreH2 : (other <> row)) (PreH3 : (other < count)) (PreH4 : (0 <= row)) (PreH5 : (row < count)) (PreH6 : (1 <= count)) (PreH7 : (count <= 3000)) (PreH8 : (0 <= other)) (PreH9 : (other <= count)) (PreH10 : (1 <= width)) (PreH11 : (width <= 3000)) (PreH12 : (candidate_minimum = ((@Znth Z) (row) (minimums) (0)))) (PreH13 : (can_win = 1)) (PreH14 : (SmallerThanOtherMaxima candidate_minimum maximums row other )) (PreH15 : (DictionaryExtremaPrefix dictionary width minimums maximums count )) (PreH16 : (DictionaryWinnerPrefix dictionary count width flags row )),
  (IntArray.full maximum_letters count maximums )
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "minimum_letters" ) )) # Ptr  |-> minimum_letters)
  **  ((( &( "maximum_letters" ) )) # Ptr  |-> maximum_letters)
  **  ((( &( "winners" ) )) # Ptr  |-> winners)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "other" ) )) # Int  |-> other)
  **  ((( &( "candidate_minimum" ) )) # Int  |-> candidate_minimum)
  **  ((( &( "can_win" ) )) # Int  |-> 0)
  **  (IntArray2.full words 3000 3000 dictionary )
  **  (IntArray.full minimum_letters count minimums )
  **  (IntArray.full winners count flags )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition dictionary_winners_safety_wit_13 :=
forall (dictionary: (@list (@list Z))) (count: Z) (width: Z) (words: Z) (minimum_letters: Z) (maximum_letters: Z) (winners: Z) (minimums: (@list Z)) (maximums: (@list Z)) (flags: (@list Z)) (row: Z) (other: Z) (candidate_minimum: Z) (can_win: Z)  (PreH1 : (candidate_minimum >= (Znth other maximums 0))) (PreH2 : (other <> row)) (PreH3 : (other < count)) (PreH4 : (0 <= row)) (PreH5 : (row < count)) (PreH6 : (1 <= count)) (PreH7 : (count <= 3000)) (PreH8 : (0 <= other)) (PreH9 : (other <= count)) (PreH10 : (1 <= width)) (PreH11 : (width <= 3000)) (PreH12 : (candidate_minimum = ((@Znth Z) (row) (minimums) (0)))) (PreH13 : (can_win = 0)) (PreH14 : ~((SmallerThanOtherMaxima candidate_minimum maximums row other ))) (PreH15 : (DictionaryExtremaPrefix dictionary width minimums maximums count )) (PreH16 : (DictionaryWinnerPrefix dictionary count width flags row )),
  (IntArray.full maximum_letters count maximums )
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "minimum_letters" ) )) # Ptr  |-> minimum_letters)
  **  ((( &( "maximum_letters" ) )) # Ptr  |-> maximum_letters)
  **  ((( &( "winners" ) )) # Ptr  |-> winners)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "other" ) )) # Int  |-> other)
  **  ((( &( "candidate_minimum" ) )) # Int  |-> candidate_minimum)
  **  ((( &( "can_win" ) )) # Int  |-> 0)
  **  (IntArray2.full words 3000 3000 dictionary )
  **  (IntArray.full minimum_letters count minimums )
  **  (IntArray.full winners count flags )
|--
  “ ((other + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (other + 1 )) ”
.

Definition dictionary_winners_safety_wit_14 :=
forall (dictionary: (@list (@list Z))) (count: Z) (width: Z) (words: Z) (minimum_letters: Z) (maximum_letters: Z) (winners: Z) (minimums: (@list Z)) (maximums: (@list Z)) (flags: (@list Z)) (row: Z) (other: Z) (candidate_minimum: Z) (can_win: Z)  (PreH1 : (candidate_minimum >= (Znth other maximums 0))) (PreH2 : (other <> row)) (PreH3 : (other < count)) (PreH4 : (0 <= row)) (PreH5 : (row < count)) (PreH6 : (1 <= count)) (PreH7 : (count <= 3000)) (PreH8 : (0 <= other)) (PreH9 : (other <= count)) (PreH10 : (1 <= width)) (PreH11 : (width <= 3000)) (PreH12 : (candidate_minimum = ((@Znth Z) (row) (minimums) (0)))) (PreH13 : (can_win = 0)) (PreH14 : ~((SmallerThanOtherMaxima candidate_minimum maximums row other ))) (PreH15 : (DictionaryExtremaPrefix dictionary width minimums maximums count )) (PreH16 : (DictionaryWinnerPrefix dictionary count width flags row )),
  (IntArray.full maximum_letters count maximums )
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "minimum_letters" ) )) # Ptr  |-> minimum_letters)
  **  ((( &( "maximum_letters" ) )) # Ptr  |-> maximum_letters)
  **  ((( &( "winners" ) )) # Ptr  |-> winners)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "other" ) )) # Int  |-> other)
  **  ((( &( "candidate_minimum" ) )) # Int  |-> candidate_minimum)
  **  ((( &( "can_win" ) )) # Int  |-> 0)
  **  (IntArray2.full words 3000 3000 dictionary )
  **  (IntArray.full minimum_letters count minimums )
  **  (IntArray.full winners count flags )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition dictionary_winners_safety_wit_15 :=
forall (dictionary: (@list (@list Z))) (count: Z) (width: Z) (words: Z) (minimum_letters: Z) (maximum_letters: Z) (winners: Z) (minimums: (@list Z)) (maximums: (@list Z)) (flags: (@list Z)) (row: Z) (other: Z) (candidate_minimum: Z) (can_win: Z)  (PreH1 : (candidate_minimum < (Znth other maximums 0))) (PreH2 : (other <> row)) (PreH3 : (other < count)) (PreH4 : (0 <= row)) (PreH5 : (row < count)) (PreH6 : (1 <= count)) (PreH7 : (count <= 3000)) (PreH8 : (0 <= other)) (PreH9 : (other <= count)) (PreH10 : (1 <= width)) (PreH11 : (width <= 3000)) (PreH12 : (candidate_minimum = ((@Znth Z) (row) (minimums) (0)))) (PreH13 : (can_win = 1)) (PreH14 : (SmallerThanOtherMaxima candidate_minimum maximums row other )) (PreH15 : (DictionaryExtremaPrefix dictionary width minimums maximums count )) (PreH16 : (DictionaryWinnerPrefix dictionary count width flags row )),
  (IntArray.full maximum_letters count maximums )
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "minimum_letters" ) )) # Ptr  |-> minimum_letters)
  **  ((( &( "maximum_letters" ) )) # Ptr  |-> maximum_letters)
  **  ((( &( "winners" ) )) # Ptr  |-> winners)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "other" ) )) # Int  |-> other)
  **  ((( &( "candidate_minimum" ) )) # Int  |-> candidate_minimum)
  **  ((( &( "can_win" ) )) # Int  |-> can_win)
  **  (IntArray2.full words 3000 3000 dictionary )
  **  (IntArray.full minimum_letters count minimums )
  **  (IntArray.full winners count flags )
|--
  “ ((other + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (other + 1 )) ”
.

Definition dictionary_winners_safety_wit_16 :=
forall (dictionary: (@list (@list Z))) (count: Z) (width: Z) (words: Z) (minimum_letters: Z) (maximum_letters: Z) (winners: Z) (minimums: (@list Z)) (maximums: (@list Z)) (flags: (@list Z)) (row: Z) (other: Z) (candidate_minimum: Z) (can_win: Z)  (PreH1 : (candidate_minimum < (Znth other maximums 0))) (PreH2 : (other <> row)) (PreH3 : (other < count)) (PreH4 : (0 <= row)) (PreH5 : (row < count)) (PreH6 : (1 <= count)) (PreH7 : (count <= 3000)) (PreH8 : (0 <= other)) (PreH9 : (other <= count)) (PreH10 : (1 <= width)) (PreH11 : (width <= 3000)) (PreH12 : (candidate_minimum = ((@Znth Z) (row) (minimums) (0)))) (PreH13 : (can_win = 1)) (PreH14 : (SmallerThanOtherMaxima candidate_minimum maximums row other )) (PreH15 : (DictionaryExtremaPrefix dictionary width minimums maximums count )) (PreH16 : (DictionaryWinnerPrefix dictionary count width flags row )),
  (IntArray.full maximum_letters count maximums )
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "minimum_letters" ) )) # Ptr  |-> minimum_letters)
  **  ((( &( "maximum_letters" ) )) # Ptr  |-> maximum_letters)
  **  ((( &( "winners" ) )) # Ptr  |-> winners)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "other" ) )) # Int  |-> other)
  **  ((( &( "candidate_minimum" ) )) # Int  |-> candidate_minimum)
  **  ((( &( "can_win" ) )) # Int  |-> can_win)
  **  (IntArray2.full words 3000 3000 dictionary )
  **  (IntArray.full minimum_letters count minimums )
  **  (IntArray.full winners count flags )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition dictionary_winners_safety_wit_17 :=
forall (dictionary: (@list (@list Z))) (count: Z) (width: Z) (words: Z) (minimum_letters: Z) (maximum_letters: Z) (winners: Z) (minimums: (@list Z)) (maximums: (@list Z)) (flags: (@list Z)) (row: Z) (other: Z) (candidate_minimum: Z) (can_win: Z)  (PreH1 : (candidate_minimum < (Znth other maximums 0))) (PreH2 : (other <> row)) (PreH3 : (other < count)) (PreH4 : (0 <= row)) (PreH5 : (row < count)) (PreH6 : (1 <= count)) (PreH7 : (count <= 3000)) (PreH8 : (0 <= other)) (PreH9 : (other <= count)) (PreH10 : (1 <= width)) (PreH11 : (width <= 3000)) (PreH12 : (candidate_minimum = ((@Znth Z) (row) (minimums) (0)))) (PreH13 : (can_win = 0)) (PreH14 : ~((SmallerThanOtherMaxima candidate_minimum maximums row other ))) (PreH15 : (DictionaryExtremaPrefix dictionary width minimums maximums count )) (PreH16 : (DictionaryWinnerPrefix dictionary count width flags row )),
  (IntArray.full maximum_letters count maximums )
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "minimum_letters" ) )) # Ptr  |-> minimum_letters)
  **  ((( &( "maximum_letters" ) )) # Ptr  |-> maximum_letters)
  **  ((( &( "winners" ) )) # Ptr  |-> winners)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "other" ) )) # Int  |-> other)
  **  ((( &( "candidate_minimum" ) )) # Int  |-> candidate_minimum)
  **  ((( &( "can_win" ) )) # Int  |-> can_win)
  **  (IntArray2.full words 3000 3000 dictionary )
  **  (IntArray.full minimum_letters count minimums )
  **  (IntArray.full winners count flags )
|--
  “ ((other + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (other + 1 )) ”
.

Definition dictionary_winners_safety_wit_18 :=
forall (dictionary: (@list (@list Z))) (count: Z) (width: Z) (words: Z) (minimum_letters: Z) (maximum_letters: Z) (winners: Z) (minimums: (@list Z)) (maximums: (@list Z)) (flags: (@list Z)) (row: Z) (other: Z) (candidate_minimum: Z) (can_win: Z)  (PreH1 : (candidate_minimum < (Znth other maximums 0))) (PreH2 : (other <> row)) (PreH3 : (other < count)) (PreH4 : (0 <= row)) (PreH5 : (row < count)) (PreH6 : (1 <= count)) (PreH7 : (count <= 3000)) (PreH8 : (0 <= other)) (PreH9 : (other <= count)) (PreH10 : (1 <= width)) (PreH11 : (width <= 3000)) (PreH12 : (candidate_minimum = ((@Znth Z) (row) (minimums) (0)))) (PreH13 : (can_win = 0)) (PreH14 : ~((SmallerThanOtherMaxima candidate_minimum maximums row other ))) (PreH15 : (DictionaryExtremaPrefix dictionary width minimums maximums count )) (PreH16 : (DictionaryWinnerPrefix dictionary count width flags row )),
  (IntArray.full maximum_letters count maximums )
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "minimum_letters" ) )) # Ptr  |-> minimum_letters)
  **  ((( &( "maximum_letters" ) )) # Ptr  |-> maximum_letters)
  **  ((( &( "winners" ) )) # Ptr  |-> winners)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "other" ) )) # Int  |-> other)
  **  ((( &( "candidate_minimum" ) )) # Int  |-> candidate_minimum)
  **  ((( &( "can_win" ) )) # Int  |-> can_win)
  **  (IntArray2.full words 3000 3000 dictionary )
  **  (IntArray.full minimum_letters count minimums )
  **  (IntArray.full winners count flags )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition dictionary_winners_safety_wit_19 :=
forall (dictionary: (@list (@list Z))) (count: Z) (width: Z) (words: Z) (minimum_letters: Z) (maximum_letters: Z) (winners: Z) (minimums: (@list Z)) (maximums: (@list Z)) (flags: (@list Z)) (row: Z) (other: Z) (candidate_minimum: Z) (can_win: Z)  (PreH1 : (other = row)) (PreH2 : (other < count)) (PreH3 : (0 <= row)) (PreH4 : (row < count)) (PreH5 : (1 <= count)) (PreH6 : (count <= 3000)) (PreH7 : (0 <= other)) (PreH8 : (other <= count)) (PreH9 : (1 <= width)) (PreH10 : (width <= 3000)) (PreH11 : (candidate_minimum = ((@Znth Z) (row) (minimums) (0)))) (PreH12 : (can_win = 1)) (PreH13 : (SmallerThanOtherMaxima candidate_minimum maximums row other )) (PreH14 : (DictionaryExtremaPrefix dictionary width minimums maximums count )) (PreH15 : (DictionaryWinnerPrefix dictionary count width flags row )),
  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "minimum_letters" ) )) # Ptr  |-> minimum_letters)
  **  ((( &( "maximum_letters" ) )) # Ptr  |-> maximum_letters)
  **  ((( &( "winners" ) )) # Ptr  |-> winners)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "other" ) )) # Int  |-> other)
  **  ((( &( "candidate_minimum" ) )) # Int  |-> candidate_minimum)
  **  ((( &( "can_win" ) )) # Int  |-> can_win)
  **  (IntArray2.full words 3000 3000 dictionary )
  **  (IntArray.full minimum_letters count minimums )
  **  (IntArray.full maximum_letters count maximums )
  **  (IntArray.full winners count flags )
|--
  “ ((other + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (other + 1 )) ”
.

Definition dictionary_winners_safety_wit_20 :=
forall (dictionary: (@list (@list Z))) (count: Z) (width: Z) (words: Z) (minimum_letters: Z) (maximum_letters: Z) (winners: Z) (minimums: (@list Z)) (maximums: (@list Z)) (flags: (@list Z)) (row: Z) (other: Z) (candidate_minimum: Z) (can_win: Z)  (PreH1 : (other = row)) (PreH2 : (other < count)) (PreH3 : (0 <= row)) (PreH4 : (row < count)) (PreH5 : (1 <= count)) (PreH6 : (count <= 3000)) (PreH7 : (0 <= other)) (PreH8 : (other <= count)) (PreH9 : (1 <= width)) (PreH10 : (width <= 3000)) (PreH11 : (candidate_minimum = ((@Znth Z) (row) (minimums) (0)))) (PreH12 : (can_win = 1)) (PreH13 : (SmallerThanOtherMaxima candidate_minimum maximums row other )) (PreH14 : (DictionaryExtremaPrefix dictionary width minimums maximums count )) (PreH15 : (DictionaryWinnerPrefix dictionary count width flags row )),
  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "minimum_letters" ) )) # Ptr  |-> minimum_letters)
  **  ((( &( "maximum_letters" ) )) # Ptr  |-> maximum_letters)
  **  ((( &( "winners" ) )) # Ptr  |-> winners)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "other" ) )) # Int  |-> other)
  **  ((( &( "candidate_minimum" ) )) # Int  |-> candidate_minimum)
  **  ((( &( "can_win" ) )) # Int  |-> can_win)
  **  (IntArray2.full words 3000 3000 dictionary )
  **  (IntArray.full minimum_letters count minimums )
  **  (IntArray.full maximum_letters count maximums )
  **  (IntArray.full winners count flags )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition dictionary_winners_safety_wit_21 :=
forall (dictionary: (@list (@list Z))) (count: Z) (width: Z) (words: Z) (minimum_letters: Z) (maximum_letters: Z) (winners: Z) (minimums: (@list Z)) (maximums: (@list Z)) (flags: (@list Z)) (row: Z) (other: Z) (candidate_minimum: Z) (can_win: Z)  (PreH1 : (other = row)) (PreH2 : (other < count)) (PreH3 : (0 <= row)) (PreH4 : (row < count)) (PreH5 : (1 <= count)) (PreH6 : (count <= 3000)) (PreH7 : (0 <= other)) (PreH8 : (other <= count)) (PreH9 : (1 <= width)) (PreH10 : (width <= 3000)) (PreH11 : (candidate_minimum = ((@Znth Z) (row) (minimums) (0)))) (PreH12 : (can_win = 0)) (PreH13 : ~((SmallerThanOtherMaxima candidate_minimum maximums row other ))) (PreH14 : (DictionaryExtremaPrefix dictionary width minimums maximums count )) (PreH15 : (DictionaryWinnerPrefix dictionary count width flags row )),
  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "minimum_letters" ) )) # Ptr  |-> minimum_letters)
  **  ((( &( "maximum_letters" ) )) # Ptr  |-> maximum_letters)
  **  ((( &( "winners" ) )) # Ptr  |-> winners)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "other" ) )) # Int  |-> other)
  **  ((( &( "candidate_minimum" ) )) # Int  |-> candidate_minimum)
  **  ((( &( "can_win" ) )) # Int  |-> can_win)
  **  (IntArray2.full words 3000 3000 dictionary )
  **  (IntArray.full minimum_letters count minimums )
  **  (IntArray.full maximum_letters count maximums )
  **  (IntArray.full winners count flags )
|--
  “ ((other + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (other + 1 )) ”
.

Definition dictionary_winners_safety_wit_22 :=
forall (dictionary: (@list (@list Z))) (count: Z) (width: Z) (words: Z) (minimum_letters: Z) (maximum_letters: Z) (winners: Z) (minimums: (@list Z)) (maximums: (@list Z)) (flags: (@list Z)) (row: Z) (other: Z) (candidate_minimum: Z) (can_win: Z)  (PreH1 : (other = row)) (PreH2 : (other < count)) (PreH3 : (0 <= row)) (PreH4 : (row < count)) (PreH5 : (1 <= count)) (PreH6 : (count <= 3000)) (PreH7 : (0 <= other)) (PreH8 : (other <= count)) (PreH9 : (1 <= width)) (PreH10 : (width <= 3000)) (PreH11 : (candidate_minimum = ((@Znth Z) (row) (minimums) (0)))) (PreH12 : (can_win = 0)) (PreH13 : ~((SmallerThanOtherMaxima candidate_minimum maximums row other ))) (PreH14 : (DictionaryExtremaPrefix dictionary width minimums maximums count )) (PreH15 : (DictionaryWinnerPrefix dictionary count width flags row )),
  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "minimum_letters" ) )) # Ptr  |-> minimum_letters)
  **  ((( &( "maximum_letters" ) )) # Ptr  |-> maximum_letters)
  **  ((( &( "winners" ) )) # Ptr  |-> winners)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "other" ) )) # Int  |-> other)
  **  ((( &( "candidate_minimum" ) )) # Int  |-> candidate_minimum)
  **  ((( &( "can_win" ) )) # Int  |-> can_win)
  **  (IntArray2.full words 3000 3000 dictionary )
  **  (IntArray.full minimum_letters count minimums )
  **  (IntArray.full maximum_letters count maximums )
  **  (IntArray.full winners count flags )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition dictionary_winners_safety_wit_23 :=
forall (dictionary: (@list (@list Z))) (count: Z) (width: Z) (words: Z) (minimum_letters: Z) (maximum_letters: Z) (winners: Z) (minimums: (@list Z)) (maximums: (@list Z)) (flags: (@list Z)) (row: Z) (other: Z) (candidate_minimum: Z) (can_win: Z)  (PreH1 : (other >= count)) (PreH2 : (0 <= row)) (PreH3 : (row < count)) (PreH4 : (1 <= count)) (PreH5 : (count <= 3000)) (PreH6 : (0 <= other)) (PreH7 : (other <= count)) (PreH8 : (1 <= width)) (PreH9 : (width <= 3000)) (PreH10 : (candidate_minimum = ((@Znth Z) (row) (minimums) (0)))) (PreH11 : (can_win = 1)) (PreH12 : (SmallerThanOtherMaxima candidate_minimum maximums row other )) (PreH13 : (DictionaryExtremaPrefix dictionary width minimums maximums count )) (PreH14 : (DictionaryWinnerPrefix dictionary count width flags row )),
  (IntArray.full winners count ((@replace_Znth Z) (row) (can_win) (flags)) )
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "minimum_letters" ) )) # Ptr  |-> minimum_letters)
  **  ((( &( "maximum_letters" ) )) # Ptr  |-> maximum_letters)
  **  ((( &( "winners" ) )) # Ptr  |-> winners)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "other" ) )) # Int  |-> other)
  **  ((( &( "candidate_minimum" ) )) # Int  |-> candidate_minimum)
  **  ((( &( "can_win" ) )) # Int  |-> can_win)
  **  (IntArray2.full words 3000 3000 dictionary )
  **  (IntArray.full minimum_letters count minimums )
  **  (IntArray.full maximum_letters count maximums )
|--
  “ ((row + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (row + 1 )) ”
.

Definition dictionary_winners_safety_wit_24 :=
forall (dictionary: (@list (@list Z))) (count: Z) (width: Z) (words: Z) (minimum_letters: Z) (maximum_letters: Z) (winners: Z) (minimums: (@list Z)) (maximums: (@list Z)) (flags: (@list Z)) (row: Z) (other: Z) (candidate_minimum: Z) (can_win: Z)  (PreH1 : (other >= count)) (PreH2 : (0 <= row)) (PreH3 : (row < count)) (PreH4 : (1 <= count)) (PreH5 : (count <= 3000)) (PreH6 : (0 <= other)) (PreH7 : (other <= count)) (PreH8 : (1 <= width)) (PreH9 : (width <= 3000)) (PreH10 : (candidate_minimum = ((@Znth Z) (row) (minimums) (0)))) (PreH11 : (can_win = 1)) (PreH12 : (SmallerThanOtherMaxima candidate_minimum maximums row other )) (PreH13 : (DictionaryExtremaPrefix dictionary width minimums maximums count )) (PreH14 : (DictionaryWinnerPrefix dictionary count width flags row )),
  (IntArray.full winners count ((@replace_Znth Z) (row) (can_win) (flags)) )
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "minimum_letters" ) )) # Ptr  |-> minimum_letters)
  **  ((( &( "maximum_letters" ) )) # Ptr  |-> maximum_letters)
  **  ((( &( "winners" ) )) # Ptr  |-> winners)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "other" ) )) # Int  |-> other)
  **  ((( &( "candidate_minimum" ) )) # Int  |-> candidate_minimum)
  **  ((( &( "can_win" ) )) # Int  |-> can_win)
  **  (IntArray2.full words 3000 3000 dictionary )
  **  (IntArray.full minimum_letters count minimums )
  **  (IntArray.full maximum_letters count maximums )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition dictionary_winners_safety_wit_25 :=
forall (dictionary: (@list (@list Z))) (count: Z) (width: Z) (words: Z) (minimum_letters: Z) (maximum_letters: Z) (winners: Z) (minimums: (@list Z)) (maximums: (@list Z)) (flags: (@list Z)) (row: Z) (other: Z) (candidate_minimum: Z) (can_win: Z)  (PreH1 : (other >= count)) (PreH2 : (0 <= row)) (PreH3 : (row < count)) (PreH4 : (1 <= count)) (PreH5 : (count <= 3000)) (PreH6 : (0 <= other)) (PreH7 : (other <= count)) (PreH8 : (1 <= width)) (PreH9 : (width <= 3000)) (PreH10 : (candidate_minimum = ((@Znth Z) (row) (minimums) (0)))) (PreH11 : (can_win = 0)) (PreH12 : ~((SmallerThanOtherMaxima candidate_minimum maximums row other ))) (PreH13 : (DictionaryExtremaPrefix dictionary width minimums maximums count )) (PreH14 : (DictionaryWinnerPrefix dictionary count width flags row )),
  (IntArray.full winners count ((@replace_Znth Z) (row) (can_win) (flags)) )
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "minimum_letters" ) )) # Ptr  |-> minimum_letters)
  **  ((( &( "maximum_letters" ) )) # Ptr  |-> maximum_letters)
  **  ((( &( "winners" ) )) # Ptr  |-> winners)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "other" ) )) # Int  |-> other)
  **  ((( &( "candidate_minimum" ) )) # Int  |-> candidate_minimum)
  **  ((( &( "can_win" ) )) # Int  |-> can_win)
  **  (IntArray2.full words 3000 3000 dictionary )
  **  (IntArray.full minimum_letters count minimums )
  **  (IntArray.full maximum_letters count maximums )
|--
  “ ((row + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (row + 1 )) ”
.

Definition dictionary_winners_safety_wit_26 :=
forall (dictionary: (@list (@list Z))) (count: Z) (width: Z) (words: Z) (minimum_letters: Z) (maximum_letters: Z) (winners: Z) (minimums: (@list Z)) (maximums: (@list Z)) (flags: (@list Z)) (row: Z) (other: Z) (candidate_minimum: Z) (can_win: Z)  (PreH1 : (other >= count)) (PreH2 : (0 <= row)) (PreH3 : (row < count)) (PreH4 : (1 <= count)) (PreH5 : (count <= 3000)) (PreH6 : (0 <= other)) (PreH7 : (other <= count)) (PreH8 : (1 <= width)) (PreH9 : (width <= 3000)) (PreH10 : (candidate_minimum = ((@Znth Z) (row) (minimums) (0)))) (PreH11 : (can_win = 0)) (PreH12 : ~((SmallerThanOtherMaxima candidate_minimum maximums row other ))) (PreH13 : (DictionaryExtremaPrefix dictionary width minimums maximums count )) (PreH14 : (DictionaryWinnerPrefix dictionary count width flags row )),
  (IntArray.full winners count ((@replace_Znth Z) (row) (can_win) (flags)) )
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "minimum_letters" ) )) # Ptr  |-> minimum_letters)
  **  ((( &( "maximum_letters" ) )) # Ptr  |-> maximum_letters)
  **  ((( &( "winners" ) )) # Ptr  |-> winners)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "other" ) )) # Int  |-> other)
  **  ((( &( "candidate_minimum" ) )) # Int  |-> candidate_minimum)
  **  ((( &( "can_win" ) )) # Int  |-> can_win)
  **  (IntArray2.full words 3000 3000 dictionary )
  **  (IntArray.full minimum_letters count minimums )
  **  (IntArray.full maximum_letters count maximums )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition dictionary_winners_entail_wit_1 :=
(
forall (dictionary: (@list (@list Z))) (initial_minimums: (@list Z)) (initial_maximums: (@list Z)) (initial_winners: (@list Z)) (count: Z) (width: Z) (words: Z) (minimum_letters: Z) (maximum_letters: Z) (winners: Z)  (PreH1 : (1 <= count)) (PreH2 : (count <= 3000)) (PreH3 : (1 <= width)) (PreH4 : (width <= 3000)),
  (IntArray2.full words 3000 3000 dictionary )
  **  (IntArray.full minimum_letters count initial_minimums )
  **  (IntArray.full maximum_letters count initial_maximums )
  **  (IntArray.full winners count initial_winners )
|--
  EX (minimums: (@list Z))  (maximums: (@list Z)) ,
  “ (0 <= 0) ”
  &&  “ (0 <= count) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 3000) ”
  &&  “ (1 <= width) ”
  &&  “ (width <= 3000) ”
  &&  “ (DictionaryExtremaPrefix dictionary width minimums maximums 0 ) ”
  &&  (IntArray2.full words 3000 3000 dictionary )
  **  (IntArray.full minimum_letters count minimums )
  **  (IntArray.full maximum_letters count maximums )
  **  (IntArray.full winners count initial_winners )
) \/
(
forall (dictionary: (@list (@list Z))) (initial_minimums: (@list Z)) (initial_maximums: (@list Z)) (count: Z) (width: Z)  (PreH1 : (1 <= count)) (PreH2 : (count <= 3000)) (PreH3 : (1 <= width)) (PreH4 : (width <= 3000)),
  TT && emp 
|--
  “ (DictionaryExtremaPrefix dictionary width initial_minimums initial_maximums 0 ) ”
  &&  emp
).

Definition dictionary_winners_entail_wit_1_split_goal_1 :=
forall (dictionary: (@list (@list Z))) (initial_minimums: (@list Z)) (initial_maximums: (@list Z)) (count: Z) (width: Z)  (PreH1 : (1 <= count)) (PreH2 : (count <= 3000)) (PreH3 : (1 <= width)) (PreH4 : (width <= 3000)),
  (DictionaryExtremaPrefix dictionary width initial_minimums initial_maximums 0 )
.

Definition dictionary_winners_entail_wit_2 :=
(
forall (dictionary: (@list (@list Z))) (initial_winners: (@list Z)) (count: Z) (width: Z) (words: Z) (minimum_letters: Z) (maximum_letters: Z) (winners: Z) (minimums: (@list Z)) (maximums: (@list Z)) (row: Z) (retval: Z) (retval_2: Z)  (PreH1 : (LetterExtreme 1 ((@Znth (@list Z)) (row) (dictionary) ((@nil Z))) width retval_2 )) (PreH2 : (LetterExtreme 0 ((@Znth (@list Z)) (row) (dictionary) ((@nil Z))) width retval )) (PreH3 : (row < count)) (PreH4 : (0 <= row)) (PreH5 : (row <= count)) (PreH6 : (1 <= count)) (PreH7 : (count <= 3000)) (PreH8 : (1 <= width)) (PreH9 : (width <= 3000)) (PreH10 : (DictionaryExtremaPrefix dictionary width minimums maximums row )),
  (IntArray.full maximum_letters count ((@replace_Znth Z) (row) (retval_2) (maximums)) )
  **  (IntArray2.full words 3000 3000 dictionary )
  **  (IntArray.full minimum_letters count ((@replace_Znth Z) (row) (retval) (minimums)) )
  **  (IntArray.full winners count initial_winners )
|--
  EX (minimums_2: (@list Z))  (maximums_2: (@list Z)) ,
  “ (0 <= (row + 1 )) ”
  &&  “ ((row + 1 ) <= count) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 3000) ”
  &&  “ (1 <= width) ”
  &&  “ (width <= 3000) ”
  &&  “ (DictionaryExtremaPrefix dictionary width minimums_2 maximums_2 (row + 1 ) ) ”
  &&  (IntArray2.full words 3000 3000 dictionary )
  **  (IntArray.full minimum_letters count minimums_2 )
  **  (IntArray.full maximum_letters count maximums_2 )
  **  (IntArray.full winners count initial_winners )
) \/
(
forall (dictionary: (@list (@list Z))) (count: Z) (width: Z) (minimums: (@list Z)) (maximums: (@list Z)) (row: Z) (retval: Z) (retval_2: Z)  (PreH1 : (LetterExtreme 1 ((@Znth (@list Z)) (row) (dictionary) ((@nil Z))) width retval_2 )) (PreH2 : (LetterExtreme 0 ((@Znth (@list Z)) (row) (dictionary) ((@nil Z))) width retval )) (PreH3 : (row < count)) (PreH4 : (0 <= row)) (PreH5 : (row <= count)) (PreH6 : (1 <= count)) (PreH7 : (count <= 3000)) (PreH8 : (1 <= width)) (PreH9 : (width <= 3000)) (PreH10 : (DictionaryExtremaPrefix dictionary width minimums maximums row )),
  TT && emp 
|--
  “ (DictionaryExtremaPrefix dictionary width ((@replace_Znth Z) (row) (retval) (minimums)) ((@replace_Znth Z) (row) (retval_2) (maximums)) (row + 1 ) ) ”
  &&  emp
).

Definition dictionary_winners_entail_wit_2_split_goal_1 :=
forall (dictionary: (@list (@list Z))) (count: Z) (width: Z) (minimums: (@list Z)) (maximums: (@list Z)) (row: Z) (retval: Z) (retval_2: Z)  (PreH1 : (LetterExtreme 1 ((@Znth (@list Z)) (row) (dictionary) ((@nil Z))) width retval_2 )) (PreH2 : (LetterExtreme 0 ((@Znth (@list Z)) (row) (dictionary) ((@nil Z))) width retval )) (PreH3 : (row < count)) (PreH4 : (0 <= row)) (PreH5 : (row <= count)) (PreH6 : (1 <= count)) (PreH7 : (count <= 3000)) (PreH8 : (1 <= width)) (PreH9 : (width <= 3000)) (PreH10 : (DictionaryExtremaPrefix dictionary width minimums maximums row )),
  (DictionaryExtremaPrefix dictionary width ((@replace_Znth Z) (row) (retval) (minimums)) ((@replace_Znth Z) (row) (retval_2) (maximums)) (row + 1 ) )
.

Definition dictionary_winners_entail_wit_3 :=
(
forall (dictionary: (@list (@list Z))) (initial_winners: (@list Z)) (count: Z) (width: Z) (words: Z) (minimum_letters: Z) (maximum_letters: Z) (winners: Z) (minimums: (@list Z)) (maximums: (@list Z)) (row: Z)  (PreH1 : (row >= count)) (PreH2 : (0 <= row)) (PreH3 : (row <= count)) (PreH4 : (1 <= count)) (PreH5 : (count <= 3000)) (PreH6 : (1 <= width)) (PreH7 : (width <= 3000)) (PreH8 : (DictionaryExtremaPrefix dictionary width minimums maximums row )),
  (IntArray2.full words 3000 3000 dictionary )
  **  (IntArray.full minimum_letters count minimums )
  **  (IntArray.full maximum_letters count maximums )
  **  (IntArray.full winners count initial_winners )
|--
  EX (minimums_2: (@list Z))  (maximums_2: (@list Z))  (flags: (@list Z)) ,
  “ (0 <= 0) ”
  &&  “ (0 <= count) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 3000) ”
  &&  “ (1 <= width) ”
  &&  “ (width <= 3000) ”
  &&  “ (DictionaryExtremaPrefix dictionary width minimums_2 maximums_2 count ) ”
  &&  “ (DictionaryWinnerPrefix dictionary count width flags 0 ) ”
  &&  (IntArray2.full words 3000 3000 dictionary )
  **  (IntArray.full minimum_letters count minimums_2 )
  **  (IntArray.full maximum_letters count maximums_2 )
  **  (IntArray.full winners count flags )
) \/
(
forall (dictionary: (@list (@list Z))) (initial_winners: (@list Z)) (count: Z) (width: Z) (minimums: (@list Z)) (maximums: (@list Z)) (row: Z)  (PreH1 : (row >= count)) (PreH2 : (0 <= row)) (PreH3 : (row <= count)) (PreH4 : (1 <= count)) (PreH5 : (count <= 3000)) (PreH6 : (1 <= width)) (PreH7 : (width <= 3000)) (PreH8 : (DictionaryExtremaPrefix dictionary width minimums maximums row )),
  TT && emp 
|--
  “ (DictionaryWinnerPrefix dictionary count width initial_winners 0 ) ”
  &&  “ (DictionaryExtremaPrefix dictionary width minimums maximums count ) ”
  &&  emp
).

Definition dictionary_winners_entail_wit_3_split_goal_1 :=
forall (dictionary: (@list (@list Z))) (initial_winners: (@list Z)) (count: Z) (width: Z) (minimums: (@list Z)) (maximums: (@list Z)) (row: Z)  (PreH1 : (row >= count)) (PreH2 : (0 <= row)) (PreH3 : (row <= count)) (PreH4 : (1 <= count)) (PreH5 : (count <= 3000)) (PreH6 : (1 <= width)) (PreH7 : (width <= 3000)) (PreH8 : (DictionaryExtremaPrefix dictionary width minimums maximums row )),
  (DictionaryWinnerPrefix dictionary count width initial_winners 0 )
.

Definition dictionary_winners_entail_wit_3_split_goal_2 :=
forall (dictionary: (@list (@list Z))) (count: Z) (width: Z) (minimums: (@list Z)) (maximums: (@list Z)) (row: Z)  (PreH1 : (row >= count)) (PreH2 : (0 <= row)) (PreH3 : (row <= count)) (PreH4 : (1 <= count)) (PreH5 : (count <= 3000)) (PreH6 : (1 <= width)) (PreH7 : (width <= 3000)) (PreH8 : (DictionaryExtremaPrefix dictionary width minimums maximums row )),
  (DictionaryExtremaPrefix dictionary width minimums maximums count )
.

Definition dictionary_winners_entail_wit_4 :=
(
forall (dictionary: (@list (@list Z))) (count: Z) (width: Z) (words: Z) (minimum_letters: Z) (maximum_letters: Z) (winners: Z) (minimums: (@list Z)) (maximums: (@list Z)) (flags: (@list Z)) (row: Z)  (PreH1 : (row < count)) (PreH2 : (0 <= row)) (PreH3 : (row <= count)) (PreH4 : (1 <= count)) (PreH5 : (count <= 3000)) (PreH6 : (1 <= width)) (PreH7 : (width <= 3000)) (PreH8 : (DictionaryExtremaPrefix dictionary width minimums maximums count )) (PreH9 : (DictionaryWinnerPrefix dictionary count width flags row )),
  (IntArray.full minimum_letters count minimums )
  **  (IntArray2.full words 3000 3000 dictionary )
  **  (IntArray.full maximum_letters count maximums )
  **  (IntArray.full winners count flags )
|--
  EX (minimums_2: (@list Z))  (maximums_2: (@list Z))  (flags_2: (@list Z)) ,
  “ (0 <= row) ”
  &&  “ (row < count) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 3000) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= count) ”
  &&  “ (1 <= width) ”
  &&  “ (width <= 3000) ”
  &&  “ ((Znth row minimums 0) = ((@Znth Z) (row) (minimums_2) (0))) ”
  &&  “ (1 = 1) ”
  &&  “ (SmallerThanOtherMaxima (Znth row minimums 0) maximums_2 row 0 ) ”
  &&  “ (DictionaryExtremaPrefix dictionary width minimums_2 maximums_2 count ) ”
  &&  “ (DictionaryWinnerPrefix dictionary count width flags_2 row ) ”
  &&  (IntArray2.full words 3000 3000 dictionary )
  **  (IntArray.full minimum_letters count minimums_2 )
  **  (IntArray.full maximum_letters count maximums_2 )
  **  (IntArray.full winners count flags_2 )
) \/
(
forall (dictionary: (@list (@list Z))) (count: Z) (width: Z) (minimums: (@list Z)) (maximums: (@list Z)) (flags: (@list Z)) (row: Z)  (PreH1 : (row < count)) (PreH2 : (0 <= row)) (PreH3 : (row <= count)) (PreH4 : (1 <= count)) (PreH5 : (count <= 3000)) (PreH6 : (1 <= width)) (PreH7 : (width <= 3000)) (PreH8 : (DictionaryExtremaPrefix dictionary width minimums maximums count )) (PreH9 : (DictionaryWinnerPrefix dictionary count width flags row )),
  TT && emp 
|--
  “ (SmallerThanOtherMaxima (Znth row minimums 0) maximums row 0 ) ”
  &&  emp
).

Definition dictionary_winners_entail_wit_4_split_goal_1 :=
forall (dictionary: (@list (@list Z))) (count: Z) (width: Z) (minimums: (@list Z)) (maximums: (@list Z)) (flags: (@list Z)) (row: Z)  (PreH1 : (row < count)) (PreH2 : (0 <= row)) (PreH3 : (row <= count)) (PreH4 : (1 <= count)) (PreH5 : (count <= 3000)) (PreH6 : (1 <= width)) (PreH7 : (width <= 3000)) (PreH8 : (DictionaryExtremaPrefix dictionary width minimums maximums count )) (PreH9 : (DictionaryWinnerPrefix dictionary count width flags row )),
  (SmallerThanOtherMaxima (Znth row minimums 0) maximums row 0 )
.

Definition dictionary_winners_entail_wit_5_1 :=
(
forall (dictionary: (@list (@list Z))) (count: Z) (width: Z) (words: Z) (minimum_letters: Z) (maximum_letters: Z) (winners: Z) (minimums: (@list Z)) (maximums: (@list Z)) (flags: (@list Z)) (row: Z) (other: Z) (candidate_minimum: Z) (can_win: Z)  (PreH1 : (candidate_minimum >= (Znth other maximums 0))) (PreH2 : (other <> row)) (PreH3 : (other < count)) (PreH4 : (0 <= row)) (PreH5 : (row < count)) (PreH6 : (1 <= count)) (PreH7 : (count <= 3000)) (PreH8 : (0 <= other)) (PreH9 : (other <= count)) (PreH10 : (1 <= width)) (PreH11 : (width <= 3000)) (PreH12 : (candidate_minimum = ((@Znth Z) (row) (minimums) (0)))) (PreH13 : (can_win = 1)) (PreH14 : (SmallerThanOtherMaxima candidate_minimum maximums row other )) (PreH15 : (DictionaryExtremaPrefix dictionary width minimums maximums count )) (PreH16 : (DictionaryWinnerPrefix dictionary count width flags row )),
  (IntArray.full maximum_letters count maximums )
  **  (IntArray2.full words 3000 3000 dictionary )
  **  (IntArray.full minimum_letters count minimums )
  **  (IntArray.full winners count flags )
|--
  EX (minimums_2: (@list Z))  (maximums_2: (@list Z))  (flags_2: (@list Z)) ,
  “ (0 <= row) ”
  &&  “ (row < count) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 3000) ”
  &&  “ (0 <= (other + 1 )) ”
  &&  “ ((other + 1 ) <= count) ”
  &&  “ (1 <= width) ”
  &&  “ (width <= 3000) ”
  &&  “ (candidate_minimum = ((@Znth Z) (row) (minimums_2) (0))) ”
  &&  “ (0 = 0) ”
  &&  “ ~((SmallerThanOtherMaxima candidate_minimum maximums_2 row (other + 1 ) )) ”
  &&  “ (DictionaryExtremaPrefix dictionary width minimums_2 maximums_2 count ) ”
  &&  “ (DictionaryWinnerPrefix dictionary count width flags_2 row ) ”
  &&  (IntArray2.full words 3000 3000 dictionary )
  **  (IntArray.full minimum_letters count minimums_2 )
  **  (IntArray.full maximum_letters count maximums_2 )
  **  (IntArray.full winners count flags_2 )
) \/
(
forall (dictionary: (@list (@list Z))) (count: Z) (width: Z) (minimums: (@list Z)) (maximums: (@list Z)) (flags: (@list Z)) (row: Z) (other: Z) (candidate_minimum: Z) (can_win: Z)  (PreH1 : (candidate_minimum >= (Znth other maximums 0))) (PreH2 : (other <> row)) (PreH3 : (other < count)) (PreH4 : (0 <= row)) (PreH5 : (row < count)) (PreH6 : (1 <= count)) (PreH7 : (count <= 3000)) (PreH8 : (0 <= other)) (PreH9 : (other <= count)) (PreH10 : (1 <= width)) (PreH11 : (width <= 3000)) (PreH12 : (candidate_minimum = ((@Znth Z) (row) (minimums) (0)))) (PreH13 : (can_win = 1)) (PreH14 : (SmallerThanOtherMaxima candidate_minimum maximums row other )) (PreH15 : (DictionaryExtremaPrefix dictionary width minimums maximums count )) (PreH16 : (DictionaryWinnerPrefix dictionary count width flags row )),
  TT && emp 
|--
  “ ~((SmallerThanOtherMaxima candidate_minimum maximums row (other + 1 ) )) ”
  &&  emp
).

Definition dictionary_winners_entail_wit_5_1_split_goal_1 :=
forall (dictionary: (@list (@list Z))) (count: Z) (width: Z) (minimums: (@list Z)) (maximums: (@list Z)) (flags: (@list Z)) (row: Z) (other: Z) (candidate_minimum: Z) (can_win: Z)  (PreH1 : (candidate_minimum >= (Znth other maximums 0))) (PreH2 : (other <> row)) (PreH3 : (other < count)) (PreH4 : (0 <= row)) (PreH5 : (row < count)) (PreH6 : (1 <= count)) (PreH7 : (count <= 3000)) (PreH8 : (0 <= other)) (PreH9 : (other <= count)) (PreH10 : (1 <= width)) (PreH11 : (width <= 3000)) (PreH12 : (candidate_minimum = ((@Znth Z) (row) (minimums) (0)))) (PreH13 : (can_win = 1)) (PreH14 : (SmallerThanOtherMaxima candidate_minimum maximums row other )) (PreH15 : (DictionaryExtremaPrefix dictionary width minimums maximums count )) (PreH16 : (DictionaryWinnerPrefix dictionary count width flags row )),
  ~((SmallerThanOtherMaxima candidate_minimum maximums row (other + 1 ) ))
.

Definition dictionary_winners_entail_wit_5_2 :=
(
forall (dictionary: (@list (@list Z))) (count: Z) (width: Z) (words: Z) (minimum_letters: Z) (maximum_letters: Z) (winners: Z) (minimums: (@list Z)) (maximums: (@list Z)) (flags: (@list Z)) (row: Z) (other: Z) (candidate_minimum: Z) (can_win: Z)  (PreH1 : (candidate_minimum >= (Znth other maximums 0))) (PreH2 : (other <> row)) (PreH3 : (other < count)) (PreH4 : (0 <= row)) (PreH5 : (row < count)) (PreH6 : (1 <= count)) (PreH7 : (count <= 3000)) (PreH8 : (0 <= other)) (PreH9 : (other <= count)) (PreH10 : (1 <= width)) (PreH11 : (width <= 3000)) (PreH12 : (candidate_minimum = ((@Znth Z) (row) (minimums) (0)))) (PreH13 : (can_win = 0)) (PreH14 : ~((SmallerThanOtherMaxima candidate_minimum maximums row other ))) (PreH15 : (DictionaryExtremaPrefix dictionary width minimums maximums count )) (PreH16 : (DictionaryWinnerPrefix dictionary count width flags row )),
  (IntArray.full maximum_letters count maximums )
  **  (IntArray2.full words 3000 3000 dictionary )
  **  (IntArray.full minimum_letters count minimums )
  **  (IntArray.full winners count flags )
|--
  EX (minimums_2: (@list Z))  (maximums_2: (@list Z))  (flags_2: (@list Z)) ,
  “ (0 <= row) ”
  &&  “ (row < count) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 3000) ”
  &&  “ (0 <= (other + 1 )) ”
  &&  “ ((other + 1 ) <= count) ”
  &&  “ (1 <= width) ”
  &&  “ (width <= 3000) ”
  &&  “ (candidate_minimum = ((@Znth Z) (row) (minimums_2) (0))) ”
  &&  “ (0 = 0) ”
  &&  “ ~((SmallerThanOtherMaxima candidate_minimum maximums_2 row (other + 1 ) )) ”
  &&  “ (DictionaryExtremaPrefix dictionary width minimums_2 maximums_2 count ) ”
  &&  “ (DictionaryWinnerPrefix dictionary count width flags_2 row ) ”
  &&  (IntArray2.full words 3000 3000 dictionary )
  **  (IntArray.full minimum_letters count minimums_2 )
  **  (IntArray.full maximum_letters count maximums_2 )
  **  (IntArray.full winners count flags_2 )
) \/
(
forall (dictionary: (@list (@list Z))) (count: Z) (width: Z) (minimums: (@list Z)) (maximums: (@list Z)) (flags: (@list Z)) (row: Z) (other: Z) (candidate_minimum: Z) (can_win: Z)  (PreH1 : (candidate_minimum >= (Znth other maximums 0))) (PreH2 : (other <> row)) (PreH3 : (other < count)) (PreH4 : (0 <= row)) (PreH5 : (row < count)) (PreH6 : (1 <= count)) (PreH7 : (count <= 3000)) (PreH8 : (0 <= other)) (PreH9 : (other <= count)) (PreH10 : (1 <= width)) (PreH11 : (width <= 3000)) (PreH12 : (candidate_minimum = ((@Znth Z) (row) (minimums) (0)))) (PreH13 : (can_win = 0)) (PreH14 : ~((SmallerThanOtherMaxima candidate_minimum maximums row other ))) (PreH15 : (DictionaryExtremaPrefix dictionary width minimums maximums count )) (PreH16 : (DictionaryWinnerPrefix dictionary count width flags row )),
  TT && emp 
|--
  “ ~((SmallerThanOtherMaxima candidate_minimum maximums row (other + 1 ) )) ”
  &&  emp
).

Definition dictionary_winners_entail_wit_5_2_split_goal_1 :=
forall (dictionary: (@list (@list Z))) (count: Z) (width: Z) (minimums: (@list Z)) (maximums: (@list Z)) (flags: (@list Z)) (row: Z) (other: Z) (candidate_minimum: Z) (can_win: Z)  (PreH1 : (candidate_minimum >= (Znth other maximums 0))) (PreH2 : (other <> row)) (PreH3 : (other < count)) (PreH4 : (0 <= row)) (PreH5 : (row < count)) (PreH6 : (1 <= count)) (PreH7 : (count <= 3000)) (PreH8 : (0 <= other)) (PreH9 : (other <= count)) (PreH10 : (1 <= width)) (PreH11 : (width <= 3000)) (PreH12 : (candidate_minimum = ((@Znth Z) (row) (minimums) (0)))) (PreH13 : (can_win = 0)) (PreH14 : ~((SmallerThanOtherMaxima candidate_minimum maximums row other ))) (PreH15 : (DictionaryExtremaPrefix dictionary width minimums maximums count )) (PreH16 : (DictionaryWinnerPrefix dictionary count width flags row )),
  ~((SmallerThanOtherMaxima candidate_minimum maximums row (other + 1 ) ))
.

Definition dictionary_winners_entail_wit_5_3 :=
(
forall (dictionary: (@list (@list Z))) (count: Z) (width: Z) (words: Z) (minimum_letters: Z) (maximum_letters: Z) (winners: Z) (minimums: (@list Z)) (maximums: (@list Z)) (flags: (@list Z)) (row: Z) (other: Z) (candidate_minimum: Z) (can_win: Z)  (PreH1 : (candidate_minimum < (Znth other maximums 0))) (PreH2 : (other <> row)) (PreH3 : (other < count)) (PreH4 : (0 <= row)) (PreH5 : (row < count)) (PreH6 : (1 <= count)) (PreH7 : (count <= 3000)) (PreH8 : (0 <= other)) (PreH9 : (other <= count)) (PreH10 : (1 <= width)) (PreH11 : (width <= 3000)) (PreH12 : (candidate_minimum = ((@Znth Z) (row) (minimums) (0)))) (PreH13 : (can_win = 1)) (PreH14 : (SmallerThanOtherMaxima candidate_minimum maximums row other )) (PreH15 : (DictionaryExtremaPrefix dictionary width minimums maximums count )) (PreH16 : (DictionaryWinnerPrefix dictionary count width flags row )),
  (IntArray.full maximum_letters count maximums )
  **  (IntArray2.full words 3000 3000 dictionary )
  **  (IntArray.full minimum_letters count minimums )
  **  (IntArray.full winners count flags )
|--
  EX (minimums_2: (@list Z))  (maximums_2: (@list Z))  (flags_2: (@list Z)) ,
  “ (0 <= row) ”
  &&  “ (row < count) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 3000) ”
  &&  “ (0 <= (other + 1 )) ”
  &&  “ ((other + 1 ) <= count) ”
  &&  “ (1 <= width) ”
  &&  “ (width <= 3000) ”
  &&  “ (candidate_minimum = ((@Znth Z) (row) (minimums_2) (0))) ”
  &&  “ (can_win = 1) ”
  &&  “ (SmallerThanOtherMaxima candidate_minimum maximums_2 row (other + 1 ) ) ”
  &&  “ (DictionaryExtremaPrefix dictionary width minimums_2 maximums_2 count ) ”
  &&  “ (DictionaryWinnerPrefix dictionary count width flags_2 row ) ”
  &&  (IntArray2.full words 3000 3000 dictionary )
  **  (IntArray.full minimum_letters count minimums_2 )
  **  (IntArray.full maximum_letters count maximums_2 )
  **  (IntArray.full winners count flags_2 )
) \/
(
forall (dictionary: (@list (@list Z))) (count: Z) (width: Z) (minimums: (@list Z)) (maximums: (@list Z)) (flags: (@list Z)) (row: Z) (other: Z) (candidate_minimum: Z) (can_win: Z)  (PreH1 : (candidate_minimum < (Znth other maximums 0))) (PreH2 : (other <> row)) (PreH3 : (other < count)) (PreH4 : (0 <= row)) (PreH5 : (row < count)) (PreH6 : (1 <= count)) (PreH7 : (count <= 3000)) (PreH8 : (0 <= other)) (PreH9 : (other <= count)) (PreH10 : (1 <= width)) (PreH11 : (width <= 3000)) (PreH12 : (candidate_minimum = ((@Znth Z) (row) (minimums) (0)))) (PreH13 : (can_win = 1)) (PreH14 : (SmallerThanOtherMaxima candidate_minimum maximums row other )) (PreH15 : (DictionaryExtremaPrefix dictionary width minimums maximums count )) (PreH16 : (DictionaryWinnerPrefix dictionary count width flags row )),
  TT && emp 
|--
  “ (SmallerThanOtherMaxima candidate_minimum maximums row (other + 1 ) ) ”
  &&  emp
).

Definition dictionary_winners_entail_wit_5_3_split_goal_1 :=
forall (dictionary: (@list (@list Z))) (count: Z) (width: Z) (minimums: (@list Z)) (maximums: (@list Z)) (flags: (@list Z)) (row: Z) (other: Z) (candidate_minimum: Z) (can_win: Z)  (PreH1 : (candidate_minimum < (Znth other maximums 0))) (PreH2 : (other <> row)) (PreH3 : (other < count)) (PreH4 : (0 <= row)) (PreH5 : (row < count)) (PreH6 : (1 <= count)) (PreH7 : (count <= 3000)) (PreH8 : (0 <= other)) (PreH9 : (other <= count)) (PreH10 : (1 <= width)) (PreH11 : (width <= 3000)) (PreH12 : (candidate_minimum = ((@Znth Z) (row) (minimums) (0)))) (PreH13 : (can_win = 1)) (PreH14 : (SmallerThanOtherMaxima candidate_minimum maximums row other )) (PreH15 : (DictionaryExtremaPrefix dictionary width minimums maximums count )) (PreH16 : (DictionaryWinnerPrefix dictionary count width flags row )),
  (SmallerThanOtherMaxima candidate_minimum maximums row (other + 1 ) )
.

Definition dictionary_winners_entail_wit_5_4 :=
(
forall (dictionary: (@list (@list Z))) (count: Z) (width: Z) (words: Z) (minimum_letters: Z) (maximum_letters: Z) (winners: Z) (minimums: (@list Z)) (maximums: (@list Z)) (flags: (@list Z)) (row: Z) (other: Z) (candidate_minimum: Z) (can_win: Z)  (PreH1 : (candidate_minimum < (Znth other maximums 0))) (PreH2 : (other <> row)) (PreH3 : (other < count)) (PreH4 : (0 <= row)) (PreH5 : (row < count)) (PreH6 : (1 <= count)) (PreH7 : (count <= 3000)) (PreH8 : (0 <= other)) (PreH9 : (other <= count)) (PreH10 : (1 <= width)) (PreH11 : (width <= 3000)) (PreH12 : (candidate_minimum = ((@Znth Z) (row) (minimums) (0)))) (PreH13 : (can_win = 0)) (PreH14 : ~((SmallerThanOtherMaxima candidate_minimum maximums row other ))) (PreH15 : (DictionaryExtremaPrefix dictionary width minimums maximums count )) (PreH16 : (DictionaryWinnerPrefix dictionary count width flags row )),
  (IntArray.full maximum_letters count maximums )
  **  (IntArray2.full words 3000 3000 dictionary )
  **  (IntArray.full minimum_letters count minimums )
  **  (IntArray.full winners count flags )
|--
  EX (minimums_2: (@list Z))  (maximums_2: (@list Z))  (flags_2: (@list Z)) ,
  “ (0 <= row) ”
  &&  “ (row < count) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 3000) ”
  &&  “ (0 <= (other + 1 )) ”
  &&  “ ((other + 1 ) <= count) ”
  &&  “ (1 <= width) ”
  &&  “ (width <= 3000) ”
  &&  “ (candidate_minimum = ((@Znth Z) (row) (minimums_2) (0))) ”
  &&  “ (can_win = 0) ”
  &&  “ ~((SmallerThanOtherMaxima candidate_minimum maximums_2 row (other + 1 ) )) ”
  &&  “ (DictionaryExtremaPrefix dictionary width minimums_2 maximums_2 count ) ”
  &&  “ (DictionaryWinnerPrefix dictionary count width flags_2 row ) ”
  &&  (IntArray2.full words 3000 3000 dictionary )
  **  (IntArray.full minimum_letters count minimums_2 )
  **  (IntArray.full maximum_letters count maximums_2 )
  **  (IntArray.full winners count flags_2 )
) \/
(
forall (dictionary: (@list (@list Z))) (count: Z) (width: Z) (minimums: (@list Z)) (maximums: (@list Z)) (flags: (@list Z)) (row: Z) (other: Z) (candidate_minimum: Z) (can_win: Z)  (PreH1 : (candidate_minimum < (Znth other maximums 0))) (PreH2 : (other <> row)) (PreH3 : (other < count)) (PreH4 : (0 <= row)) (PreH5 : (row < count)) (PreH6 : (1 <= count)) (PreH7 : (count <= 3000)) (PreH8 : (0 <= other)) (PreH9 : (other <= count)) (PreH10 : (1 <= width)) (PreH11 : (width <= 3000)) (PreH12 : (candidate_minimum = ((@Znth Z) (row) (minimums) (0)))) (PreH13 : (can_win = 0)) (PreH14 : ~((SmallerThanOtherMaxima candidate_minimum maximums row other ))) (PreH15 : (DictionaryExtremaPrefix dictionary width minimums maximums count )) (PreH16 : (DictionaryWinnerPrefix dictionary count width flags row )),
  TT && emp 
|--
  “ ~((SmallerThanOtherMaxima candidate_minimum maximums row (other + 1 ) )) ”
  &&  emp
).

Definition dictionary_winners_entail_wit_5_4_split_goal_1 :=
forall (dictionary: (@list (@list Z))) (count: Z) (width: Z) (minimums: (@list Z)) (maximums: (@list Z)) (flags: (@list Z)) (row: Z) (other: Z) (candidate_minimum: Z) (can_win: Z)  (PreH1 : (candidate_minimum < (Znth other maximums 0))) (PreH2 : (other <> row)) (PreH3 : (other < count)) (PreH4 : (0 <= row)) (PreH5 : (row < count)) (PreH6 : (1 <= count)) (PreH7 : (count <= 3000)) (PreH8 : (0 <= other)) (PreH9 : (other <= count)) (PreH10 : (1 <= width)) (PreH11 : (width <= 3000)) (PreH12 : (candidate_minimum = ((@Znth Z) (row) (minimums) (0)))) (PreH13 : (can_win = 0)) (PreH14 : ~((SmallerThanOtherMaxima candidate_minimum maximums row other ))) (PreH15 : (DictionaryExtremaPrefix dictionary width minimums maximums count )) (PreH16 : (DictionaryWinnerPrefix dictionary count width flags row )),
  ~((SmallerThanOtherMaxima candidate_minimum maximums row (other + 1 ) ))
.

Definition dictionary_winners_entail_wit_5_5 :=
(
forall (dictionary: (@list (@list Z))) (count: Z) (width: Z) (words: Z) (minimum_letters: Z) (maximum_letters: Z) (winners: Z) (minimums: (@list Z)) (maximums: (@list Z)) (flags: (@list Z)) (row: Z) (other: Z) (candidate_minimum: Z) (can_win: Z)  (PreH1 : (other = row)) (PreH2 : (other < count)) (PreH3 : (0 <= row)) (PreH4 : (row < count)) (PreH5 : (1 <= count)) (PreH6 : (count <= 3000)) (PreH7 : (0 <= other)) (PreH8 : (other <= count)) (PreH9 : (1 <= width)) (PreH10 : (width <= 3000)) (PreH11 : (candidate_minimum = ((@Znth Z) (row) (minimums) (0)))) (PreH12 : (can_win = 1)) (PreH13 : (SmallerThanOtherMaxima candidate_minimum maximums row other )) (PreH14 : (DictionaryExtremaPrefix dictionary width minimums maximums count )) (PreH15 : (DictionaryWinnerPrefix dictionary count width flags row )),
  (IntArray2.full words 3000 3000 dictionary )
  **  (IntArray.full minimum_letters count minimums )
  **  (IntArray.full maximum_letters count maximums )
  **  (IntArray.full winners count flags )
|--
  EX (minimums_2: (@list Z))  (maximums_2: (@list Z))  (flags_2: (@list Z)) ,
  “ (0 <= row) ”
  &&  “ (row < count) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 3000) ”
  &&  “ (0 <= (other + 1 )) ”
  &&  “ ((other + 1 ) <= count) ”
  &&  “ (1 <= width) ”
  &&  “ (width <= 3000) ”
  &&  “ (candidate_minimum = ((@Znth Z) (row) (minimums_2) (0))) ”
  &&  “ (can_win = 1) ”
  &&  “ (SmallerThanOtherMaxima candidate_minimum maximums_2 row (other + 1 ) ) ”
  &&  “ (DictionaryExtremaPrefix dictionary width minimums_2 maximums_2 count ) ”
  &&  “ (DictionaryWinnerPrefix dictionary count width flags_2 row ) ”
  &&  (IntArray2.full words 3000 3000 dictionary )
  **  (IntArray.full minimum_letters count minimums_2 )
  **  (IntArray.full maximum_letters count maximums_2 )
  **  (IntArray.full winners count flags_2 )
) \/
(
forall (dictionary: (@list (@list Z))) (count: Z) (width: Z) (minimums: (@list Z)) (maximums: (@list Z)) (flags: (@list Z)) (row: Z) (other: Z) (candidate_minimum: Z) (can_win: Z)  (PreH1 : (other = row)) (PreH2 : (other < count)) (PreH3 : (0 <= row)) (PreH4 : (row < count)) (PreH5 : (1 <= count)) (PreH6 : (count <= 3000)) (PreH7 : (0 <= other)) (PreH8 : (other <= count)) (PreH9 : (1 <= width)) (PreH10 : (width <= 3000)) (PreH11 : (candidate_minimum = ((@Znth Z) (row) (minimums) (0)))) (PreH12 : (can_win = 1)) (PreH13 : (SmallerThanOtherMaxima candidate_minimum maximums row other )) (PreH14 : (DictionaryExtremaPrefix dictionary width minimums maximums count )) (PreH15 : (DictionaryWinnerPrefix dictionary count width flags row )),
  TT && emp 
|--
  “ (SmallerThanOtherMaxima candidate_minimum maximums row (row + 1 ) ) ”
  &&  emp
).

Definition dictionary_winners_entail_wit_5_5_split_goal_1 :=
forall (dictionary: (@list (@list Z))) (count: Z) (width: Z) (minimums: (@list Z)) (maximums: (@list Z)) (flags: (@list Z)) (row: Z) (other: Z) (candidate_minimum: Z) (can_win: Z)  (PreH1 : (other = row)) (PreH2 : (other < count)) (PreH3 : (0 <= row)) (PreH4 : (row < count)) (PreH5 : (1 <= count)) (PreH6 : (count <= 3000)) (PreH7 : (0 <= other)) (PreH8 : (other <= count)) (PreH9 : (1 <= width)) (PreH10 : (width <= 3000)) (PreH11 : (candidate_minimum = ((@Znth Z) (row) (minimums) (0)))) (PreH12 : (can_win = 1)) (PreH13 : (SmallerThanOtherMaxima candidate_minimum maximums row other )) (PreH14 : (DictionaryExtremaPrefix dictionary width minimums maximums count )) (PreH15 : (DictionaryWinnerPrefix dictionary count width flags row )),
  (SmallerThanOtherMaxima candidate_minimum maximums row (row + 1 ) )
.

Definition dictionary_winners_entail_wit_5_6 :=
(
forall (dictionary: (@list (@list Z))) (count: Z) (width: Z) (words: Z) (minimum_letters: Z) (maximum_letters: Z) (winners: Z) (minimums: (@list Z)) (maximums: (@list Z)) (flags: (@list Z)) (row: Z) (other: Z) (candidate_minimum: Z) (can_win: Z)  (PreH1 : (other = row)) (PreH2 : (other < count)) (PreH3 : (0 <= row)) (PreH4 : (row < count)) (PreH5 : (1 <= count)) (PreH6 : (count <= 3000)) (PreH7 : (0 <= other)) (PreH8 : (other <= count)) (PreH9 : (1 <= width)) (PreH10 : (width <= 3000)) (PreH11 : (candidate_minimum = ((@Znth Z) (row) (minimums) (0)))) (PreH12 : (can_win = 0)) (PreH13 : ~((SmallerThanOtherMaxima candidate_minimum maximums row other ))) (PreH14 : (DictionaryExtremaPrefix dictionary width minimums maximums count )) (PreH15 : (DictionaryWinnerPrefix dictionary count width flags row )),
  (IntArray2.full words 3000 3000 dictionary )
  **  (IntArray.full minimum_letters count minimums )
  **  (IntArray.full maximum_letters count maximums )
  **  (IntArray.full winners count flags )
|--
  EX (minimums_2: (@list Z))  (maximums_2: (@list Z))  (flags_2: (@list Z)) ,
  “ (0 <= row) ”
  &&  “ (row < count) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 3000) ”
  &&  “ (0 <= (other + 1 )) ”
  &&  “ ((other + 1 ) <= count) ”
  &&  “ (1 <= width) ”
  &&  “ (width <= 3000) ”
  &&  “ (candidate_minimum = ((@Znth Z) (row) (minimums_2) (0))) ”
  &&  “ (can_win = 0) ”
  &&  “ ~((SmallerThanOtherMaxima candidate_minimum maximums_2 row (other + 1 ) )) ”
  &&  “ (DictionaryExtremaPrefix dictionary width minimums_2 maximums_2 count ) ”
  &&  “ (DictionaryWinnerPrefix dictionary count width flags_2 row ) ”
  &&  (IntArray2.full words 3000 3000 dictionary )
  **  (IntArray.full minimum_letters count minimums_2 )
  **  (IntArray.full maximum_letters count maximums_2 )
  **  (IntArray.full winners count flags_2 )
) \/
(
forall (dictionary: (@list (@list Z))) (count: Z) (width: Z) (minimums: (@list Z)) (maximums: (@list Z)) (flags: (@list Z)) (row: Z) (other: Z) (candidate_minimum: Z) (can_win: Z)  (PreH1 : (other = row)) (PreH2 : (other < count)) (PreH3 : (0 <= row)) (PreH4 : (row < count)) (PreH5 : (1 <= count)) (PreH6 : (count <= 3000)) (PreH7 : (0 <= other)) (PreH8 : (other <= count)) (PreH9 : (1 <= width)) (PreH10 : (width <= 3000)) (PreH11 : (candidate_minimum = ((@Znth Z) (row) (minimums) (0)))) (PreH12 : (can_win = 0)) (PreH13 : ~((SmallerThanOtherMaxima candidate_minimum maximums row other ))) (PreH14 : (DictionaryExtremaPrefix dictionary width minimums maximums count )) (PreH15 : (DictionaryWinnerPrefix dictionary count width flags row )),
  TT && emp 
|--
  “ ~((SmallerThanOtherMaxima candidate_minimum maximums row (row + 1 ) )) ”
  &&  emp
).

Definition dictionary_winners_entail_wit_5_6_split_goal_1 :=
forall (dictionary: (@list (@list Z))) (count: Z) (width: Z) (minimums: (@list Z)) (maximums: (@list Z)) (flags: (@list Z)) (row: Z) (other: Z) (candidate_minimum: Z) (can_win: Z)  (PreH1 : (other = row)) (PreH2 : (other < count)) (PreH3 : (0 <= row)) (PreH4 : (row < count)) (PreH5 : (1 <= count)) (PreH6 : (count <= 3000)) (PreH7 : (0 <= other)) (PreH8 : (other <= count)) (PreH9 : (1 <= width)) (PreH10 : (width <= 3000)) (PreH11 : (candidate_minimum = ((@Znth Z) (row) (minimums) (0)))) (PreH12 : (can_win = 0)) (PreH13 : ~((SmallerThanOtherMaxima candidate_minimum maximums row other ))) (PreH14 : (DictionaryExtremaPrefix dictionary width minimums maximums count )) (PreH15 : (DictionaryWinnerPrefix dictionary count width flags row )),
  ~((SmallerThanOtherMaxima candidate_minimum maximums row (row + 1 ) ))
.

Definition dictionary_winners_entail_wit_6_1 :=
(
forall (dictionary: (@list (@list Z))) (count: Z) (width: Z) (words: Z) (minimum_letters: Z) (maximum_letters: Z) (winners: Z) (minimums: (@list Z)) (maximums: (@list Z)) (flags: (@list Z)) (row: Z) (other: Z) (candidate_minimum: Z) (can_win: Z)  (PreH1 : (other >= count)) (PreH2 : (0 <= row)) (PreH3 : (row < count)) (PreH4 : (1 <= count)) (PreH5 : (count <= 3000)) (PreH6 : (0 <= other)) (PreH7 : (other <= count)) (PreH8 : (1 <= width)) (PreH9 : (width <= 3000)) (PreH10 : (candidate_minimum = ((@Znth Z) (row) (minimums) (0)))) (PreH11 : (can_win = 1)) (PreH12 : (SmallerThanOtherMaxima candidate_minimum maximums row other )) (PreH13 : (DictionaryExtremaPrefix dictionary width minimums maximums count )) (PreH14 : (DictionaryWinnerPrefix dictionary count width flags row )),
  (IntArray.full winners count ((@replace_Znth Z) (row) (can_win) (flags)) )
  **  (IntArray2.full words 3000 3000 dictionary )
  **  (IntArray.full minimum_letters count minimums )
  **  (IntArray.full maximum_letters count maximums )
|--
  EX (minimums_2: (@list Z))  (maximums_2: (@list Z))  (flags_2: (@list Z)) ,
  “ (0 <= (row + 1 )) ”
  &&  “ ((row + 1 ) <= count) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 3000) ”
  &&  “ (1 <= width) ”
  &&  “ (width <= 3000) ”
  &&  “ (DictionaryExtremaPrefix dictionary width minimums_2 maximums_2 count ) ”
  &&  “ (DictionaryWinnerPrefix dictionary count width flags_2 (row + 1 ) ) ”
  &&  (IntArray2.full words 3000 3000 dictionary )
  **  (IntArray.full minimum_letters count minimums_2 )
  **  (IntArray.full maximum_letters count maximums_2 )
  **  (IntArray.full winners count flags_2 )
) \/
(
forall (dictionary: (@list (@list Z))) (count: Z) (width: Z) (minimums: (@list Z)) (maximums: (@list Z)) (flags: (@list Z)) (row: Z) (other: Z) (candidate_minimum: Z) (can_win: Z)  (PreH1 : (other >= count)) (PreH2 : (0 <= row)) (PreH3 : (row < count)) (PreH4 : (1 <= count)) (PreH5 : (count <= 3000)) (PreH6 : (0 <= other)) (PreH7 : (other <= count)) (PreH8 : (1 <= width)) (PreH9 : (width <= 3000)) (PreH10 : (candidate_minimum = ((@Znth Z) (row) (minimums) (0)))) (PreH11 : (can_win = 1)) (PreH12 : (SmallerThanOtherMaxima candidate_minimum maximums row other )) (PreH13 : (DictionaryExtremaPrefix dictionary width minimums maximums count )) (PreH14 : (DictionaryWinnerPrefix dictionary count width flags row )),
  TT && emp 
|--
  “ (DictionaryWinnerPrefix dictionary count width ((@replace_Znth Z) (row) (1) (flags)) (row + 1 ) ) ”
  &&  emp
).

Definition dictionary_winners_entail_wit_6_1_split_goal_1 :=
forall (dictionary: (@list (@list Z))) (count: Z) (width: Z) (minimums: (@list Z)) (maximums: (@list Z)) (flags: (@list Z)) (row: Z) (other: Z) (candidate_minimum: Z) (can_win: Z)  (PreH1 : (other >= count)) (PreH2 : (0 <= row)) (PreH3 : (row < count)) (PreH4 : (1 <= count)) (PreH5 : (count <= 3000)) (PreH6 : (0 <= other)) (PreH7 : (other <= count)) (PreH8 : (1 <= width)) (PreH9 : (width <= 3000)) (PreH10 : (candidate_minimum = ((@Znth Z) (row) (minimums) (0)))) (PreH11 : (can_win = 1)) (PreH12 : (SmallerThanOtherMaxima candidate_minimum maximums row other )) (PreH13 : (DictionaryExtremaPrefix dictionary width minimums maximums count )) (PreH14 : (DictionaryWinnerPrefix dictionary count width flags row )),
  (DictionaryWinnerPrefix dictionary count width ((@replace_Znth Z) (row) (1) (flags)) (row + 1 ) )
.

Definition dictionary_winners_entail_wit_6_2 :=
(
forall (dictionary: (@list (@list Z))) (count: Z) (width: Z) (words: Z) (minimum_letters: Z) (maximum_letters: Z) (winners: Z) (minimums: (@list Z)) (maximums: (@list Z)) (flags: (@list Z)) (row: Z) (other: Z) (candidate_minimum: Z) (can_win: Z)  (PreH1 : (other >= count)) (PreH2 : (0 <= row)) (PreH3 : (row < count)) (PreH4 : (1 <= count)) (PreH5 : (count <= 3000)) (PreH6 : (0 <= other)) (PreH7 : (other <= count)) (PreH8 : (1 <= width)) (PreH9 : (width <= 3000)) (PreH10 : (candidate_minimum = ((@Znth Z) (row) (minimums) (0)))) (PreH11 : (can_win = 0)) (PreH12 : ~((SmallerThanOtherMaxima candidate_minimum maximums row other ))) (PreH13 : (DictionaryExtremaPrefix dictionary width minimums maximums count )) (PreH14 : (DictionaryWinnerPrefix dictionary count width flags row )),
  (IntArray.full winners count ((@replace_Znth Z) (row) (can_win) (flags)) )
  **  (IntArray2.full words 3000 3000 dictionary )
  **  (IntArray.full minimum_letters count minimums )
  **  (IntArray.full maximum_letters count maximums )
|--
  EX (minimums_2: (@list Z))  (maximums_2: (@list Z))  (flags_2: (@list Z)) ,
  “ (0 <= (row + 1 )) ”
  &&  “ ((row + 1 ) <= count) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 3000) ”
  &&  “ (1 <= width) ”
  &&  “ (width <= 3000) ”
  &&  “ (DictionaryExtremaPrefix dictionary width minimums_2 maximums_2 count ) ”
  &&  “ (DictionaryWinnerPrefix dictionary count width flags_2 (row + 1 ) ) ”
  &&  (IntArray2.full words 3000 3000 dictionary )
  **  (IntArray.full minimum_letters count minimums_2 )
  **  (IntArray.full maximum_letters count maximums_2 )
  **  (IntArray.full winners count flags_2 )
) \/
(
forall (dictionary: (@list (@list Z))) (count: Z) (width: Z) (minimums: (@list Z)) (maximums: (@list Z)) (flags: (@list Z)) (row: Z) (other: Z) (candidate_minimum: Z) (can_win: Z)  (PreH1 : (other >= count)) (PreH2 : (0 <= row)) (PreH3 : (row < count)) (PreH4 : (1 <= count)) (PreH5 : (count <= 3000)) (PreH6 : (0 <= other)) (PreH7 : (other <= count)) (PreH8 : (1 <= width)) (PreH9 : (width <= 3000)) (PreH10 : (candidate_minimum = ((@Znth Z) (row) (minimums) (0)))) (PreH11 : (can_win = 0)) (PreH12 : ~((SmallerThanOtherMaxima candidate_minimum maximums row other ))) (PreH13 : (DictionaryExtremaPrefix dictionary width minimums maximums count )) (PreH14 : (DictionaryWinnerPrefix dictionary count width flags row )),
  TT && emp 
|--
  “ (DictionaryWinnerPrefix dictionary count width ((@replace_Znth Z) (row) (0) (flags)) (row + 1 ) ) ”
  &&  emp
).

Definition dictionary_winners_entail_wit_6_2_split_goal_1 :=
forall (dictionary: (@list (@list Z))) (count: Z) (width: Z) (minimums: (@list Z)) (maximums: (@list Z)) (flags: (@list Z)) (row: Z) (other: Z) (candidate_minimum: Z) (can_win: Z)  (PreH1 : (other >= count)) (PreH2 : (0 <= row)) (PreH3 : (row < count)) (PreH4 : (1 <= count)) (PreH5 : (count <= 3000)) (PreH6 : (0 <= other)) (PreH7 : (other <= count)) (PreH8 : (1 <= width)) (PreH9 : (width <= 3000)) (PreH10 : (candidate_minimum = ((@Znth Z) (row) (minimums) (0)))) (PreH11 : (can_win = 0)) (PreH12 : ~((SmallerThanOtherMaxima candidate_minimum maximums row other ))) (PreH13 : (DictionaryExtremaPrefix dictionary width minimums maximums count )) (PreH14 : (DictionaryWinnerPrefix dictionary count width flags row )),
  (DictionaryWinnerPrefix dictionary count width ((@replace_Znth Z) (row) (0) (flags)) (row + 1 ) )
.

Definition dictionary_winners_return_wit_1 :=
(
forall (dictionary: (@list (@list Z))) (count: Z) (width: Z) (words: Z) (minimum_letters: Z) (maximum_letters: Z) (winners: Z) (minimums: (@list Z)) (maximums: (@list Z)) (flags: (@list Z)) (row: Z)  (PreH1 : (row >= count)) (PreH2 : (0 <= row)) (PreH3 : (row <= count)) (PreH4 : (1 <= count)) (PreH5 : (count <= 3000)) (PreH6 : (1 <= width)) (PreH7 : (width <= 3000)) (PreH8 : (DictionaryExtremaPrefix dictionary width minimums maximums count )) (PreH9 : (DictionaryWinnerPrefix dictionary count width flags row )),
  (IntArray2.full words 3000 3000 dictionary )
  **  (IntArray.full minimum_letters count minimums )
  **  (IntArray.full maximum_letters count maximums )
  **  (IntArray.full winners count flags )
|--
  EX (minimums_2: (@list Z))  (maximums_2: (@list Z))  (flags_2: (@list Z)) ,
  “ (DictionaryWinnerPrefix dictionary count width flags_2 count ) ”
  &&  (IntArray2.full words 3000 3000 dictionary )
  **  (IntArray.full minimum_letters count minimums_2 )
  **  (IntArray.full maximum_letters count maximums_2 )
  **  (IntArray.full winners count flags_2 )
) \/
(
forall (dictionary: (@list (@list Z))) (count: Z) (width: Z) (minimums: (@list Z)) (maximums: (@list Z)) (flags: (@list Z)) (row: Z)  (PreH1 : (row >= count)) (PreH2 : (0 <= row)) (PreH3 : (row <= count)) (PreH4 : (1 <= count)) (PreH5 : (count <= 3000)) (PreH6 : (1 <= width)) (PreH7 : (width <= 3000)) (PreH8 : (DictionaryExtremaPrefix dictionary width minimums maximums count )) (PreH9 : (DictionaryWinnerPrefix dictionary count width flags row )),
  TT && emp 
|--
  “ (DictionaryWinnerPrefix dictionary count width flags count ) ”
  &&  emp
).

Definition dictionary_winners_return_wit_1_split_goal_1 :=
forall (dictionary: (@list (@list Z))) (count: Z) (width: Z) (minimums: (@list Z)) (maximums: (@list Z)) (flags: (@list Z)) (row: Z)  (PreH1 : (row >= count)) (PreH2 : (0 <= row)) (PreH3 : (row <= count)) (PreH4 : (1 <= count)) (PreH5 : (count <= 3000)) (PreH6 : (1 <= width)) (PreH7 : (width <= 3000)) (PreH8 : (DictionaryExtremaPrefix dictionary width minimums maximums count )) (PreH9 : (DictionaryWinnerPrefix dictionary count width flags row )),
  (DictionaryWinnerPrefix dictionary count width flags count )
.

Definition dictionary_winners_partial_solve_wit_1 :=
forall (dictionary: (@list (@list Z))) (initial_winners: (@list Z)) (count: Z) (width: Z) (words: Z) (minimum_letters: Z) (maximum_letters: Z) (winners: Z) (minimums: (@list Z)) (maximums: (@list Z)) (row: Z)  (PreH1 : (row < count)) (PreH2 : (0 <= row)) (PreH3 : (row <= count)) (PreH4 : (1 <= count)) (PreH5 : (count <= 3000)) (PreH6 : (1 <= width)) (PreH7 : (width <= 3000)) (PreH8 : (DictionaryExtremaPrefix dictionary width minimums maximums row )),
  (IntArray2.full words 3000 3000 dictionary )
  **  (IntArray.full minimum_letters count minimums )
  **  (IntArray.full maximum_letters count maximums )
  **  (IntArray.full winners count initial_winners )
|--
  “ (0 <= row) ”
  &&  “ (row < 3000) ”
  &&  “ (1 <= width) ”
  &&  “ (width <= 3000) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 1) ”
  &&  “ (row < count) ”
  &&  “ (0 <= row) ”
  &&  “ (row <= count) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 3000) ”
  &&  “ (1 <= width) ”
  &&  “ (width <= 3000) ”
  &&  “ (DictionaryExtremaPrefix dictionary width minimums maximums row ) ”
  &&  (IntArray2.full words 3000 3000 dictionary )
  **  (IntArray.full minimum_letters count minimums )
  **  (IntArray.full maximum_letters count maximums )
  **  (IntArray.full winners count initial_winners )
.

Definition dictionary_winners_partial_solve_wit_2 :=
forall (dictionary: (@list (@list Z))) (initial_winners: (@list Z)) (count: Z) (width: Z) (words: Z) (minimum_letters: Z) (maximum_letters: Z) (winners: Z) (minimums: (@list Z)) (maximums: (@list Z)) (row: Z) (retval: Z)  (PreH1 : (LetterExtreme 0 ((@Znth (@list Z)) (row) (dictionary) ((@nil Z))) width retval )) (PreH2 : (row < count)) (PreH3 : (0 <= row)) (PreH4 : (row <= count)) (PreH5 : (1 <= count)) (PreH6 : (count <= 3000)) (PreH7 : (1 <= width)) (PreH8 : (width <= 3000)) (PreH9 : (DictionaryExtremaPrefix dictionary width minimums maximums row )),
  (IntArray2.full words 3000 3000 dictionary )
  **  (IntArray.full minimum_letters count minimums )
  **  (IntArray.full maximum_letters count maximums )
  **  (IntArray.full winners count initial_winners )
|--
  “ (LetterExtreme 0 ((@Znth (@list Z)) (row) (dictionary) ((@nil Z))) width retval ) ”
  &&  “ (row < count) ”
  &&  “ (0 <= row) ”
  &&  “ (row <= count) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 3000) ”
  &&  “ (1 <= width) ”
  &&  “ (width <= 3000) ”
  &&  “ (DictionaryExtremaPrefix dictionary width minimums maximums row ) ”
  &&  (((minimum_letters + (row * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i minimum_letters row 0 count minimums )
  **  (IntArray2.full words 3000 3000 dictionary )
  **  (IntArray.full maximum_letters count maximums )
  **  (IntArray.full winners count initial_winners )
.

Definition dictionary_winners_partial_solve_wit_3 :=
forall (dictionary: (@list (@list Z))) (initial_winners: (@list Z)) (count: Z) (width: Z) (words: Z) (minimum_letters: Z) (maximum_letters: Z) (winners: Z) (minimums: (@list Z)) (maximums: (@list Z)) (row: Z) (retval: Z)  (PreH1 : (LetterExtreme 0 ((@Znth (@list Z)) (row) (dictionary) ((@nil Z))) width retval )) (PreH2 : (row < count)) (PreH3 : (0 <= row)) (PreH4 : (row <= count)) (PreH5 : (1 <= count)) (PreH6 : (count <= 3000)) (PreH7 : (1 <= width)) (PreH8 : (width <= 3000)) (PreH9 : (DictionaryExtremaPrefix dictionary width minimums maximums row )),
  (IntArray.full minimum_letters count ((@replace_Znth Z) (row) (retval) (minimums)) )
  **  (IntArray2.full words 3000 3000 dictionary )
  **  (IntArray.full maximum_letters count maximums )
  **  (IntArray.full winners count initial_winners )
|--
  “ (0 <= row) ”
  &&  “ (row < 3000) ”
  &&  “ (1 <= width) ”
  &&  “ (width <= 3000) ”
  &&  “ (0 <= 1) ”
  &&  “ (1 <= 1) ”
  &&  “ (LetterExtreme 0 ((@Znth (@list Z)) (row) (dictionary) ((@nil Z))) width retval ) ”
  &&  “ (row < count) ”
  &&  “ (0 <= row) ”
  &&  “ (row <= count) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 3000) ”
  &&  “ (1 <= width) ”
  &&  “ (width <= 3000) ”
  &&  “ (DictionaryExtremaPrefix dictionary width minimums maximums row ) ”
  &&  (IntArray2.full words 3000 3000 dictionary )
  **  (IntArray.full minimum_letters count ((@replace_Znth Z) (row) (retval) (minimums)) )
  **  (IntArray.full maximum_letters count maximums )
  **  (IntArray.full winners count initial_winners )
.

Definition dictionary_winners_partial_solve_wit_4 :=
forall (dictionary: (@list (@list Z))) (initial_winners: (@list Z)) (count: Z) (width: Z) (words: Z) (minimum_letters: Z) (maximum_letters: Z) (winners: Z) (minimums: (@list Z)) (maximums: (@list Z)) (row: Z) (retval: Z) (retval_2: Z)  (PreH1 : (LetterExtreme 1 ((@Znth (@list Z)) (row) (dictionary) ((@nil Z))) width retval_2 )) (PreH2 : (LetterExtreme 0 ((@Znth (@list Z)) (row) (dictionary) ((@nil Z))) width retval )) (PreH3 : (row < count)) (PreH4 : (0 <= row)) (PreH5 : (row <= count)) (PreH6 : (1 <= count)) (PreH7 : (count <= 3000)) (PreH8 : (1 <= width)) (PreH9 : (width <= 3000)) (PreH10 : (DictionaryExtremaPrefix dictionary width minimums maximums row )),
  (IntArray2.full words 3000 3000 dictionary )
  **  (IntArray.full minimum_letters count ((@replace_Znth Z) (row) (retval) (minimums)) )
  **  (IntArray.full maximum_letters count maximums )
  **  (IntArray.full winners count initial_winners )
|--
  “ (LetterExtreme 1 ((@Znth (@list Z)) (row) (dictionary) ((@nil Z))) width retval_2 ) ”
  &&  “ (LetterExtreme 0 ((@Znth (@list Z)) (row) (dictionary) ((@nil Z))) width retval ) ”
  &&  “ (row < count) ”
  &&  “ (0 <= row) ”
  &&  “ (row <= count) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 3000) ”
  &&  “ (1 <= width) ”
  &&  “ (width <= 3000) ”
  &&  “ (DictionaryExtremaPrefix dictionary width minimums maximums row ) ”
  &&  (((maximum_letters + (row * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i maximum_letters row 0 count maximums )
  **  (IntArray2.full words 3000 3000 dictionary )
  **  (IntArray.full minimum_letters count ((@replace_Znth Z) (row) (retval) (minimums)) )
  **  (IntArray.full winners count initial_winners )
.

Definition dictionary_winners_partial_solve_wit_5 :=
forall (dictionary: (@list (@list Z))) (count: Z) (width: Z) (words: Z) (minimum_letters: Z) (maximum_letters: Z) (winners: Z) (minimums: (@list Z)) (maximums: (@list Z)) (flags: (@list Z)) (row: Z)  (PreH1 : (row < count)) (PreH2 : (0 <= row)) (PreH3 : (row <= count)) (PreH4 : (1 <= count)) (PreH5 : (count <= 3000)) (PreH6 : (1 <= width)) (PreH7 : (width <= 3000)) (PreH8 : (DictionaryExtremaPrefix dictionary width minimums maximums count )) (PreH9 : (DictionaryWinnerPrefix dictionary count width flags row )),
  (IntArray2.full words 3000 3000 dictionary )
  **  (IntArray.full minimum_letters count minimums )
  **  (IntArray.full maximum_letters count maximums )
  **  (IntArray.full winners count flags )
|--
  “ (row < count) ”
  &&  “ (0 <= row) ”
  &&  “ (row <= count) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 3000) ”
  &&  “ (1 <= width) ”
  &&  “ (width <= 3000) ”
  &&  “ (DictionaryExtremaPrefix dictionary width minimums maximums count ) ”
  &&  “ (DictionaryWinnerPrefix dictionary count width flags row ) ”
  &&  (((minimum_letters + (row * sizeof(INT)))) # Int  |-> (Znth row minimums 0))
  **  (IntArray.missing_i minimum_letters row 0 count minimums )
  **  (IntArray2.full words 3000 3000 dictionary )
  **  (IntArray.full maximum_letters count maximums )
  **  (IntArray.full winners count flags )
.

Definition dictionary_winners_partial_solve_wit_6 :=
forall (dictionary: (@list (@list Z))) (count: Z) (width: Z) (words: Z) (minimum_letters: Z) (maximum_letters: Z) (winners: Z) (minimums: (@list Z)) (maximums: (@list Z)) (flags: (@list Z)) (row: Z) (other: Z) (candidate_minimum: Z) (can_win: Z)  (PreH1 : (other <> row)) (PreH2 : (other < count)) (PreH3 : (0 <= row)) (PreH4 : (row < count)) (PreH5 : (1 <= count)) (PreH6 : (count <= 3000)) (PreH7 : (0 <= other)) (PreH8 : (other <= count)) (PreH9 : (1 <= width)) (PreH10 : (width <= 3000)) (PreH11 : (candidate_minimum = ((@Znth Z) (row) (minimums) (0)))) (PreH12 : (can_win = 1)) (PreH13 : (SmallerThanOtherMaxima candidate_minimum maximums row other )) (PreH14 : (DictionaryExtremaPrefix dictionary width minimums maximums count )) (PreH15 : (DictionaryWinnerPrefix dictionary count width flags row )),
  (IntArray2.full words 3000 3000 dictionary )
  **  (IntArray.full minimum_letters count minimums )
  **  (IntArray.full maximum_letters count maximums )
  **  (IntArray.full winners count flags )
|--
  “ (other <> row) ”
  &&  “ (other < count) ”
  &&  “ (0 <= row) ”
  &&  “ (row < count) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 3000) ”
  &&  “ (0 <= other) ”
  &&  “ (other <= count) ”
  &&  “ (1 <= width) ”
  &&  “ (width <= 3000) ”
  &&  “ (candidate_minimum = ((@Znth Z) (row) (minimums) (0))) ”
  &&  “ (can_win = 1) ”
  &&  “ (SmallerThanOtherMaxima candidate_minimum maximums row other ) ”
  &&  “ (DictionaryExtremaPrefix dictionary width minimums maximums count ) ”
  &&  “ (DictionaryWinnerPrefix dictionary count width flags row ) ”
  &&  (((maximum_letters + (other * sizeof(INT)))) # Int  |-> (Znth other maximums 0))
  **  (IntArray.missing_i maximum_letters other 0 count maximums )
  **  (IntArray2.full words 3000 3000 dictionary )
  **  (IntArray.full minimum_letters count minimums )
  **  (IntArray.full winners count flags )
.

Definition dictionary_winners_partial_solve_wit_7 :=
forall (dictionary: (@list (@list Z))) (count: Z) (width: Z) (words: Z) (minimum_letters: Z) (maximum_letters: Z) (winners: Z) (minimums: (@list Z)) (maximums: (@list Z)) (flags: (@list Z)) (row: Z) (other: Z) (candidate_minimum: Z) (can_win: Z)  (PreH1 : (other <> row)) (PreH2 : (other < count)) (PreH3 : (0 <= row)) (PreH4 : (row < count)) (PreH5 : (1 <= count)) (PreH6 : (count <= 3000)) (PreH7 : (0 <= other)) (PreH8 : (other <= count)) (PreH9 : (1 <= width)) (PreH10 : (width <= 3000)) (PreH11 : (candidate_minimum = ((@Znth Z) (row) (minimums) (0)))) (PreH12 : (can_win = 0)) (PreH13 : ~((SmallerThanOtherMaxima candidate_minimum maximums row other ))) (PreH14 : (DictionaryExtremaPrefix dictionary width minimums maximums count )) (PreH15 : (DictionaryWinnerPrefix dictionary count width flags row )),
  (IntArray2.full words 3000 3000 dictionary )
  **  (IntArray.full minimum_letters count minimums )
  **  (IntArray.full maximum_letters count maximums )
  **  (IntArray.full winners count flags )
|--
  “ (other <> row) ”
  &&  “ (other < count) ”
  &&  “ (0 <= row) ”
  &&  “ (row < count) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 3000) ”
  &&  “ (0 <= other) ”
  &&  “ (other <= count) ”
  &&  “ (1 <= width) ”
  &&  “ (width <= 3000) ”
  &&  “ (candidate_minimum = ((@Znth Z) (row) (minimums) (0))) ”
  &&  “ (can_win = 0) ”
  &&  “ ~((SmallerThanOtherMaxima candidate_minimum maximums row other )) ”
  &&  “ (DictionaryExtremaPrefix dictionary width minimums maximums count ) ”
  &&  “ (DictionaryWinnerPrefix dictionary count width flags row ) ”
  &&  (((maximum_letters + (other * sizeof(INT)))) # Int  |-> (Znth other maximums 0))
  **  (IntArray.missing_i maximum_letters other 0 count maximums )
  **  (IntArray2.full words 3000 3000 dictionary )
  **  (IntArray.full minimum_letters count minimums )
  **  (IntArray.full winners count flags )
.

Definition dictionary_winners_partial_solve_wit_8 :=
forall (dictionary: (@list (@list Z))) (count: Z) (width: Z) (words: Z) (minimum_letters: Z) (maximum_letters: Z) (winners: Z) (minimums: (@list Z)) (maximums: (@list Z)) (flags: (@list Z)) (row: Z) (other: Z) (candidate_minimum: Z) (can_win: Z)  (PreH1 : (other >= count)) (PreH2 : (0 <= row)) (PreH3 : (row < count)) (PreH4 : (1 <= count)) (PreH5 : (count <= 3000)) (PreH6 : (0 <= other)) (PreH7 : (other <= count)) (PreH8 : (1 <= width)) (PreH9 : (width <= 3000)) (PreH10 : (candidate_minimum = ((@Znth Z) (row) (minimums) (0)))) (PreH11 : (can_win = 1)) (PreH12 : (SmallerThanOtherMaxima candidate_minimum maximums row other )) (PreH13 : (DictionaryExtremaPrefix dictionary width minimums maximums count )) (PreH14 : (DictionaryWinnerPrefix dictionary count width flags row )),
  (IntArray2.full words 3000 3000 dictionary )
  **  (IntArray.full minimum_letters count minimums )
  **  (IntArray.full maximum_letters count maximums )
  **  (IntArray.full winners count flags )
|--
  “ (other >= count) ”
  &&  “ (0 <= row) ”
  &&  “ (row < count) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 3000) ”
  &&  “ (0 <= other) ”
  &&  “ (other <= count) ”
  &&  “ (1 <= width) ”
  &&  “ (width <= 3000) ”
  &&  “ (candidate_minimum = ((@Znth Z) (row) (minimums) (0))) ”
  &&  “ (can_win = 1) ”
  &&  “ (SmallerThanOtherMaxima candidate_minimum maximums row other ) ”
  &&  “ (DictionaryExtremaPrefix dictionary width minimums maximums count ) ”
  &&  “ (DictionaryWinnerPrefix dictionary count width flags row ) ”
  &&  (((winners + (row * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i winners row 0 count flags )
  **  (IntArray2.full words 3000 3000 dictionary )
  **  (IntArray.full minimum_letters count minimums )
  **  (IntArray.full maximum_letters count maximums )
.

Definition dictionary_winners_partial_solve_wit_9 :=
forall (dictionary: (@list (@list Z))) (count: Z) (width: Z) (words: Z) (minimum_letters: Z) (maximum_letters: Z) (winners: Z) (minimums: (@list Z)) (maximums: (@list Z)) (flags: (@list Z)) (row: Z) (other: Z) (candidate_minimum: Z) (can_win: Z)  (PreH1 : (other >= count)) (PreH2 : (0 <= row)) (PreH3 : (row < count)) (PreH4 : (1 <= count)) (PreH5 : (count <= 3000)) (PreH6 : (0 <= other)) (PreH7 : (other <= count)) (PreH8 : (1 <= width)) (PreH9 : (width <= 3000)) (PreH10 : (candidate_minimum = ((@Znth Z) (row) (minimums) (0)))) (PreH11 : (can_win = 0)) (PreH12 : ~((SmallerThanOtherMaxima candidate_minimum maximums row other ))) (PreH13 : (DictionaryExtremaPrefix dictionary width minimums maximums count )) (PreH14 : (DictionaryWinnerPrefix dictionary count width flags row )),
  (IntArray2.full words 3000 3000 dictionary )
  **  (IntArray.full minimum_letters count minimums )
  **  (IntArray.full maximum_letters count maximums )
  **  (IntArray.full winners count flags )
|--
  “ (other >= count) ”
  &&  “ (0 <= row) ”
  &&  “ (row < count) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 3000) ”
  &&  “ (0 <= other) ”
  &&  “ (other <= count) ”
  &&  “ (1 <= width) ”
  &&  “ (width <= 3000) ”
  &&  “ (candidate_minimum = ((@Znth Z) (row) (minimums) (0))) ”
  &&  “ (can_win = 0) ”
  &&  “ ~((SmallerThanOtherMaxima candidate_minimum maximums row other )) ”
  &&  “ (DictionaryExtremaPrefix dictionary width minimums maximums count ) ”
  &&  “ (DictionaryWinnerPrefix dictionary count width flags row ) ”
  &&  (((winners + (row * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i winners row 0 count flags )
  **  (IntArray2.full words 3000 3000 dictionary )
  **  (IntArray.full minimum_letters count minimums )
  **  (IntArray.full maximum_letters count maximums )
.

Module Type VC_Correct.

Include array2_Strategy_Correct.

Axiom proof_of_word_extreme_safety_wit_1 : word_extreme_safety_wit_1.
Axiom proof_of_word_extreme_safety_wit_2 : word_extreme_safety_wit_2.
Axiom proof_of_word_extreme_safety_wit_3 : word_extreme_safety_wit_3.
Axiom proof_of_word_extreme_safety_wit_4 : word_extreme_safety_wit_4.
Axiom proof_of_word_extreme_safety_wit_5 : word_extreme_safety_wit_5.
Axiom proof_of_word_extreme_safety_wit_6 : word_extreme_safety_wit_6.
Axiom proof_of_word_extreme_safety_wit_7 : word_extreme_safety_wit_7.
Axiom proof_of_word_extreme_safety_wit_8 : word_extreme_safety_wit_8.
Axiom proof_of_word_extreme_safety_wit_9 : word_extreme_safety_wit_9.
Axiom proof_of_word_extreme_safety_wit_10 : word_extreme_safety_wit_10.
Axiom proof_of_word_extreme_safety_wit_11 : word_extreme_safety_wit_11.
Axiom proof_of_word_extreme_entail_wit_1 : word_extreme_entail_wit_1.
Axiom proof_of_word_extreme_entail_wit_2_1 : word_extreme_entail_wit_2_1.
Axiom proof_of_word_extreme_entail_wit_2_2 : word_extreme_entail_wit_2_2.
Axiom proof_of_word_extreme_entail_wit_2_3 : word_extreme_entail_wit_2_3.
Axiom proof_of_word_extreme_entail_wit_2_4 : word_extreme_entail_wit_2_4.
Axiom proof_of_word_extreme_return_wit_1 : word_extreme_return_wit_1.
Axiom proof_of_word_extreme_partial_solve_wit_1 : word_extreme_partial_solve_wit_1.
Axiom proof_of_word_extreme_partial_solve_wit_2 : word_extreme_partial_solve_wit_2.
Axiom proof_of_dictionary_winners_safety_wit_1 : dictionary_winners_safety_wit_1.
Axiom proof_of_dictionary_winners_safety_wit_2 : dictionary_winners_safety_wit_2.
Axiom proof_of_dictionary_winners_safety_wit_3 : dictionary_winners_safety_wit_3.
Axiom proof_of_dictionary_winners_safety_wit_4 : dictionary_winners_safety_wit_4.
Axiom proof_of_dictionary_winners_safety_wit_5 : dictionary_winners_safety_wit_5.
Axiom proof_of_dictionary_winners_safety_wit_6 : dictionary_winners_safety_wit_6.
Axiom proof_of_dictionary_winners_safety_wit_7 : dictionary_winners_safety_wit_7.
Axiom proof_of_dictionary_winners_safety_wit_8 : dictionary_winners_safety_wit_8.
Axiom proof_of_dictionary_winners_safety_wit_9 : dictionary_winners_safety_wit_9.
Axiom proof_of_dictionary_winners_safety_wit_10 : dictionary_winners_safety_wit_10.
Axiom proof_of_dictionary_winners_safety_wit_11 : dictionary_winners_safety_wit_11.
Axiom proof_of_dictionary_winners_safety_wit_12 : dictionary_winners_safety_wit_12.
Axiom proof_of_dictionary_winners_safety_wit_13 : dictionary_winners_safety_wit_13.
Axiom proof_of_dictionary_winners_safety_wit_14 : dictionary_winners_safety_wit_14.
Axiom proof_of_dictionary_winners_safety_wit_15 : dictionary_winners_safety_wit_15.
Axiom proof_of_dictionary_winners_safety_wit_16 : dictionary_winners_safety_wit_16.
Axiom proof_of_dictionary_winners_safety_wit_17 : dictionary_winners_safety_wit_17.
Axiom proof_of_dictionary_winners_safety_wit_18 : dictionary_winners_safety_wit_18.
Axiom proof_of_dictionary_winners_safety_wit_19 : dictionary_winners_safety_wit_19.
Axiom proof_of_dictionary_winners_safety_wit_20 : dictionary_winners_safety_wit_20.
Axiom proof_of_dictionary_winners_safety_wit_21 : dictionary_winners_safety_wit_21.
Axiom proof_of_dictionary_winners_safety_wit_22 : dictionary_winners_safety_wit_22.
Axiom proof_of_dictionary_winners_safety_wit_23 : dictionary_winners_safety_wit_23.
Axiom proof_of_dictionary_winners_safety_wit_24 : dictionary_winners_safety_wit_24.
Axiom proof_of_dictionary_winners_safety_wit_25 : dictionary_winners_safety_wit_25.
Axiom proof_of_dictionary_winners_safety_wit_26 : dictionary_winners_safety_wit_26.
Axiom proof_of_dictionary_winners_entail_wit_1 : dictionary_winners_entail_wit_1.
Axiom proof_of_dictionary_winners_entail_wit_2 : dictionary_winners_entail_wit_2.
Axiom proof_of_dictionary_winners_entail_wit_3 : dictionary_winners_entail_wit_3.
Axiom proof_of_dictionary_winners_entail_wit_4 : dictionary_winners_entail_wit_4.
Axiom proof_of_dictionary_winners_entail_wit_5_1 : dictionary_winners_entail_wit_5_1.
Axiom proof_of_dictionary_winners_entail_wit_5_2 : dictionary_winners_entail_wit_5_2.
Axiom proof_of_dictionary_winners_entail_wit_5_3 : dictionary_winners_entail_wit_5_3.
Axiom proof_of_dictionary_winners_entail_wit_5_4 : dictionary_winners_entail_wit_5_4.
Axiom proof_of_dictionary_winners_entail_wit_5_5 : dictionary_winners_entail_wit_5_5.
Axiom proof_of_dictionary_winners_entail_wit_5_6 : dictionary_winners_entail_wit_5_6.
Axiom proof_of_dictionary_winners_entail_wit_6_1 : dictionary_winners_entail_wit_6_1.
Axiom proof_of_dictionary_winners_entail_wit_6_2 : dictionary_winners_entail_wit_6_2.
Axiom proof_of_dictionary_winners_return_wit_1 : dictionary_winners_return_wit_1.
Axiom proof_of_dictionary_winners_partial_solve_wit_1 : dictionary_winners_partial_solve_wit_1.
Axiom proof_of_dictionary_winners_partial_solve_wit_2 : dictionary_winners_partial_solve_wit_2.
Axiom proof_of_dictionary_winners_partial_solve_wit_3 : dictionary_winners_partial_solve_wit_3.
Axiom proof_of_dictionary_winners_partial_solve_wit_4 : dictionary_winners_partial_solve_wit_4.
Axiom proof_of_dictionary_winners_partial_solve_wit_5 : dictionary_winners_partial_solve_wit_5.
Axiom proof_of_dictionary_winners_partial_solve_wit_6 : dictionary_winners_partial_solve_wit_6.
Axiom proof_of_dictionary_winners_partial_solve_wit_7 : dictionary_winners_partial_solve_wit_7.
Axiom proof_of_dictionary_winners_partial_solve_wit_8 : dictionary_winners_partial_solve_wit_8.
Axiom proof_of_dictionary_winners_partial_solve_wit_9 : dictionary_winners_partial_solve_wit_9.

End VC_Correct.
