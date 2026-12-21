From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.NOIP.y2007.P1098 Require Import P1098_c_program.
From SimpleC.EE.LLM_bench.NOIP.y2007.P1098 Require Import P1098_c_program_spec.
Import P1098_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2007.P1098.P1098_lib.
Local Open Scope sac_scope.

(*----- Function is_expandable_range -----*)

Definition is_expandable_range_safety_wit_1 :=
forall (left: Z) (right: Z)  (PreH1 : (left >= right)),
  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition is_expandable_range_safety_wit_2 :=
forall (left: Z) (right: Z)  (PreH1 : (left < right)),
  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
|--
  “ (48 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 48) ”
.

Definition is_expandable_range_safety_wit_3 :=
forall (left: Z) (right: Z)  (PreH1 : (48 <= left)) (PreH2 : (left < right)),
  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
|--
  “ (57 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 57) ”
.

Definition is_expandable_range_safety_wit_4 :=
forall (left: Z) (right: Z)  (PreH1 : (right <= 57)) (PreH2 : (48 <= left)) (PreH3 : (left < right)),
  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition is_expandable_range_safety_wit_5 :=
forall (left: Z) (right: Z)  (PreH1 : (48 > left)) (PreH2 : (left < right)),
  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
|--
  “ (97 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 97) ”
.

Definition is_expandable_range_safety_wit_6 :=
forall (left: Z) (right: Z)  (PreH1 : (right > 57)) (PreH2 : (48 <= left)) (PreH3 : (left < right)),
  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
|--
  “ (97 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 97) ”
.

Definition is_expandable_range_safety_wit_7 :=
forall (left: Z) (right: Z)  (PreH1 : (97 <= left)) (PreH2 : (48 > left)) (PreH3 : (left < right)),
  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
|--
  “ False ”
.

Definition is_expandable_range_safety_wit_8 :=
forall (left: Z) (right: Z)  (PreH1 : (97 <= left)) (PreH2 : (right > 57)) (PreH3 : (48 <= left)) (PreH4 : (left < right)),
  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
|--
  “ (122 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 122) ”
.

Definition is_expandable_range_safety_wit_9 :=
forall (left: Z) (right: Z)  (PreH1 : (right <= 122)) (PreH2 : (97 <= left)) (PreH3 : (right > 57)) (PreH4 : (48 <= left)) (PreH5 : (left < right)),
  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition is_expandable_range_safety_wit_10 :=
forall (left: Z) (right: Z)  (PreH1 : (97 > left)) (PreH2 : (right > 57)) (PreH3 : (48 <= left)) (PreH4 : (left < right)),
  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition is_expandable_range_safety_wit_11 :=
forall (left: Z) (right: Z)  (PreH1 : (97 > left)) (PreH2 : (48 > left)) (PreH3 : (left < right)),
  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition is_expandable_range_safety_wit_12 :=
forall (left: Z) (right: Z)  (PreH1 : (right > 122)) (PreH2 : (97 <= left)) (PreH3 : (right > 57)) (PreH4 : (48 <= left)) (PreH5 : (left < right)),
  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition is_expandable_range_return_wit_1 :=
(
forall (left: Z) (right: Z)  (PreH1 : (97 > left)) (PreH2 : (right > 57)) (PreH3 : (48 <= left)) (PreH4 : (left < right)),
  TT && emp 
|--
  “ (0 = 0) ”
  &&  “ ~((RangeExpandable left right )) ”
  &&  emp
) \/
(
forall (left: Z) (right: Z)  (PreH1 : (97 > left)) (PreH2 : (right > 57)) (PreH3 : (48 <= left)) (PreH4 : (left < right)),
  TT && emp 
|--
  “ ~((RangeExpandable left right )) ”
  &&  emp
).

Definition is_expandable_range_return_wit_1_split_goal_1 :=
forall (left: Z) (right: Z)  (PreH1 : (97 > left)) (PreH2 : (right > 57)) (PreH3 : (48 <= left)) (PreH4 : (left < right)),
  ~((RangeExpandable left right ))
.

Definition is_expandable_range_return_wit_2 :=
(
forall (left: Z) (right: Z)  (PreH1 : (97 > left)) (PreH2 : (48 > left)) (PreH3 : (left < right)),
  TT && emp 
|--
  “ (0 = 0) ”
  &&  “ ~((RangeExpandable left right )) ”
  &&  emp
) \/
(
forall (left: Z) (right: Z)  (PreH1 : (97 > left)) (PreH2 : (48 > left)) (PreH3 : (left < right)),
  TT && emp 
|--
  “ ~((RangeExpandable left right )) ”
  &&  emp
).

Definition is_expandable_range_return_wit_2_split_goal_1 :=
forall (left: Z) (right: Z)  (PreH1 : (97 > left)) (PreH2 : (48 > left)) (PreH3 : (left < right)),
  ~((RangeExpandable left right ))
.

Definition is_expandable_range_return_wit_3 :=
(
forall (left: Z) (right: Z)  (PreH1 : (right > 122)) (PreH2 : (97 <= left)) (PreH3 : (right > 57)) (PreH4 : (48 <= left)) (PreH5 : (left < right)),
  TT && emp 
|--
  “ (0 = 0) ”
  &&  “ ~((RangeExpandable left right )) ”
  &&  emp
) \/
(
forall (left: Z) (right: Z)  (PreH1 : (right > 122)) (PreH2 : (97 <= left)) (PreH3 : (right > 57)) (PreH4 : (48 <= left)) (PreH5 : (left < right)),
  TT && emp 
|--
  “ ~((RangeExpandable left right )) ”
  &&  emp
).

Definition is_expandable_range_return_wit_3_split_goal_1 :=
forall (left: Z) (right: Z)  (PreH1 : (right > 122)) (PreH2 : (97 <= left)) (PreH3 : (right > 57)) (PreH4 : (48 <= left)) (PreH5 : (left < right)),
  ~((RangeExpandable left right ))
.

Definition is_expandable_range_return_wit_4 :=
(
forall (left: Z) (right: Z)  (PreH1 : (right <= 122)) (PreH2 : (97 <= left)) (PreH3 : (right > 57)) (PreH4 : (48 <= left)) (PreH5 : (left < right)),
  TT && emp 
|--
  “ (1 = 1) ”
  &&  “ (RangeExpandable left right ) ”
  &&  “ (48 <= left) ”
  &&  “ (left < right) ”
  &&  “ (right <= 122) ”
  &&  “ ((right - left ) <= 25) ”
  &&  emp
) \/
(
forall (left: Z) (right: Z)  (PreH1 : (right <= 122)) (PreH2 : (97 <= left)) (PreH3 : (right > 57)) (PreH4 : (48 <= left)) (PreH5 : (left < right)),
  TT && emp 
|--
  “ (RangeExpandable left right ) ”
  &&  emp
).

Definition is_expandable_range_return_wit_4_split_goal_1 :=
forall (left: Z) (right: Z)  (PreH1 : (right <= 122)) (PreH2 : (97 <= left)) (PreH3 : (right > 57)) (PreH4 : (48 <= left)) (PreH5 : (left < right)),
  (RangeExpandable left right )
.

Definition is_expandable_range_return_wit_5 :=
(
forall (left: Z) (right: Z)  (PreH1 : (right <= 57)) (PreH2 : (48 <= left)) (PreH3 : (left < right)),
  TT && emp 
|--
  “ (1 = 1) ”
  &&  “ (RangeExpandable left right ) ”
  &&  “ (48 <= left) ”
  &&  “ (left < right) ”
  &&  “ (right <= 122) ”
  &&  “ ((right - left ) <= 25) ”
  &&  emp
) \/
(
forall (left: Z) (right: Z)  (PreH1 : (right <= 57)) (PreH2 : (48 <= left)) (PreH3 : (left < right)),
  TT && emp 
|--
  “ (RangeExpandable left right ) ”
  &&  emp
).

Definition is_expandable_range_return_wit_5_split_goal_1 :=
forall (left: Z) (right: Z)  (PreH1 : (right <= 57)) (PreH2 : (48 <= left)) (PreH3 : (left < right)),
  (RangeExpandable left right )
.

Definition is_expandable_range_return_wit_6 :=
(
forall (left: Z) (right: Z)  (PreH1 : (left >= right)),
  TT && emp 
|--
  “ (0 = 0) ”
  &&  “ ~((RangeExpandable left right )) ”
  &&  emp
) \/
(
forall (left: Z) (right: Z)  (PreH1 : (left >= right)),
  TT && emp 
|--
  “ ~((RangeExpandable left right )) ”
  &&  emp
).

Definition is_expandable_range_return_wit_6_split_goal_1 :=
forall (left: Z) (right: Z)  (PreH1 : (left >= right)),
  ~((RangeExpandable left right ))
.

(*----- Function render_range_character -----*)

Definition render_range_character_safety_wit_1 :=
forall (style: Z) (code: Z)  (PreH1 : (1 <= style)) (PreH2 : (style <= 3)) (PreH3 : (0 <= code)) (PreH4 : (code <= 127)),
  ((( &( "style" ) )) # Int  |-> style)
  **  ((( &( "code" ) )) # Int  |-> code)
|--
  “ (3 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 3) ”
.

Definition render_range_character_safety_wit_2 :=
forall (style: Z) (code: Z)  (PreH1 : (style = 3)) (PreH2 : (1 <= style)) (PreH3 : (style <= 3)) (PreH4 : (0 <= code)) (PreH5 : (code <= 127)),
  ((( &( "style" ) )) # Int  |-> style)
  **  ((( &( "code" ) )) # Int  |-> code)
|--
  “ (42 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 42) ”
.

Definition render_range_character_safety_wit_3 :=
forall (style: Z) (code: Z)  (PreH1 : (style <> 3)) (PreH2 : (1 <= style)) (PreH3 : (style <= 3)) (PreH4 : (0 <= code)) (PreH5 : (code <= 127)),
  ((( &( "style" ) )) # Int  |-> style)
  **  ((( &( "code" ) )) # Int  |-> code)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition render_range_character_safety_wit_4 :=
forall (style: Z) (code: Z)  (PreH1 : (style = 2)) (PreH2 : (style <> 3)) (PreH3 : (1 <= style)) (PreH4 : (style <= 3)) (PreH5 : (0 <= code)) (PreH6 : (code <= 127)),
  ((( &( "style" ) )) # Int  |-> style)
  **  ((( &( "code" ) )) # Int  |-> code)
|--
  “ (97 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 97) ”
.

Definition render_range_character_safety_wit_5 :=
forall (style: Z) (code: Z)  (PreH1 : (97 <= code)) (PreH2 : (style = 2)) (PreH3 : (style <> 3)) (PreH4 : (1 <= style)) (PreH5 : (style <= 3)) (PreH6 : (0 <= code)) (PreH7 : (code <= 127)),
  ((( &( "style" ) )) # Int  |-> style)
  **  ((( &( "code" ) )) # Int  |-> code)
|--
  “ ((code - 32 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (code - 32 )) ”
.

Definition render_range_character_safety_wit_6 :=
forall (style: Z) (code: Z)  (PreH1 : (97 <= code)) (PreH2 : (style = 2)) (PreH3 : (style <> 3)) (PreH4 : (1 <= style)) (PreH5 : (style <= 3)) (PreH6 : (0 <= code)) (PreH7 : (code <= 127)),
  ((( &( "style" ) )) # Int  |-> style)
  **  ((( &( "code" ) )) # Int  |-> code)
|--
  “ (32 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 32) ”
.

Definition render_range_character_return_wit_1 :=
(
forall (style: Z) (code: Z)  (PreH1 : (style <> 2)) (PreH2 : (style <> 3)) (PreH3 : (1 <= style)) (PreH4 : (style <= 3)) (PreH5 : (0 <= code)) (PreH6 : (code <= 127)),
  TT && emp 
|--
  “ (code = (RenderRangeCharacter (style) (code))) ”
  &&  “ (0 <= code) ”
  &&  “ (code <= 127) ”
  &&  emp
) \/
(
forall (style: Z) (code: Z)  (PreH1 : (style <> 2)) (PreH2 : (style <> 3)) (PreH3 : (1 <= style)) (PreH4 : (style <= 3)) (PreH5 : (0 <= code)) (PreH6 : (code <= 127)),
  TT && emp 
|--
  “ (code = (RenderRangeCharacter (style) (code))) ”
  &&  emp
).

Definition render_range_character_return_wit_1_split_goal_1 :=
forall (style: Z) (code: Z)  (PreH1 : (style <> 2)) (PreH2 : (style <> 3)) (PreH3 : (1 <= style)) (PreH4 : (style <= 3)) (PreH5 : (0 <= code)) (PreH6 : (code <= 127)),
  (code = (RenderRangeCharacter (style) (code)))
.

Definition render_range_character_return_wit_2 :=
(
forall (style: Z) (code: Z)  (PreH1 : (97 > code)) (PreH2 : (style = 2)) (PreH3 : (style <> 3)) (PreH4 : (1 <= style)) (PreH5 : (style <= 3)) (PreH6 : (0 <= code)) (PreH7 : (code <= 127)),
  TT && emp 
|--
  “ (code = (RenderRangeCharacter (style) (code))) ”
  &&  “ (0 <= code) ”
  &&  “ (code <= 127) ”
  &&  emp
) \/
(
forall (style: Z) (code: Z)  (PreH1 : (97 > code)) (PreH2 : (style = 2)) (PreH3 : (style <> 3)) (PreH4 : (1 <= style)) (PreH5 : (style <= 3)) (PreH6 : (0 <= code)) (PreH7 : (code <= 127)),
  TT && emp 
|--
  “ (code = (RenderRangeCharacter (2) (code))) ”
  &&  emp
).

Definition render_range_character_return_wit_2_split_goal_1 :=
forall (style: Z) (code: Z)  (PreH1 : (97 > code)) (PreH2 : (style = 2)) (PreH3 : (style <> 3)) (PreH4 : (1 <= style)) (PreH5 : (style <= 3)) (PreH6 : (0 <= code)) (PreH7 : (code <= 127)),
  (code = (RenderRangeCharacter (2) (code)))
.

Definition render_range_character_return_wit_3 :=
(
forall (style: Z) (code: Z)  (PreH1 : (97 <= code)) (PreH2 : (style = 2)) (PreH3 : (style <> 3)) (PreH4 : (1 <= style)) (PreH5 : (style <= 3)) (PreH6 : (0 <= code)) (PreH7 : (code <= 127)),
  TT && emp 
|--
  “ ((code - 32 ) = (RenderRangeCharacter (style) (code))) ”
  &&  “ (0 <= (code - 32 )) ”
  &&  “ ((code - 32 ) <= 127) ”
  &&  emp
) \/
(
forall (style: Z) (code: Z)  (PreH1 : (97 <= code)) (PreH2 : (style = 2)) (PreH3 : (style <> 3)) (PreH4 : (1 <= style)) (PreH5 : (style <= 3)) (PreH6 : (0 <= code)) (PreH7 : (code <= 127)),
  TT && emp 
|--
  “ ((code - 32 ) = (RenderRangeCharacter (2) (code))) ”
  &&  emp
).

Definition render_range_character_return_wit_3_split_goal_1 :=
forall (style: Z) (code: Z)  (PreH1 : (97 <= code)) (PreH2 : (style = 2)) (PreH3 : (style <> 3)) (PreH4 : (1 <= style)) (PreH5 : (style <= 3)) (PreH6 : (0 <= code)) (PreH7 : (code <= 127)),
  ((code - 32 ) = (RenderRangeCharacter (2) (code)))
.

Definition render_range_character_return_wit_4 :=
(
forall (style: Z) (code: Z)  (PreH1 : (style = 3)) (PreH2 : (1 <= style)) (PreH3 : (style <= 3)) (PreH4 : (0 <= code)) (PreH5 : (code <= 127)),
  TT && emp 
|--
  “ (42 = (RenderRangeCharacter (style) (code))) ”
  &&  “ (0 <= 42) ”
  &&  “ (42 <= 127) ”
  &&  emp
) \/
(
forall (style: Z) (code: Z)  (PreH1 : (style = 3)) (PreH2 : (1 <= style)) (PreH3 : (style <= 3)) (PreH4 : (0 <= code)) (PreH5 : (code <= 127)),
  TT && emp 
|--
  “ (42 = (RenderRangeCharacter (3) (code))) ”
  &&  emp
).

Definition render_range_character_return_wit_4_split_goal_1 :=
forall (style: Z) (code: Z)  (PreH1 : (style = 3)) (PreH2 : (1 <= style)) (PreH3 : (style <= 3)) (PreH4 : (0 <= code)) (PreH5 : (code <= 127)),
  (42 = (RenderRangeCharacter (3) (code)))
.

(*----- Function append_expanded_range -----*)

Definition append_expanded_range_safety_wit_1 :=
forall (prefix: (@list Z)) (style: Z) (repeats: Z) (direction: Z) (left: Z) (right: Z) (output: Z) (used: Z)  (PreH1 : (1 <= style)) (PreH2 : (style <= 3)) (PreH3 : (1 <= repeats)) (PreH4 : (repeats <= 8)) (PreH5 : (1 <= direction)) (PreH6 : (direction <= 2)) (PreH7 : (48 <= left)) (PreH8 : (left < right)) (PreH9 : (right <= 122)) (PreH10 : ((right - left ) <= 25)) (PreH11 : (0 <= used)) (PreH12 : ((used + 192 ) <= 19200)),
  ((( &( "width" ) )) # Int  |->_)
  **  ((( &( "style" ) )) # Int  |-> style)
  **  ((( &( "repeats" ) )) # Int  |-> repeats)
  **  ((( &( "direction" ) )) # Int  |-> direction)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  ((( &( "used" ) )) # Int  |-> used)
  **  (IntArray.full output used prefix )
  **  (IntArray.undef_seg output used 19201 )
|--
  “ (((right - left ) - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((right - left ) - 1 )) ”
.

Definition append_expanded_range_safety_wit_2 :=
forall (prefix: (@list Z)) (style: Z) (repeats: Z) (direction: Z) (left: Z) (right: Z) (output: Z) (used: Z)  (PreH1 : (1 <= style)) (PreH2 : (style <= 3)) (PreH3 : (1 <= repeats)) (PreH4 : (repeats <= 8)) (PreH5 : (1 <= direction)) (PreH6 : (direction <= 2)) (PreH7 : (48 <= left)) (PreH8 : (left < right)) (PreH9 : (right <= 122)) (PreH10 : ((right - left ) <= 25)) (PreH11 : (0 <= used)) (PreH12 : ((used + 192 ) <= 19200)),
  ((( &( "width" ) )) # Int  |->_)
  **  ((( &( "style" ) )) # Int  |-> style)
  **  ((( &( "repeats" ) )) # Int  |-> repeats)
  **  ((( &( "direction" ) )) # Int  |-> direction)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  ((( &( "used" ) )) # Int  |-> used)
  **  (IntArray.full output used prefix )
  **  (IntArray.undef_seg output used 19201 )
|--
  “ ((right - left ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (right - left )) ”
.

Definition append_expanded_range_safety_wit_3 :=
forall (prefix: (@list Z)) (style: Z) (repeats: Z) (direction: Z) (left: Z) (right: Z) (output: Z) (used: Z)  (PreH1 : (1 <= style)) (PreH2 : (style <= 3)) (PreH3 : (1 <= repeats)) (PreH4 : (repeats <= 8)) (PreH5 : (1 <= direction)) (PreH6 : (direction <= 2)) (PreH7 : (48 <= left)) (PreH8 : (left < right)) (PreH9 : (right <= 122)) (PreH10 : ((right - left ) <= 25)) (PreH11 : (0 <= used)) (PreH12 : ((used + 192 ) <= 19200)),
  ((( &( "width" ) )) # Int  |->_)
  **  ((( &( "style" ) )) # Int  |-> style)
  **  ((( &( "repeats" ) )) # Int  |-> repeats)
  **  ((( &( "direction" ) )) # Int  |-> direction)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  ((( &( "used" ) )) # Int  |-> used)
  **  (IntArray.full output used prefix )
  **  (IntArray.undef_seg output used 19201 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition append_expanded_range_safety_wit_4 :=
forall (prefix: (@list Z)) (style: Z) (repeats: Z) (direction: Z) (left: Z) (right: Z) (output: Z) (used: Z)  (PreH1 : (1 <= style)) (PreH2 : (style <= 3)) (PreH3 : (1 <= repeats)) (PreH4 : (repeats <= 8)) (PreH5 : (1 <= direction)) (PreH6 : (direction <= 2)) (PreH7 : (48 <= left)) (PreH8 : (left < right)) (PreH9 : (right <= 122)) (PreH10 : ((right - left ) <= 25)) (PreH11 : (0 <= used)) (PreH12 : ((used + 192 ) <= 19200)),
  ((( &( "offset" ) )) # Int  |->_)
  **  ((( &( "width" ) )) # Int  |-> ((right - left ) - 1 ))
  **  ((( &( "style" ) )) # Int  |-> style)
  **  ((( &( "repeats" ) )) # Int  |-> repeats)
  **  ((( &( "direction" ) )) # Int  |-> direction)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  ((( &( "used" ) )) # Int  |-> used)
  **  (IntArray.full output used prefix )
  **  (IntArray.undef_seg output used 19201 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition append_expanded_range_safety_wit_5 :=
forall (prefix: (@list Z)) (style: Z) (repeats: Z) (direction: Z) (left: Z) (right: Z) (output: Z) (used: Z) (width: Z) (offset: Z) (used_2: Z)  (PreH1 : (offset < width)) (PreH2 : (1 <= style)) (PreH3 : (style <= 3)) (PreH4 : (1 <= repeats)) (PreH5 : (repeats <= 8)) (PreH6 : (1 <= direction)) (PreH7 : (direction <= 2)) (PreH8 : (48 <= left)) (PreH9 : (left < right)) (PreH10 : (right <= 122)) (PreH11 : (width = ((right - left ) - 1 ))) (PreH12 : (0 <= width)) (PreH13 : (width <= 24)) (PreH14 : (0 <= used)) (PreH15 : ((used + 192 ) <= 19200)) (PreH16 : (0 <= offset)) (PreH17 : (offset <= width)) (PreH18 : (used_2 = (used + (offset * repeats ) ))),
  ((( &( "code" ) )) # Int  |->_)
  **  ((( &( "style" ) )) # Int  |-> style)
  **  ((( &( "repeats" ) )) # Int  |-> repeats)
  **  ((( &( "direction" ) )) # Int  |-> direction)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "offset" ) )) # Int  |-> offset)
  **  ((( &( "used" ) )) # Int  |-> used_2)
  **  (IntArray.full output used_2 ((@app Z) (prefix) ((RangeFillPrefix (style) (repeats) (direction) (left) (right) (offset)))) )
  **  (IntArray.undef_seg output used_2 19201 )
|--
  “ (((left + 1 ) + offset ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((left + 1 ) + offset )) ”
.

Definition append_expanded_range_safety_wit_6 :=
forall (prefix: (@list Z)) (style: Z) (repeats: Z) (direction: Z) (left: Z) (right: Z) (output: Z) (used: Z) (width: Z) (offset: Z) (used_2: Z)  (PreH1 : (offset < width)) (PreH2 : (1 <= style)) (PreH3 : (style <= 3)) (PreH4 : (1 <= repeats)) (PreH5 : (repeats <= 8)) (PreH6 : (1 <= direction)) (PreH7 : (direction <= 2)) (PreH8 : (48 <= left)) (PreH9 : (left < right)) (PreH10 : (right <= 122)) (PreH11 : (width = ((right - left ) - 1 ))) (PreH12 : (0 <= width)) (PreH13 : (width <= 24)) (PreH14 : (0 <= used)) (PreH15 : ((used + 192 ) <= 19200)) (PreH16 : (0 <= offset)) (PreH17 : (offset <= width)) (PreH18 : (used_2 = (used + (offset * repeats ) ))),
  ((( &( "code" ) )) # Int  |->_)
  **  ((( &( "style" ) )) # Int  |-> style)
  **  ((( &( "repeats" ) )) # Int  |-> repeats)
  **  ((( &( "direction" ) )) # Int  |-> direction)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "offset" ) )) # Int  |-> offset)
  **  ((( &( "used" ) )) # Int  |-> used_2)
  **  (IntArray.full output used_2 ((@app Z) (prefix) ((RangeFillPrefix (style) (repeats) (direction) (left) (right) (offset)))) )
  **  (IntArray.undef_seg output used_2 19201 )
|--
  “ ((left + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (left + 1 )) ”
.

Definition append_expanded_range_safety_wit_7 :=
forall (prefix: (@list Z)) (style: Z) (repeats: Z) (direction: Z) (left: Z) (right: Z) (output: Z) (used: Z) (width: Z) (offset: Z) (used_2: Z)  (PreH1 : (offset < width)) (PreH2 : (1 <= style)) (PreH3 : (style <= 3)) (PreH4 : (1 <= repeats)) (PreH5 : (repeats <= 8)) (PreH6 : (1 <= direction)) (PreH7 : (direction <= 2)) (PreH8 : (48 <= left)) (PreH9 : (left < right)) (PreH10 : (right <= 122)) (PreH11 : (width = ((right - left ) - 1 ))) (PreH12 : (0 <= width)) (PreH13 : (width <= 24)) (PreH14 : (0 <= used)) (PreH15 : ((used + 192 ) <= 19200)) (PreH16 : (0 <= offset)) (PreH17 : (offset <= width)) (PreH18 : (used_2 = (used + (offset * repeats ) ))),
  ((( &( "code" ) )) # Int  |->_)
  **  ((( &( "style" ) )) # Int  |-> style)
  **  ((( &( "repeats" ) )) # Int  |-> repeats)
  **  ((( &( "direction" ) )) # Int  |-> direction)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "offset" ) )) # Int  |-> offset)
  **  ((( &( "used" ) )) # Int  |-> used_2)
  **  (IntArray.full output used_2 ((@app Z) (prefix) ((RangeFillPrefix (style) (repeats) (direction) (left) (right) (offset)))) )
  **  (IntArray.undef_seg output used_2 19201 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition append_expanded_range_safety_wit_8 :=
forall (prefix: (@list Z)) (style: Z) (repeats: Z) (direction: Z) (left: Z) (right: Z) (output: Z) (used: Z) (width: Z) (offset: Z) (used_2: Z)  (PreH1 : (offset < width)) (PreH2 : (1 <= style)) (PreH3 : (style <= 3)) (PreH4 : (1 <= repeats)) (PreH5 : (repeats <= 8)) (PreH6 : (1 <= direction)) (PreH7 : (direction <= 2)) (PreH8 : (48 <= left)) (PreH9 : (left < right)) (PreH10 : (right <= 122)) (PreH11 : (width = ((right - left ) - 1 ))) (PreH12 : (0 <= width)) (PreH13 : (width <= 24)) (PreH14 : (0 <= used)) (PreH15 : ((used + 192 ) <= 19200)) (PreH16 : (0 <= offset)) (PreH17 : (offset <= width)) (PreH18 : (used_2 = (used + (offset * repeats ) ))),
  ((( &( "code" ) )) # Int  |-> ((left + 1 ) + offset ))
  **  ((( &( "style" ) )) # Int  |-> style)
  **  ((( &( "repeats" ) )) # Int  |-> repeats)
  **  ((( &( "direction" ) )) # Int  |-> direction)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "offset" ) )) # Int  |-> offset)
  **  ((( &( "used" ) )) # Int  |-> used_2)
  **  (IntArray.full output used_2 ((@app Z) (prefix) ((RangeFillPrefix (style) (repeats) (direction) (left) (right) (offset)))) )
  **  (IntArray.undef_seg output used_2 19201 )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition append_expanded_range_safety_wit_9 :=
forall (prefix: (@list Z)) (style: Z) (repeats: Z) (direction: Z) (left: Z) (right: Z) (output: Z) (used: Z) (width: Z) (offset: Z) (used_2: Z)  (PreH1 : (direction = 2)) (PreH2 : (offset < width)) (PreH3 : (1 <= style)) (PreH4 : (style <= 3)) (PreH5 : (1 <= repeats)) (PreH6 : (repeats <= 8)) (PreH7 : (1 <= direction)) (PreH8 : (direction <= 2)) (PreH9 : (48 <= left)) (PreH10 : (left < right)) (PreH11 : (right <= 122)) (PreH12 : (width = ((right - left ) - 1 ))) (PreH13 : (0 <= width)) (PreH14 : (width <= 24)) (PreH15 : (0 <= used)) (PreH16 : ((used + 192 ) <= 19200)) (PreH17 : (0 <= offset)) (PreH18 : (offset <= width)) (PreH19 : (used_2 = (used + (offset * repeats ) ))),
  ((( &( "code" ) )) # Int  |-> ((left + 1 ) + offset ))
  **  ((( &( "style" ) )) # Int  |-> style)
  **  ((( &( "repeats" ) )) # Int  |-> repeats)
  **  ((( &( "direction" ) )) # Int  |-> direction)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "offset" ) )) # Int  |-> offset)
  **  ((( &( "used" ) )) # Int  |-> used_2)
  **  (IntArray.full output used_2 ((@app Z) (prefix) ((RangeFillPrefix (style) (repeats) (direction) (left) (right) (offset)))) )
  **  (IntArray.undef_seg output used_2 19201 )
|--
  “ (((right - 1 ) - offset ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((right - 1 ) - offset )) ”
.

Definition append_expanded_range_safety_wit_10 :=
forall (prefix: (@list Z)) (style: Z) (repeats: Z) (direction: Z) (left: Z) (right: Z) (output: Z) (used: Z) (width: Z) (offset: Z) (used_2: Z)  (PreH1 : (direction = 2)) (PreH2 : (offset < width)) (PreH3 : (1 <= style)) (PreH4 : (style <= 3)) (PreH5 : (1 <= repeats)) (PreH6 : (repeats <= 8)) (PreH7 : (1 <= direction)) (PreH8 : (direction <= 2)) (PreH9 : (48 <= left)) (PreH10 : (left < right)) (PreH11 : (right <= 122)) (PreH12 : (width = ((right - left ) - 1 ))) (PreH13 : (0 <= width)) (PreH14 : (width <= 24)) (PreH15 : (0 <= used)) (PreH16 : ((used + 192 ) <= 19200)) (PreH17 : (0 <= offset)) (PreH18 : (offset <= width)) (PreH19 : (used_2 = (used + (offset * repeats ) ))),
  ((( &( "code" ) )) # Int  |-> ((left + 1 ) + offset ))
  **  ((( &( "style" ) )) # Int  |-> style)
  **  ((( &( "repeats" ) )) # Int  |-> repeats)
  **  ((( &( "direction" ) )) # Int  |-> direction)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "offset" ) )) # Int  |-> offset)
  **  ((( &( "used" ) )) # Int  |-> used_2)
  **  (IntArray.full output used_2 ((@app Z) (prefix) ((RangeFillPrefix (style) (repeats) (direction) (left) (right) (offset)))) )
  **  (IntArray.undef_seg output used_2 19201 )
|--
  “ ((right - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (right - 1 )) ”
.

Definition append_expanded_range_safety_wit_11 :=
forall (prefix: (@list Z)) (style: Z) (repeats: Z) (direction: Z) (left: Z) (right: Z) (output: Z) (used: Z) (width: Z) (offset: Z) (used_2: Z)  (PreH1 : (direction = 2)) (PreH2 : (offset < width)) (PreH3 : (1 <= style)) (PreH4 : (style <= 3)) (PreH5 : (1 <= repeats)) (PreH6 : (repeats <= 8)) (PreH7 : (1 <= direction)) (PreH8 : (direction <= 2)) (PreH9 : (48 <= left)) (PreH10 : (left < right)) (PreH11 : (right <= 122)) (PreH12 : (width = ((right - left ) - 1 ))) (PreH13 : (0 <= width)) (PreH14 : (width <= 24)) (PreH15 : (0 <= used)) (PreH16 : ((used + 192 ) <= 19200)) (PreH17 : (0 <= offset)) (PreH18 : (offset <= width)) (PreH19 : (used_2 = (used + (offset * repeats ) ))),
  ((( &( "code" ) )) # Int  |-> ((left + 1 ) + offset ))
  **  ((( &( "style" ) )) # Int  |-> style)
  **  ((( &( "repeats" ) )) # Int  |-> repeats)
  **  ((( &( "direction" ) )) # Int  |-> direction)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "offset" ) )) # Int  |-> offset)
  **  ((( &( "used" ) )) # Int  |-> used_2)
  **  (IntArray.full output used_2 ((@app Z) (prefix) ((RangeFillPrefix (style) (repeats) (direction) (left) (right) (offset)))) )
  **  (IntArray.undef_seg output used_2 19201 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition append_expanded_range_safety_wit_12 :=
forall (prefix: (@list Z)) (style: Z) (repeats: Z) (direction: Z) (left: Z) (right: Z) (output: Z) (used: Z) (width: Z) (offset: Z) (used_2: Z) (retval: Z)  (PreH1 : (retval = (RenderRangeCharacter (style) (((right - 1 ) - offset ))))) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 127)) (PreH4 : (direction = 2)) (PreH5 : (offset < width)) (PreH6 : (1 <= style)) (PreH7 : (style <= 3)) (PreH8 : (1 <= repeats)) (PreH9 : (repeats <= 8)) (PreH10 : (1 <= direction)) (PreH11 : (direction <= 2)) (PreH12 : (48 <= left)) (PreH13 : (left < right)) (PreH14 : (right <= 122)) (PreH15 : (width = ((right - left ) - 1 ))) (PreH16 : (0 <= width)) (PreH17 : (width <= 24)) (PreH18 : (0 <= used)) (PreH19 : ((used + 192 ) <= 19200)) (PreH20 : (0 <= offset)) (PreH21 : (offset <= width)) (PreH22 : (used_2 = (used + (offset * repeats ) ))),
  ((( &( "copy" ) )) # Int  |->_)
  **  ((( &( "code" ) )) # Int  |-> retval)
  **  ((( &( "style" ) )) # Int  |-> style)
  **  ((( &( "repeats" ) )) # Int  |-> repeats)
  **  ((( &( "direction" ) )) # Int  |-> direction)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "offset" ) )) # Int  |-> offset)
  **  ((( &( "used" ) )) # Int  |-> used_2)
  **  (IntArray.full output used_2 ((@app Z) (prefix) ((RangeFillPrefix (style) (repeats) (direction) (left) (right) (offset)))) )
  **  (IntArray.undef_seg output used_2 19201 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition append_expanded_range_safety_wit_13 :=
forall (prefix: (@list Z)) (style: Z) (repeats: Z) (direction: Z) (left: Z) (right: Z) (output: Z) (used: Z) (width: Z) (offset: Z) (used_2: Z) (retval: Z)  (PreH1 : (retval = (RenderRangeCharacter (style) (((left + 1 ) + offset ))))) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 127)) (PreH4 : (direction <> 2)) (PreH5 : (offset < width)) (PreH6 : (1 <= style)) (PreH7 : (style <= 3)) (PreH8 : (1 <= repeats)) (PreH9 : (repeats <= 8)) (PreH10 : (1 <= direction)) (PreH11 : (direction <= 2)) (PreH12 : (48 <= left)) (PreH13 : (left < right)) (PreH14 : (right <= 122)) (PreH15 : (width = ((right - left ) - 1 ))) (PreH16 : (0 <= width)) (PreH17 : (width <= 24)) (PreH18 : (0 <= used)) (PreH19 : ((used + 192 ) <= 19200)) (PreH20 : (0 <= offset)) (PreH21 : (offset <= width)) (PreH22 : (used_2 = (used + (offset * repeats ) ))),
  ((( &( "copy" ) )) # Int  |->_)
  **  ((( &( "code" ) )) # Int  |-> retval)
  **  ((( &( "style" ) )) # Int  |-> style)
  **  ((( &( "repeats" ) )) # Int  |-> repeats)
  **  ((( &( "direction" ) )) # Int  |-> direction)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "offset" ) )) # Int  |-> offset)
  **  ((( &( "used" ) )) # Int  |-> used_2)
  **  (IntArray.full output used_2 ((@app Z) (prefix) ((RangeFillPrefix (style) (repeats) (direction) (left) (right) (offset)))) )
  **  (IntArray.undef_seg output used_2 19201 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition append_expanded_range_safety_wit_14 :=
forall (prefix: (@list Z)) (style: Z) (repeats: Z) (direction: Z) (left: Z) (right: Z) (output: Z) (used: Z) (width: Z) (offset: Z) (copy: Z) (used_2: Z) (code: Z)  (PreH1 : (copy < repeats)) (PreH2 : (1 <= style)) (PreH3 : (style <= 3)) (PreH4 : (1 <= repeats)) (PreH5 : (repeats <= 8)) (PreH6 : (1 <= direction)) (PreH7 : (direction <= 2)) (PreH8 : (48 <= left)) (PreH9 : (left < right)) (PreH10 : (right <= 122)) (PreH11 : (width = ((right - left ) - 1 ))) (PreH12 : (0 <= width)) (PreH13 : (width <= 24)) (PreH14 : (0 <= used)) (PreH15 : ((used + 192 ) <= 19200)) (PreH16 : (0 <= offset)) (PreH17 : (offset < width)) (PreH18 : (0 <= copy)) (PreH19 : (copy <= repeats)) (PreH20 : (used_2 = ((used + (offset * repeats ) ) + copy ))) (PreH21 : (code = (RenderRangeCharacter (style) ((RangeCode (direction) (left) (right) (offset)))))) (PreH22 : (0 <= code)) (PreH23 : (code <= 127)),
  (IntArray.full output (used_2 + 1 ) ((@app Z) (((@app Z) (((@app Z) (prefix) ((RangeFillPrefix (style) (repeats) (direction) (left) (right) (offset))))) ((RepeatASCII (code) (copy))))) (((@cons Z) (code) ((@nil Z))))) )
  **  (IntArray.undef_seg output (used_2 + 1 ) 19201 )
  **  ((( &( "style" ) )) # Int  |-> style)
  **  ((( &( "repeats" ) )) # Int  |-> repeats)
  **  ((( &( "direction" ) )) # Int  |-> direction)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "offset" ) )) # Int  |-> offset)
  **  ((( &( "copy" ) )) # Int  |-> copy)
  **  ((( &( "used" ) )) # Int  |-> used_2)
  **  ((( &( "code" ) )) # Int  |-> code)
|--
  “ ((used_2 + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (used_2 + 1 )) ”
.

Definition append_expanded_range_safety_wit_15 :=
forall (prefix: (@list Z)) (style: Z) (repeats: Z) (direction: Z) (left: Z) (right: Z) (output: Z) (used: Z) (width: Z) (offset: Z) (copy: Z) (used_2: Z) (code: Z)  (PreH1 : (copy < repeats)) (PreH2 : (1 <= style)) (PreH3 : (style <= 3)) (PreH4 : (1 <= repeats)) (PreH5 : (repeats <= 8)) (PreH6 : (1 <= direction)) (PreH7 : (direction <= 2)) (PreH8 : (48 <= left)) (PreH9 : (left < right)) (PreH10 : (right <= 122)) (PreH11 : (width = ((right - left ) - 1 ))) (PreH12 : (0 <= width)) (PreH13 : (width <= 24)) (PreH14 : (0 <= used)) (PreH15 : ((used + 192 ) <= 19200)) (PreH16 : (0 <= offset)) (PreH17 : (offset < width)) (PreH18 : (0 <= copy)) (PreH19 : (copy <= repeats)) (PreH20 : (used_2 = ((used + (offset * repeats ) ) + copy ))) (PreH21 : (code = (RenderRangeCharacter (style) ((RangeCode (direction) (left) (right) (offset)))))) (PreH22 : (0 <= code)) (PreH23 : (code <= 127)),
  (IntArray.full output (used_2 + 1 ) ((@app Z) (((@app Z) (((@app Z) (prefix) ((RangeFillPrefix (style) (repeats) (direction) (left) (right) (offset))))) ((RepeatASCII (code) (copy))))) (((@cons Z) (code) ((@nil Z))))) )
  **  (IntArray.undef_seg output (used_2 + 1 ) 19201 )
  **  ((( &( "style" ) )) # Int  |-> style)
  **  ((( &( "repeats" ) )) # Int  |-> repeats)
  **  ((( &( "direction" ) )) # Int  |-> direction)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "offset" ) )) # Int  |-> offset)
  **  ((( &( "copy" ) )) # Int  |-> copy)
  **  ((( &( "used" ) )) # Int  |-> used_2)
  **  ((( &( "code" ) )) # Int  |-> code)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition append_expanded_range_safety_wit_16 :=
forall (prefix: (@list Z)) (style: Z) (repeats: Z) (direction: Z) (left: Z) (right: Z) (output: Z) (used: Z) (width: Z) (offset: Z) (copy: Z) (used_2: Z) (code: Z)  (PreH1 : (copy < repeats)) (PreH2 : (1 <= style)) (PreH3 : (style <= 3)) (PreH4 : (1 <= repeats)) (PreH5 : (repeats <= 8)) (PreH6 : (1 <= direction)) (PreH7 : (direction <= 2)) (PreH8 : (48 <= left)) (PreH9 : (left < right)) (PreH10 : (right <= 122)) (PreH11 : (width = ((right - left ) - 1 ))) (PreH12 : (0 <= width)) (PreH13 : (width <= 24)) (PreH14 : (0 <= used)) (PreH15 : ((used + 192 ) <= 19200)) (PreH16 : (0 <= offset)) (PreH17 : (offset < width)) (PreH18 : (0 <= copy)) (PreH19 : (copy <= repeats)) (PreH20 : (used_2 = ((used + (offset * repeats ) ) + copy ))) (PreH21 : (code = (RenderRangeCharacter (style) ((RangeCode (direction) (left) (right) (offset)))))) (PreH22 : (0 <= code)) (PreH23 : (code <= 127)),
  (IntArray.full output (used_2 + 1 ) ((@app Z) (((@app Z) (((@app Z) (prefix) ((RangeFillPrefix (style) (repeats) (direction) (left) (right) (offset))))) ((RepeatASCII (code) (copy))))) (((@cons Z) (code) ((@nil Z))))) )
  **  (IntArray.undef_seg output (used_2 + 1 ) 19201 )
  **  ((( &( "style" ) )) # Int  |-> style)
  **  ((( &( "repeats" ) )) # Int  |-> repeats)
  **  ((( &( "direction" ) )) # Int  |-> direction)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "offset" ) )) # Int  |-> offset)
  **  ((( &( "copy" ) )) # Int  |-> copy)
  **  ((( &( "used" ) )) # Int  |-> (used_2 + 1 ))
  **  ((( &( "code" ) )) # Int  |-> code)
|--
  “ ((copy + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (copy + 1 )) ”
.

Definition append_expanded_range_safety_wit_17 :=
forall (prefix: (@list Z)) (style: Z) (repeats: Z) (direction: Z) (left: Z) (right: Z) (output: Z) (used: Z) (width: Z) (offset: Z) (copy: Z) (used_2: Z) (code: Z)  (PreH1 : (copy < repeats)) (PreH2 : (1 <= style)) (PreH3 : (style <= 3)) (PreH4 : (1 <= repeats)) (PreH5 : (repeats <= 8)) (PreH6 : (1 <= direction)) (PreH7 : (direction <= 2)) (PreH8 : (48 <= left)) (PreH9 : (left < right)) (PreH10 : (right <= 122)) (PreH11 : (width = ((right - left ) - 1 ))) (PreH12 : (0 <= width)) (PreH13 : (width <= 24)) (PreH14 : (0 <= used)) (PreH15 : ((used + 192 ) <= 19200)) (PreH16 : (0 <= offset)) (PreH17 : (offset < width)) (PreH18 : (0 <= copy)) (PreH19 : (copy <= repeats)) (PreH20 : (used_2 = ((used + (offset * repeats ) ) + copy ))) (PreH21 : (code = (RenderRangeCharacter (style) ((RangeCode (direction) (left) (right) (offset)))))) (PreH22 : (0 <= code)) (PreH23 : (code <= 127)),
  (IntArray.full output (used_2 + 1 ) ((@app Z) (((@app Z) (((@app Z) (prefix) ((RangeFillPrefix (style) (repeats) (direction) (left) (right) (offset))))) ((RepeatASCII (code) (copy))))) (((@cons Z) (code) ((@nil Z))))) )
  **  (IntArray.undef_seg output (used_2 + 1 ) 19201 )
  **  ((( &( "style" ) )) # Int  |-> style)
  **  ((( &( "repeats" ) )) # Int  |-> repeats)
  **  ((( &( "direction" ) )) # Int  |-> direction)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "offset" ) )) # Int  |-> offset)
  **  ((( &( "copy" ) )) # Int  |-> copy)
  **  ((( &( "used" ) )) # Int  |-> (used_2 + 1 ))
  **  ((( &( "code" ) )) # Int  |-> code)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition append_expanded_range_safety_wit_18 :=
forall (prefix: (@list Z)) (style: Z) (repeats: Z) (direction: Z) (left: Z) (right: Z) (output: Z) (used: Z) (width: Z) (offset: Z) (copy: Z) (used_2: Z) (code: Z)  (PreH1 : (copy >= repeats)) (PreH2 : (1 <= style)) (PreH3 : (style <= 3)) (PreH4 : (1 <= repeats)) (PreH5 : (repeats <= 8)) (PreH6 : (1 <= direction)) (PreH7 : (direction <= 2)) (PreH8 : (48 <= left)) (PreH9 : (left < right)) (PreH10 : (right <= 122)) (PreH11 : (width = ((right - left ) - 1 ))) (PreH12 : (0 <= width)) (PreH13 : (width <= 24)) (PreH14 : (0 <= used)) (PreH15 : ((used + 192 ) <= 19200)) (PreH16 : (0 <= offset)) (PreH17 : (offset < width)) (PreH18 : (0 <= copy)) (PreH19 : (copy <= repeats)) (PreH20 : (used_2 = ((used + (offset * repeats ) ) + copy ))) (PreH21 : (code = (RenderRangeCharacter (style) ((RangeCode (direction) (left) (right) (offset)))))) (PreH22 : (0 <= code)) (PreH23 : (code <= 127)),
  ((( &( "style" ) )) # Int  |-> style)
  **  ((( &( "repeats" ) )) # Int  |-> repeats)
  **  ((( &( "direction" ) )) # Int  |-> direction)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "offset" ) )) # Int  |-> offset)
  **  ((( &( "used" ) )) # Int  |-> used_2)
  **  (IntArray.full output used_2 ((@app Z) (((@app Z) (prefix) ((RangeFillPrefix (style) (repeats) (direction) (left) (right) (offset))))) ((RepeatASCII (code) (copy)))) )
  **  (IntArray.undef_seg output used_2 19201 )
|--
  “ ((offset + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (offset + 1 )) ”
.

Definition append_expanded_range_safety_wit_19 :=
forall (prefix: (@list Z)) (style: Z) (repeats: Z) (direction: Z) (left: Z) (right: Z) (output: Z) (used: Z) (width: Z) (offset: Z) (copy: Z) (used_2: Z) (code: Z)  (PreH1 : (copy >= repeats)) (PreH2 : (1 <= style)) (PreH3 : (style <= 3)) (PreH4 : (1 <= repeats)) (PreH5 : (repeats <= 8)) (PreH6 : (1 <= direction)) (PreH7 : (direction <= 2)) (PreH8 : (48 <= left)) (PreH9 : (left < right)) (PreH10 : (right <= 122)) (PreH11 : (width = ((right - left ) - 1 ))) (PreH12 : (0 <= width)) (PreH13 : (width <= 24)) (PreH14 : (0 <= used)) (PreH15 : ((used + 192 ) <= 19200)) (PreH16 : (0 <= offset)) (PreH17 : (offset < width)) (PreH18 : (0 <= copy)) (PreH19 : (copy <= repeats)) (PreH20 : (used_2 = ((used + (offset * repeats ) ) + copy ))) (PreH21 : (code = (RenderRangeCharacter (style) ((RangeCode (direction) (left) (right) (offset)))))) (PreH22 : (0 <= code)) (PreH23 : (code <= 127)),
  ((( &( "style" ) )) # Int  |-> style)
  **  ((( &( "repeats" ) )) # Int  |-> repeats)
  **  ((( &( "direction" ) )) # Int  |-> direction)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "offset" ) )) # Int  |-> offset)
  **  ((( &( "used" ) )) # Int  |-> used_2)
  **  (IntArray.full output used_2 ((@app Z) (((@app Z) (prefix) ((RangeFillPrefix (style) (repeats) (direction) (left) (right) (offset))))) ((RepeatASCII (code) (copy)))) )
  **  (IntArray.undef_seg output used_2 19201 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition append_expanded_range_entail_wit_1 :=
(
forall (prefix: (@list Z)) (style: Z) (repeats: Z) (direction: Z) (left: Z) (right: Z) (output: Z) (used: Z)  (PreH1 : (1 <= style)) (PreH2 : (style <= 3)) (PreH3 : (1 <= repeats)) (PreH4 : (repeats <= 8)) (PreH5 : (1 <= direction)) (PreH6 : (direction <= 2)) (PreH7 : (48 <= left)) (PreH8 : (left < right)) (PreH9 : (right <= 122)) (PreH10 : ((right - left ) <= 25)) (PreH11 : (0 <= used)) (PreH12 : ((used + 192 ) <= 19200)),
  (IntArray.full output used prefix )
  **  (IntArray.undef_seg output used 19201 )
|--
  “ (1 <= style) ”
  &&  “ (style <= 3) ”
  &&  “ (1 <= repeats) ”
  &&  “ (repeats <= 8) ”
  &&  “ (1 <= direction) ”
  &&  “ (direction <= 2) ”
  &&  “ (48 <= left) ”
  &&  “ (left < right) ”
  &&  “ (right <= 122) ”
  &&  “ (((right - left ) - 1 ) = ((right - left ) - 1 )) ”
  &&  “ (0 <= ((right - left ) - 1 )) ”
  &&  “ (((right - left ) - 1 ) <= 24) ”
  &&  “ (0 <= used) ”
  &&  “ ((used + 192 ) <= 19200) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= ((right - left ) - 1 )) ”
  &&  “ (used = (used + (0 * repeats ) )) ”
  &&  (IntArray.full output used ((@app Z) (prefix) ((RangeFillPrefix (style) (repeats) (direction) (left) (right) (0)))) )
  **  (IntArray.undef_seg output used 19201 )
) \/
(
forall (prefix: (@list Z)) (style: Z) (repeats: Z) (direction: Z) (left: Z) (right: Z) (used: Z)  (PreH1 : (1 <= style)) (PreH2 : (style <= 3)) (PreH3 : (1 <= repeats)) (PreH4 : (repeats <= 8)) (PreH5 : (1 <= direction)) (PreH6 : (direction <= 2)) (PreH7 : (48 <= left)) (PreH8 : (left < right)) (PreH9 : (right <= 122)) (PreH10 : ((right - left ) <= 25)) (PreH11 : (0 <= used)) (PreH12 : ((used + 192 ) <= 19200)),
  TT && emp 
|--
  “ (prefix = ((@app Z) (prefix) ((RangeFillPrefix (style) (repeats) (direction) (left) (right) (0))))) ”
  &&  emp
).

Definition append_expanded_range_entail_wit_1_split_goal_1 :=
forall (prefix: (@list Z)) (style: Z) (repeats: Z) (direction: Z) (left: Z) (right: Z) (used: Z)  (PreH1 : (1 <= style)) (PreH2 : (style <= 3)) (PreH3 : (1 <= repeats)) (PreH4 : (repeats <= 8)) (PreH5 : (1 <= direction)) (PreH6 : (direction <= 2)) (PreH7 : (48 <= left)) (PreH8 : (left < right)) (PreH9 : (right <= 122)) (PreH10 : ((right - left ) <= 25)) (PreH11 : (0 <= used)) (PreH12 : ((used + 192 ) <= 19200)),
  (prefix = ((@app Z) (prefix) ((RangeFillPrefix (style) (repeats) (direction) (left) (right) (0)))))
.

Definition append_expanded_range_entail_wit_2_1 :=
(
forall (prefix: (@list Z)) (style: Z) (repeats: Z) (direction: Z) (left: Z) (right: Z) (output: Z) (used: Z) (width: Z) (offset: Z) (used_2: Z) (retval: Z)  (PreH1 : (retval = (RenderRangeCharacter (style) (((right - 1 ) - offset ))))) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 127)) (PreH4 : (direction = 2)) (PreH5 : (offset < width)) (PreH6 : (1 <= style)) (PreH7 : (style <= 3)) (PreH8 : (1 <= repeats)) (PreH9 : (repeats <= 8)) (PreH10 : (1 <= direction)) (PreH11 : (direction <= 2)) (PreH12 : (48 <= left)) (PreH13 : (left < right)) (PreH14 : (right <= 122)) (PreH15 : (width = ((right - left ) - 1 ))) (PreH16 : (0 <= width)) (PreH17 : (width <= 24)) (PreH18 : (0 <= used)) (PreH19 : ((used + 192 ) <= 19200)) (PreH20 : (0 <= offset)) (PreH21 : (offset <= width)) (PreH22 : (used_2 = (used + (offset * repeats ) ))),
  (IntArray.full output used_2 ((@app Z) (prefix) ((RangeFillPrefix (style) (repeats) (direction) (left) (right) (offset)))) )
  **  (IntArray.undef_seg output used_2 19201 )
|--
  “ (1 <= style) ”
  &&  “ (style <= 3) ”
  &&  “ (1 <= repeats) ”
  &&  “ (repeats <= 8) ”
  &&  “ (1 <= direction) ”
  &&  “ (direction <= 2) ”
  &&  “ (48 <= left) ”
  &&  “ (left < right) ”
  &&  “ (right <= 122) ”
  &&  “ (width = ((right - left ) - 1 )) ”
  &&  “ (0 <= width) ”
  &&  “ (width <= 24) ”
  &&  “ (0 <= used) ”
  &&  “ ((used + 192 ) <= 19200) ”
  &&  “ (0 <= offset) ”
  &&  “ (offset < width) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= repeats) ”
  &&  “ (used_2 = ((used + (offset * repeats ) ) + 0 )) ”
  &&  “ (retval = (RenderRangeCharacter (style) ((RangeCode (direction) (left) (right) (offset))))) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= 127) ”
  &&  (IntArray.full output used_2 ((@app Z) (((@app Z) (prefix) ((RangeFillPrefix (style) (repeats) (direction) (left) (right) (offset))))) ((RepeatASCII (retval) (0)))) )
  **  (IntArray.undef_seg output used_2 19201 )
) \/
(
forall (prefix: (@list Z)) (style: Z) (repeats: Z) (direction: Z) (left: Z) (right: Z) (used: Z) (width: Z) (offset: Z) (used_2: Z) (retval: Z)  (PreH1 : (retval = (RenderRangeCharacter (style) (((right - 1 ) - offset ))))) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 127)) (PreH4 : (direction = 2)) (PreH5 : (offset < width)) (PreH6 : (1 <= style)) (PreH7 : (style <= 3)) (PreH8 : (1 <= repeats)) (PreH9 : (repeats <= 8)) (PreH10 : (1 <= direction)) (PreH11 : (direction <= 2)) (PreH12 : (48 <= left)) (PreH13 : (left < right)) (PreH14 : (right <= 122)) (PreH15 : (width = ((right - left ) - 1 ))) (PreH16 : (0 <= width)) (PreH17 : (width <= 24)) (PreH18 : (0 <= used)) (PreH19 : ((used + 192 ) <= 19200)) (PreH20 : (0 <= offset)) (PreH21 : (offset <= width)) (PreH22 : (used_2 = (used + (offset * repeats ) ))),
  TT && emp 
|--
  “ (retval = (RenderRangeCharacter (style) ((RangeCode (2) (left) (right) (offset))))) ”
  &&  “ (((@app Z) (prefix) ((RangeFillPrefix (style) (repeats) (2) (left) (right) (offset)))) = ((@app Z) (((@app Z) (prefix) ((RangeFillPrefix (style) (repeats) (2) (left) (right) (offset))))) ((RepeatASCII (retval) (0))))) ”
  &&  emp
).

Definition append_expanded_range_entail_wit_2_1_split_goal_1 :=
forall (style: Z) (repeats: Z) (direction: Z) (left: Z) (right: Z) (used: Z) (width: Z) (offset: Z) (used_2: Z) (retval: Z)  (PreH1 : (retval = (RenderRangeCharacter (style) (((right - 1 ) - offset ))))) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 127)) (PreH4 : (direction = 2)) (PreH5 : (offset < width)) (PreH6 : (1 <= style)) (PreH7 : (style <= 3)) (PreH8 : (1 <= repeats)) (PreH9 : (repeats <= 8)) (PreH10 : (1 <= direction)) (PreH11 : (direction <= 2)) (PreH12 : (48 <= left)) (PreH13 : (left < right)) (PreH14 : (right <= 122)) (PreH15 : (width = ((right - left ) - 1 ))) (PreH16 : (0 <= width)) (PreH17 : (width <= 24)) (PreH18 : (0 <= used)) (PreH19 : ((used + 192 ) <= 19200)) (PreH20 : (0 <= offset)) (PreH21 : (offset <= width)) (PreH22 : (used_2 = (used + (offset * repeats ) ))),
  (retval = (RenderRangeCharacter (style) ((RangeCode (2) (left) (right) (offset)))))
.

Definition append_expanded_range_entail_wit_2_1_split_goal_2 :=
forall (prefix: (@list Z)) (style: Z) (repeats: Z) (direction: Z) (left: Z) (right: Z) (used: Z) (width: Z) (offset: Z) (used_2: Z) (retval: Z)  (PreH1 : (retval = (RenderRangeCharacter (style) (((right - 1 ) - offset ))))) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 127)) (PreH4 : (direction = 2)) (PreH5 : (offset < width)) (PreH6 : (1 <= style)) (PreH7 : (style <= 3)) (PreH8 : (1 <= repeats)) (PreH9 : (repeats <= 8)) (PreH10 : (1 <= direction)) (PreH11 : (direction <= 2)) (PreH12 : (48 <= left)) (PreH13 : (left < right)) (PreH14 : (right <= 122)) (PreH15 : (width = ((right - left ) - 1 ))) (PreH16 : (0 <= width)) (PreH17 : (width <= 24)) (PreH18 : (0 <= used)) (PreH19 : ((used + 192 ) <= 19200)) (PreH20 : (0 <= offset)) (PreH21 : (offset <= width)) (PreH22 : (used_2 = (used + (offset * repeats ) ))),
  (((@app Z) (prefix) ((RangeFillPrefix (style) (repeats) (2) (left) (right) (offset)))) = ((@app Z) (((@app Z) (prefix) ((RangeFillPrefix (style) (repeats) (2) (left) (right) (offset))))) ((RepeatASCII (retval) (0)))))
.

Definition append_expanded_range_entail_wit_2_2 :=
(
forall (prefix: (@list Z)) (style: Z) (repeats: Z) (direction: Z) (left: Z) (right: Z) (output: Z) (used: Z) (width: Z) (offset: Z) (used_2: Z) (retval: Z)  (PreH1 : (retval = (RenderRangeCharacter (style) (((left + 1 ) + offset ))))) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 127)) (PreH4 : (direction <> 2)) (PreH5 : (offset < width)) (PreH6 : (1 <= style)) (PreH7 : (style <= 3)) (PreH8 : (1 <= repeats)) (PreH9 : (repeats <= 8)) (PreH10 : (1 <= direction)) (PreH11 : (direction <= 2)) (PreH12 : (48 <= left)) (PreH13 : (left < right)) (PreH14 : (right <= 122)) (PreH15 : (width = ((right - left ) - 1 ))) (PreH16 : (0 <= width)) (PreH17 : (width <= 24)) (PreH18 : (0 <= used)) (PreH19 : ((used + 192 ) <= 19200)) (PreH20 : (0 <= offset)) (PreH21 : (offset <= width)) (PreH22 : (used_2 = (used + (offset * repeats ) ))),
  (IntArray.full output used_2 ((@app Z) (prefix) ((RangeFillPrefix (style) (repeats) (direction) (left) (right) (offset)))) )
  **  (IntArray.undef_seg output used_2 19201 )
|--
  “ (1 <= style) ”
  &&  “ (style <= 3) ”
  &&  “ (1 <= repeats) ”
  &&  “ (repeats <= 8) ”
  &&  “ (1 <= direction) ”
  &&  “ (direction <= 2) ”
  &&  “ (48 <= left) ”
  &&  “ (left < right) ”
  &&  “ (right <= 122) ”
  &&  “ (width = ((right - left ) - 1 )) ”
  &&  “ (0 <= width) ”
  &&  “ (width <= 24) ”
  &&  “ (0 <= used) ”
  &&  “ ((used + 192 ) <= 19200) ”
  &&  “ (0 <= offset) ”
  &&  “ (offset < width) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= repeats) ”
  &&  “ (used_2 = ((used + (offset * repeats ) ) + 0 )) ”
  &&  “ (retval = (RenderRangeCharacter (style) ((RangeCode (direction) (left) (right) (offset))))) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= 127) ”
  &&  (IntArray.full output used_2 ((@app Z) (((@app Z) (prefix) ((RangeFillPrefix (style) (repeats) (direction) (left) (right) (offset))))) ((RepeatASCII (retval) (0)))) )
  **  (IntArray.undef_seg output used_2 19201 )
) \/
(
forall (prefix: (@list Z)) (style: Z) (repeats: Z) (direction: Z) (left: Z) (right: Z) (used: Z) (width: Z) (offset: Z) (used_2: Z) (retval: Z)  (PreH1 : (retval = (RenderRangeCharacter (style) (((left + 1 ) + offset ))))) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 127)) (PreH4 : (direction <> 2)) (PreH5 : (offset < width)) (PreH6 : (1 <= style)) (PreH7 : (style <= 3)) (PreH8 : (1 <= repeats)) (PreH9 : (repeats <= 8)) (PreH10 : (1 <= direction)) (PreH11 : (direction <= 2)) (PreH12 : (48 <= left)) (PreH13 : (left < right)) (PreH14 : (right <= 122)) (PreH15 : (width = ((right - left ) - 1 ))) (PreH16 : (0 <= width)) (PreH17 : (width <= 24)) (PreH18 : (0 <= used)) (PreH19 : ((used + 192 ) <= 19200)) (PreH20 : (0 <= offset)) (PreH21 : (offset <= width)) (PreH22 : (used_2 = (used + (offset * repeats ) ))),
  TT && emp 
|--
  “ (retval = (RenderRangeCharacter (style) ((RangeCode (direction) (left) (right) (offset))))) ”
  &&  “ (((@app Z) (prefix) ((RangeFillPrefix (style) (repeats) (direction) (left) (right) (offset)))) = ((@app Z) (((@app Z) (prefix) ((RangeFillPrefix (style) (repeats) (direction) (left) (right) (offset))))) ((RepeatASCII (retval) (0))))) ”
  &&  emp
).

Definition append_expanded_range_entail_wit_2_2_split_goal_1 :=
forall (style: Z) (repeats: Z) (direction: Z) (left: Z) (right: Z) (used: Z) (width: Z) (offset: Z) (used_2: Z) (retval: Z)  (PreH1 : (retval = (RenderRangeCharacter (style) (((left + 1 ) + offset ))))) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 127)) (PreH4 : (direction <> 2)) (PreH5 : (offset < width)) (PreH6 : (1 <= style)) (PreH7 : (style <= 3)) (PreH8 : (1 <= repeats)) (PreH9 : (repeats <= 8)) (PreH10 : (1 <= direction)) (PreH11 : (direction <= 2)) (PreH12 : (48 <= left)) (PreH13 : (left < right)) (PreH14 : (right <= 122)) (PreH15 : (width = ((right - left ) - 1 ))) (PreH16 : (0 <= width)) (PreH17 : (width <= 24)) (PreH18 : (0 <= used)) (PreH19 : ((used + 192 ) <= 19200)) (PreH20 : (0 <= offset)) (PreH21 : (offset <= width)) (PreH22 : (used_2 = (used + (offset * repeats ) ))),
  (retval = (RenderRangeCharacter (style) ((RangeCode (direction) (left) (right) (offset)))))
.

Definition append_expanded_range_entail_wit_2_2_split_goal_2 :=
forall (prefix: (@list Z)) (style: Z) (repeats: Z) (direction: Z) (left: Z) (right: Z) (used: Z) (width: Z) (offset: Z) (used_2: Z) (retval: Z)  (PreH1 : (retval = (RenderRangeCharacter (style) (((left + 1 ) + offset ))))) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 127)) (PreH4 : (direction <> 2)) (PreH5 : (offset < width)) (PreH6 : (1 <= style)) (PreH7 : (style <= 3)) (PreH8 : (1 <= repeats)) (PreH9 : (repeats <= 8)) (PreH10 : (1 <= direction)) (PreH11 : (direction <= 2)) (PreH12 : (48 <= left)) (PreH13 : (left < right)) (PreH14 : (right <= 122)) (PreH15 : (width = ((right - left ) - 1 ))) (PreH16 : (0 <= width)) (PreH17 : (width <= 24)) (PreH18 : (0 <= used)) (PreH19 : ((used + 192 ) <= 19200)) (PreH20 : (0 <= offset)) (PreH21 : (offset <= width)) (PreH22 : (used_2 = (used + (offset * repeats ) ))),
  (((@app Z) (prefix) ((RangeFillPrefix (style) (repeats) (direction) (left) (right) (offset)))) = ((@app Z) (((@app Z) (prefix) ((RangeFillPrefix (style) (repeats) (direction) (left) (right) (offset))))) ((RepeatASCII (retval) (0)))))
.

Definition append_expanded_range_entail_wit_3 :=
(
forall (prefix: (@list Z)) (style: Z) (repeats: Z) (direction: Z) (left: Z) (right: Z) (output: Z) (used: Z) (width: Z) (offset: Z) (copy: Z) (used_2: Z) (code: Z)  (PreH1 : (copy < repeats)) (PreH2 : (1 <= style)) (PreH3 : (style <= 3)) (PreH4 : (1 <= repeats)) (PreH5 : (repeats <= 8)) (PreH6 : (1 <= direction)) (PreH7 : (direction <= 2)) (PreH8 : (48 <= left)) (PreH9 : (left < right)) (PreH10 : (right <= 122)) (PreH11 : (width = ((right - left ) - 1 ))) (PreH12 : (0 <= width)) (PreH13 : (width <= 24)) (PreH14 : (0 <= used)) (PreH15 : ((used + 192 ) <= 19200)) (PreH16 : (0 <= offset)) (PreH17 : (offset < width)) (PreH18 : (0 <= copy)) (PreH19 : (copy <= repeats)) (PreH20 : (used_2 = ((used + (offset * repeats ) ) + copy ))) (PreH21 : (code = (RenderRangeCharacter (style) ((RangeCode (direction) (left) (right) (offset)))))) (PreH22 : (0 <= code)) (PreH23 : (code <= 127)),
  (IntArray.full output (used_2 + 1 ) ((@app Z) (((@app Z) (((@app Z) (prefix) ((RangeFillPrefix (style) (repeats) (direction) (left) (right) (offset))))) ((RepeatASCII (code) (copy))))) (((@cons Z) (code) ((@nil Z))))) )
  **  (IntArray.undef_seg output (used_2 + 1 ) 19201 )
|--
  “ (1 <= style) ”
  &&  “ (style <= 3) ”
  &&  “ (1 <= repeats) ”
  &&  “ (repeats <= 8) ”
  &&  “ (1 <= direction) ”
  &&  “ (direction <= 2) ”
  &&  “ (48 <= left) ”
  &&  “ (left < right) ”
  &&  “ (right <= 122) ”
  &&  “ (width = ((right - left ) - 1 )) ”
  &&  “ (0 <= width) ”
  &&  “ (width <= 24) ”
  &&  “ (0 <= used) ”
  &&  “ ((used + 192 ) <= 19200) ”
  &&  “ (0 <= offset) ”
  &&  “ (offset < width) ”
  &&  “ (0 <= (copy + 1 )) ”
  &&  “ ((copy + 1 ) <= repeats) ”
  &&  “ ((used_2 + 1 ) = ((used + (offset * repeats ) ) + (copy + 1 ) )) ”
  &&  “ (code = (RenderRangeCharacter (style) ((RangeCode (direction) (left) (right) (offset))))) ”
  &&  “ (0 <= code) ”
  &&  “ (code <= 127) ”
  &&  (IntArray.full output (used_2 + 1 ) ((@app Z) (((@app Z) (prefix) ((RangeFillPrefix (style) (repeats) (direction) (left) (right) (offset))))) ((RepeatASCII (code) ((copy + 1 ))))) )
  **  (IntArray.undef_seg output (used_2 + 1 ) 19201 )
) \/
(
forall (prefix: (@list Z)) (style: Z) (repeats: Z) (direction: Z) (left: Z) (right: Z) (used: Z) (width: Z) (offset: Z) (copy: Z) (used_2: Z) (code: Z)  (PreH1 : (copy < repeats)) (PreH2 : (1 <= style)) (PreH3 : (style <= 3)) (PreH4 : (1 <= repeats)) (PreH5 : (repeats <= 8)) (PreH6 : (1 <= direction)) (PreH7 : (direction <= 2)) (PreH8 : (48 <= left)) (PreH9 : (left < right)) (PreH10 : (right <= 122)) (PreH11 : (width = ((right - left ) - 1 ))) (PreH12 : (0 <= width)) (PreH13 : (width <= 24)) (PreH14 : (0 <= used)) (PreH15 : ((used + 192 ) <= 19200)) (PreH16 : (0 <= offset)) (PreH17 : (offset < width)) (PreH18 : (0 <= copy)) (PreH19 : (copy <= repeats)) (PreH20 : (used_2 = ((used + (offset * repeats ) ) + copy ))) (PreH21 : (code = (RenderRangeCharacter (style) ((RangeCode (direction) (left) (right) (offset)))))) (PreH22 : (0 <= code)) (PreH23 : (code <= 127)),
  TT && emp 
|--
  “ (((@app Z) (((@app Z) (((@app Z) (prefix) ((RangeFillPrefix (style) (repeats) (direction) (left) (right) (offset))))) ((RepeatASCII (code) (copy))))) (((@cons Z) (code) ((@nil Z))))) = ((@app Z) (((@app Z) (prefix) ((RangeFillPrefix (style) (repeats) (direction) (left) (right) (offset))))) ((RepeatASCII (code) ((copy + 1 )))))) ”
  &&  emp
).

Definition append_expanded_range_entail_wit_3_split_goal_1 :=
forall (prefix: (@list Z)) (style: Z) (repeats: Z) (direction: Z) (left: Z) (right: Z) (used: Z) (width: Z) (offset: Z) (copy: Z) (used_2: Z) (code: Z)  (PreH1 : (copy < repeats)) (PreH2 : (1 <= style)) (PreH3 : (style <= 3)) (PreH4 : (1 <= repeats)) (PreH5 : (repeats <= 8)) (PreH6 : (1 <= direction)) (PreH7 : (direction <= 2)) (PreH8 : (48 <= left)) (PreH9 : (left < right)) (PreH10 : (right <= 122)) (PreH11 : (width = ((right - left ) - 1 ))) (PreH12 : (0 <= width)) (PreH13 : (width <= 24)) (PreH14 : (0 <= used)) (PreH15 : ((used + 192 ) <= 19200)) (PreH16 : (0 <= offset)) (PreH17 : (offset < width)) (PreH18 : (0 <= copy)) (PreH19 : (copy <= repeats)) (PreH20 : (used_2 = ((used + (offset * repeats ) ) + copy ))) (PreH21 : (code = (RenderRangeCharacter (style) ((RangeCode (direction) (left) (right) (offset)))))) (PreH22 : (0 <= code)) (PreH23 : (code <= 127)),
  (((@app Z) (((@app Z) (((@app Z) (prefix) ((RangeFillPrefix (style) (repeats) (direction) (left) (right) (offset))))) ((RepeatASCII (code) (copy))))) (((@cons Z) (code) ((@nil Z))))) = ((@app Z) (((@app Z) (prefix) ((RangeFillPrefix (style) (repeats) (direction) (left) (right) (offset))))) ((RepeatASCII (code) ((copy + 1 ))))))
.

Definition append_expanded_range_entail_wit_4 :=
(
forall (prefix: (@list Z)) (style: Z) (repeats: Z) (direction: Z) (left: Z) (right: Z) (output: Z) (used: Z) (width: Z) (offset: Z) (copy: Z) (used_2: Z) (code: Z)  (PreH1 : (copy >= repeats)) (PreH2 : (1 <= style)) (PreH3 : (style <= 3)) (PreH4 : (1 <= repeats)) (PreH5 : (repeats <= 8)) (PreH6 : (1 <= direction)) (PreH7 : (direction <= 2)) (PreH8 : (48 <= left)) (PreH9 : (left < right)) (PreH10 : (right <= 122)) (PreH11 : (width = ((right - left ) - 1 ))) (PreH12 : (0 <= width)) (PreH13 : (width <= 24)) (PreH14 : (0 <= used)) (PreH15 : ((used + 192 ) <= 19200)) (PreH16 : (0 <= offset)) (PreH17 : (offset < width)) (PreH18 : (0 <= copy)) (PreH19 : (copy <= repeats)) (PreH20 : (used_2 = ((used + (offset * repeats ) ) + copy ))) (PreH21 : (code = (RenderRangeCharacter (style) ((RangeCode (direction) (left) (right) (offset)))))) (PreH22 : (0 <= code)) (PreH23 : (code <= 127)),
  (IntArray.full output used_2 ((@app Z) (((@app Z) (prefix) ((RangeFillPrefix (style) (repeats) (direction) (left) (right) (offset))))) ((RepeatASCII (code) (copy)))) )
  **  (IntArray.undef_seg output used_2 19201 )
|--
  “ (1 <= style) ”
  &&  “ (style <= 3) ”
  &&  “ (1 <= repeats) ”
  &&  “ (repeats <= 8) ”
  &&  “ (1 <= direction) ”
  &&  “ (direction <= 2) ”
  &&  “ (48 <= left) ”
  &&  “ (left < right) ”
  &&  “ (right <= 122) ”
  &&  “ (width = ((right - left ) - 1 )) ”
  &&  “ (0 <= width) ”
  &&  “ (width <= 24) ”
  &&  “ (0 <= used) ”
  &&  “ ((used + 192 ) <= 19200) ”
  &&  “ (0 <= (offset + 1 )) ”
  &&  “ ((offset + 1 ) <= width) ”
  &&  “ (used_2 = (used + ((offset + 1 ) * repeats ) )) ”
  &&  (IntArray.full output used_2 ((@app Z) (prefix) ((RangeFillPrefix (style) (repeats) (direction) (left) (right) ((offset + 1 ))))) )
  **  (IntArray.undef_seg output used_2 19201 )
) \/
(
forall (prefix: (@list Z)) (style: Z) (repeats: Z) (direction: Z) (left: Z) (right: Z) (used: Z) (width: Z) (offset: Z) (copy: Z) (used_2: Z) (code: Z)  (PreH1 : (copy >= repeats)) (PreH2 : (1 <= style)) (PreH3 : (style <= 3)) (PreH4 : (1 <= repeats)) (PreH5 : (repeats <= 8)) (PreH6 : (1 <= direction)) (PreH7 : (direction <= 2)) (PreH8 : (48 <= left)) (PreH9 : (left < right)) (PreH10 : (right <= 122)) (PreH11 : (width = ((right - left ) - 1 ))) (PreH12 : (0 <= width)) (PreH13 : (width <= 24)) (PreH14 : (0 <= used)) (PreH15 : ((used + 192 ) <= 19200)) (PreH16 : (0 <= offset)) (PreH17 : (offset < width)) (PreH18 : (0 <= copy)) (PreH19 : (copy <= repeats)) (PreH20 : (used_2 = ((used + (offset * repeats ) ) + copy ))) (PreH21 : (code = (RenderRangeCharacter (style) ((RangeCode (direction) (left) (right) (offset)))))) (PreH22 : (0 <= code)) (PreH23 : (code <= 127)),
  TT && emp 
|--
  “ (((used + (offset * repeats ) ) + copy ) = (used + ((offset + 1 ) * repeats ) )) ”
  &&  “ (((@app Z) (((@app Z) (prefix) ((RangeFillPrefix (style) (repeats) (direction) (left) (right) (offset))))) ((RepeatASCII (code) (copy)))) = ((@app Z) (prefix) ((RangeFillPrefix (style) (repeats) (direction) (left) (right) ((offset + 1 )))))) ”
  &&  emp
).

Definition append_expanded_range_entail_wit_4_split_goal_1 :=
forall (style: Z) (repeats: Z) (direction: Z) (left: Z) (right: Z) (used: Z) (width: Z) (offset: Z) (copy: Z) (used_2: Z) (code: Z)  (PreH1 : (copy >= repeats)) (PreH2 : (1 <= style)) (PreH3 : (style <= 3)) (PreH4 : (1 <= repeats)) (PreH5 : (repeats <= 8)) (PreH6 : (1 <= direction)) (PreH7 : (direction <= 2)) (PreH8 : (48 <= left)) (PreH9 : (left < right)) (PreH10 : (right <= 122)) (PreH11 : (width = ((right - left ) - 1 ))) (PreH12 : (0 <= width)) (PreH13 : (width <= 24)) (PreH14 : (0 <= used)) (PreH15 : ((used + 192 ) <= 19200)) (PreH16 : (0 <= offset)) (PreH17 : (offset < width)) (PreH18 : (0 <= copy)) (PreH19 : (copy <= repeats)) (PreH20 : (used_2 = ((used + (offset * repeats ) ) + copy ))) (PreH21 : (code = (RenderRangeCharacter (style) ((RangeCode (direction) (left) (right) (offset)))))) (PreH22 : (0 <= code)) (PreH23 : (code <= 127)),
  (((used + (offset * repeats ) ) + copy ) = (used + ((offset + 1 ) * repeats ) ))
.

Definition append_expanded_range_entail_wit_4_split_goal_2 :=
forall (prefix: (@list Z)) (style: Z) (repeats: Z) (direction: Z) (left: Z) (right: Z) (used: Z) (width: Z) (offset: Z) (copy: Z) (used_2: Z) (code: Z)  (PreH1 : (copy >= repeats)) (PreH2 : (1 <= style)) (PreH3 : (style <= 3)) (PreH4 : (1 <= repeats)) (PreH5 : (repeats <= 8)) (PreH6 : (1 <= direction)) (PreH7 : (direction <= 2)) (PreH8 : (48 <= left)) (PreH9 : (left < right)) (PreH10 : (right <= 122)) (PreH11 : (width = ((right - left ) - 1 ))) (PreH12 : (0 <= width)) (PreH13 : (width <= 24)) (PreH14 : (0 <= used)) (PreH15 : ((used + 192 ) <= 19200)) (PreH16 : (0 <= offset)) (PreH17 : (offset < width)) (PreH18 : (0 <= copy)) (PreH19 : (copy <= repeats)) (PreH20 : (used_2 = ((used + (offset * repeats ) ) + copy ))) (PreH21 : (code = (RenderRangeCharacter (style) ((RangeCode (direction) (left) (right) (offset)))))) (PreH22 : (0 <= code)) (PreH23 : (code <= 127)),
  (((@app Z) (((@app Z) (prefix) ((RangeFillPrefix (style) (repeats) (direction) (left) (right) (offset))))) ((RepeatASCII (code) (copy)))) = ((@app Z) (prefix) ((RangeFillPrefix (style) (repeats) (direction) (left) (right) ((offset + 1 ))))))
.

Definition append_expanded_range_return_wit_1 :=
(
forall (prefix: (@list Z)) (style: Z) (repeats: Z) (direction: Z) (left: Z) (right: Z) (output: Z) (used: Z) (width: Z) (offset: Z) (used_2: Z)  (PreH1 : (offset >= width)) (PreH2 : (1 <= style)) (PreH3 : (style <= 3)) (PreH4 : (1 <= repeats)) (PreH5 : (repeats <= 8)) (PreH6 : (1 <= direction)) (PreH7 : (direction <= 2)) (PreH8 : (48 <= left)) (PreH9 : (left < right)) (PreH10 : (right <= 122)) (PreH11 : (width = ((right - left ) - 1 ))) (PreH12 : (0 <= width)) (PreH13 : (width <= 24)) (PreH14 : (0 <= used)) (PreH15 : ((used + 192 ) <= 19200)) (PreH16 : (0 <= offset)) (PreH17 : (offset <= width)) (PreH18 : (used_2 = (used + (offset * repeats ) ))),
  (IntArray.full output used_2 ((@app Z) (prefix) ((RangeFillPrefix (style) (repeats) (direction) (left) (right) (offset)))) )
  **  (IntArray.undef_seg output used_2 19201 )
|--
  “ (used_2 = (used + (((right - left ) - 1 ) * repeats ) )) ”
  &&  (IntArray.full output used_2 ((@app Z) (prefix) ((RangeFillPrefix (style) (repeats) (direction) (left) (right) (((right - left ) - 1 ))))) )
  **  (IntArray.undef_seg output used_2 19201 )
) \/
(
forall (prefix: (@list Z)) (style: Z) (repeats: Z) (direction: Z) (left: Z) (right: Z) (used: Z) (width: Z) (offset: Z) (used_2: Z)  (PreH1 : (offset >= width)) (PreH2 : (1 <= style)) (PreH3 : (style <= 3)) (PreH4 : (1 <= repeats)) (PreH5 : (repeats <= 8)) (PreH6 : (1 <= direction)) (PreH7 : (direction <= 2)) (PreH8 : (48 <= left)) (PreH9 : (left < right)) (PreH10 : (right <= 122)) (PreH11 : (width = ((right - left ) - 1 ))) (PreH12 : (0 <= width)) (PreH13 : (width <= 24)) (PreH14 : (0 <= used)) (PreH15 : ((used + 192 ) <= 19200)) (PreH16 : (0 <= offset)) (PreH17 : (offset <= width)) (PreH18 : (used_2 = (used + (offset * repeats ) ))),
  TT && emp 
|--
  “ ((used + (offset * repeats ) ) = (used + (((right - left ) - 1 ) * repeats ) )) ”
  &&  “ (((@app Z) (prefix) ((RangeFillPrefix (style) (repeats) (direction) (left) (right) (offset)))) = ((@app Z) (prefix) ((RangeFillPrefix (style) (repeats) (direction) (left) (right) (((right - left ) - 1 )))))) ”
  &&  emp
).

Definition append_expanded_range_return_wit_1_split_goal_1 :=
forall (style: Z) (repeats: Z) (direction: Z) (left: Z) (right: Z) (used: Z) (width: Z) (offset: Z) (used_2: Z)  (PreH1 : (offset >= width)) (PreH2 : (1 <= style)) (PreH3 : (style <= 3)) (PreH4 : (1 <= repeats)) (PreH5 : (repeats <= 8)) (PreH6 : (1 <= direction)) (PreH7 : (direction <= 2)) (PreH8 : (48 <= left)) (PreH9 : (left < right)) (PreH10 : (right <= 122)) (PreH11 : (width = ((right - left ) - 1 ))) (PreH12 : (0 <= width)) (PreH13 : (width <= 24)) (PreH14 : (0 <= used)) (PreH15 : ((used + 192 ) <= 19200)) (PreH16 : (0 <= offset)) (PreH17 : (offset <= width)) (PreH18 : (used_2 = (used + (offset * repeats ) ))),
  ((used + (offset * repeats ) ) = (used + (((right - left ) - 1 ) * repeats ) ))
.

Definition append_expanded_range_return_wit_1_split_goal_2 :=
forall (prefix: (@list Z)) (style: Z) (repeats: Z) (direction: Z) (left: Z) (right: Z) (used: Z) (width: Z) (offset: Z) (used_2: Z)  (PreH1 : (offset >= width)) (PreH2 : (1 <= style)) (PreH3 : (style <= 3)) (PreH4 : (1 <= repeats)) (PreH5 : (repeats <= 8)) (PreH6 : (1 <= direction)) (PreH7 : (direction <= 2)) (PreH8 : (48 <= left)) (PreH9 : (left < right)) (PreH10 : (right <= 122)) (PreH11 : (width = ((right - left ) - 1 ))) (PreH12 : (0 <= width)) (PreH13 : (width <= 24)) (PreH14 : (0 <= used)) (PreH15 : ((used + 192 ) <= 19200)) (PreH16 : (0 <= offset)) (PreH17 : (offset <= width)) (PreH18 : (used_2 = (used + (offset * repeats ) ))),
  (((@app Z) (prefix) ((RangeFillPrefix (style) (repeats) (direction) (left) (right) (offset)))) = ((@app Z) (prefix) ((RangeFillPrefix (style) (repeats) (direction) (left) (right) (((right - left ) - 1 ))))))
.

Definition append_expanded_range_partial_solve_wit_1 :=
forall (prefix: (@list Z)) (style: Z) (repeats: Z) (direction: Z) (left: Z) (right: Z) (output: Z) (used: Z) (width: Z) (offset: Z) (used_2: Z)  (PreH1 : (direction = 2)) (PreH2 : (offset < width)) (PreH3 : (1 <= style)) (PreH4 : (style <= 3)) (PreH5 : (1 <= repeats)) (PreH6 : (repeats <= 8)) (PreH7 : (1 <= direction)) (PreH8 : (direction <= 2)) (PreH9 : (48 <= left)) (PreH10 : (left < right)) (PreH11 : (right <= 122)) (PreH12 : (width = ((right - left ) - 1 ))) (PreH13 : (0 <= width)) (PreH14 : (width <= 24)) (PreH15 : (0 <= used)) (PreH16 : ((used + 192 ) <= 19200)) (PreH17 : (0 <= offset)) (PreH18 : (offset <= width)) (PreH19 : (used_2 = (used + (offset * repeats ) ))),
  (IntArray.full output used_2 ((@app Z) (prefix) ((RangeFillPrefix (style) (repeats) (direction) (left) (right) (offset)))) )
  **  (IntArray.undef_seg output used_2 19201 )
|--
  “ (1 <= style) ”
  &&  “ (style <= 3) ”
  &&  “ (0 <= ((right - 1 ) - offset )) ”
  &&  “ (((right - 1 ) - offset ) <= 127) ”
  &&  “ (direction = 2) ”
  &&  “ (offset < width) ”
  &&  “ (1 <= style) ”
  &&  “ (style <= 3) ”
  &&  “ (1 <= repeats) ”
  &&  “ (repeats <= 8) ”
  &&  “ (1 <= direction) ”
  &&  “ (direction <= 2) ”
  &&  “ (48 <= left) ”
  &&  “ (left < right) ”
  &&  “ (right <= 122) ”
  &&  “ (width = ((right - left ) - 1 )) ”
  &&  “ (0 <= width) ”
  &&  “ (width <= 24) ”
  &&  “ (0 <= used) ”
  &&  “ ((used + 192 ) <= 19200) ”
  &&  “ (0 <= offset) ”
  &&  “ (offset <= width) ”
  &&  “ (used_2 = (used + (offset * repeats ) )) ”
  &&  (IntArray.full output used_2 ((@app Z) (prefix) ((RangeFillPrefix (style) (repeats) (direction) (left) (right) (offset)))) )
  **  (IntArray.undef_seg output used_2 19201 )
.

Definition append_expanded_range_partial_solve_wit_2 :=
forall (prefix: (@list Z)) (style: Z) (repeats: Z) (direction: Z) (left: Z) (right: Z) (output: Z) (used: Z) (width: Z) (offset: Z) (used_2: Z)  (PreH1 : (direction <> 2)) (PreH2 : (offset < width)) (PreH3 : (1 <= style)) (PreH4 : (style <= 3)) (PreH5 : (1 <= repeats)) (PreH6 : (repeats <= 8)) (PreH7 : (1 <= direction)) (PreH8 : (direction <= 2)) (PreH9 : (48 <= left)) (PreH10 : (left < right)) (PreH11 : (right <= 122)) (PreH12 : (width = ((right - left ) - 1 ))) (PreH13 : (0 <= width)) (PreH14 : (width <= 24)) (PreH15 : (0 <= used)) (PreH16 : ((used + 192 ) <= 19200)) (PreH17 : (0 <= offset)) (PreH18 : (offset <= width)) (PreH19 : (used_2 = (used + (offset * repeats ) ))),
  (IntArray.full output used_2 ((@app Z) (prefix) ((RangeFillPrefix (style) (repeats) (direction) (left) (right) (offset)))) )
  **  (IntArray.undef_seg output used_2 19201 )
|--
  “ (1 <= style) ”
  &&  “ (style <= 3) ”
  &&  “ (0 <= ((left + 1 ) + offset )) ”
  &&  “ (((left + 1 ) + offset ) <= 127) ”
  &&  “ (direction <> 2) ”
  &&  “ (offset < width) ”
  &&  “ (1 <= style) ”
  &&  “ (style <= 3) ”
  &&  “ (1 <= repeats) ”
  &&  “ (repeats <= 8) ”
  &&  “ (1 <= direction) ”
  &&  “ (direction <= 2) ”
  &&  “ (48 <= left) ”
  &&  “ (left < right) ”
  &&  “ (right <= 122) ”
  &&  “ (width = ((right - left ) - 1 )) ”
  &&  “ (0 <= width) ”
  &&  “ (width <= 24) ”
  &&  “ (0 <= used) ”
  &&  “ ((used + 192 ) <= 19200) ”
  &&  “ (0 <= offset) ”
  &&  “ (offset <= width) ”
  &&  “ (used_2 = (used + (offset * repeats ) )) ”
  &&  (IntArray.full output used_2 ((@app Z) (prefix) ((RangeFillPrefix (style) (repeats) (direction) (left) (right) (offset)))) )
  **  (IntArray.undef_seg output used_2 19201 )
.

Definition append_expanded_range_partial_solve_wit_3 :=
forall (prefix: (@list Z)) (style: Z) (repeats: Z) (direction: Z) (left: Z) (right: Z) (output: Z) (used: Z) (width: Z) (offset: Z) (copy: Z) (used_2: Z) (code: Z)  (PreH1 : (copy < repeats)) (PreH2 : (1 <= style)) (PreH3 : (style <= 3)) (PreH4 : (1 <= repeats)) (PreH5 : (repeats <= 8)) (PreH6 : (1 <= direction)) (PreH7 : (direction <= 2)) (PreH8 : (48 <= left)) (PreH9 : (left < right)) (PreH10 : (right <= 122)) (PreH11 : (width = ((right - left ) - 1 ))) (PreH12 : (0 <= width)) (PreH13 : (width <= 24)) (PreH14 : (0 <= used)) (PreH15 : ((used + 192 ) <= 19200)) (PreH16 : (0 <= offset)) (PreH17 : (offset < width)) (PreH18 : (0 <= copy)) (PreH19 : (copy <= repeats)) (PreH20 : (used_2 = ((used + (offset * repeats ) ) + copy ))) (PreH21 : (code = (RenderRangeCharacter (style) ((RangeCode (direction) (left) (right) (offset)))))) (PreH22 : (0 <= code)) (PreH23 : (code <= 127)),
  (IntArray.full output used_2 ((@app Z) (((@app Z) (prefix) ((RangeFillPrefix (style) (repeats) (direction) (left) (right) (offset))))) ((RepeatASCII (code) (copy)))) )
  **  (IntArray.undef_seg output used_2 19201 )
|--
  “ (copy < repeats) ”
  &&  “ (1 <= style) ”
  &&  “ (style <= 3) ”
  &&  “ (1 <= repeats) ”
  &&  “ (repeats <= 8) ”
  &&  “ (1 <= direction) ”
  &&  “ (direction <= 2) ”
  &&  “ (48 <= left) ”
  &&  “ (left < right) ”
  &&  “ (right <= 122) ”
  &&  “ (width = ((right - left ) - 1 )) ”
  &&  “ (0 <= width) ”
  &&  “ (width <= 24) ”
  &&  “ (0 <= used) ”
  &&  “ ((used + 192 ) <= 19200) ”
  &&  “ (0 <= offset) ”
  &&  “ (offset < width) ”
  &&  “ (0 <= copy) ”
  &&  “ (copy <= repeats) ”
  &&  “ (used_2 = ((used + (offset * repeats ) ) + copy )) ”
  &&  “ (code = (RenderRangeCharacter (style) ((RangeCode (direction) (left) (right) (offset))))) ”
  &&  “ (0 <= code) ”
  &&  “ (code <= 127) ”
  &&  (((output + (used_2 * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg output (used_2 + 1 ) 19201 )
  **  (IntArray.full output used_2 ((@app Z) (((@app Z) (prefix) ((RangeFillPrefix (style) (repeats) (direction) (left) (right) (offset))))) ((RepeatASCII (code) (copy)))) )
.

(*----- Function expand_abbreviated_string -----*)

Definition expand_abbreviated_string_safety_wit_1 :=
forall (source: (@list Z)) (style: Z) (repeats: Z) (direction: Z) (input: Z) (length: Z) (output: Z)  (PreH1 : (1 <= style)) (PreH2 : (style <= 3)) (PreH3 : (1 <= repeats)) (PreH4 : (repeats <= 8)) (PreH5 : (1 <= direction)) (PreH6 : (direction <= 2)) (PreH7 : (0 <= length)) (PreH8 : (length <= 100)) (PreH9 : ((@Forall Z) InputASCII ((@sublist Z) (0) (length) (source)) )),
  ((( &( "used" ) )) # Int  |->_)
  **  ((( &( "style" ) )) # Int  |-> style)
  **  ((( &( "repeats" ) )) # Int  |-> repeats)
  **  ((( &( "direction" ) )) # Int  |-> direction)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  (IntArray.full input 100 source )
  **  (IntArray.undef_seg output 0 19201 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition expand_abbreviated_string_safety_wit_2 :=
forall (source: (@list Z)) (style: Z) (repeats: Z) (direction: Z) (input: Z) (length: Z) (output: Z)  (PreH1 : (1 <= style)) (PreH2 : (style <= 3)) (PreH3 : (1 <= repeats)) (PreH4 : (repeats <= 8)) (PreH5 : (1 <= direction)) (PreH6 : (direction <= 2)) (PreH7 : (0 <= length)) (PreH8 : (length <= 100)) (PreH9 : ((@Forall Z) InputASCII ((@sublist Z) (0) (length) (source)) )),
  ((( &( "index" ) )) # Int  |->_)
  **  ((( &( "used" ) )) # Int  |-> 0)
  **  ((( &( "style" ) )) # Int  |-> style)
  **  ((( &( "repeats" ) )) # Int  |-> repeats)
  **  ((( &( "direction" ) )) # Int  |-> direction)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  (IntArray.full input 100 source )
  **  (IntArray.undef_seg output 0 19201 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition expand_abbreviated_string_safety_wit_3 :=
forall (source: (@list Z)) (style: Z) (repeats: Z) (direction: Z) (input: Z) (length: Z) (output: Z) (index: Z) (used: Z)  (PreH1 : (index < length)) (PreH2 : (1 <= style)) (PreH3 : (style <= 3)) (PreH4 : (1 <= repeats)) (PreH5 : (repeats <= 8)) (PreH6 : (1 <= direction)) (PreH7 : (direction <= 2)) (PreH8 : (0 <= length)) (PreH9 : (length <= 100)) (PreH10 : (0 <= index)) (PreH11 : (index <= length)) (PreH12 : (0 <= used)) (PreH13 : (used <= (192 * index ))),
  (IntArray.full input 100 source )
  **  ((( &( "code" ) )) # Int  |-> (Znth index source 0))
  **  ((( &( "style" ) )) # Int  |-> style)
  **  ((( &( "repeats" ) )) # Int  |-> repeats)
  **  ((( &( "direction" ) )) # Int  |-> direction)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "used" ) )) # Int  |-> used)
  **  (IntArray.full output used (ExpansionPrefix (style) (repeats) (direction) (source) (length) (index)) )
  **  (IntArray.undef_seg output used 19201 )
|--
  “ (45 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 45) ”
.

Definition expand_abbreviated_string_safety_wit_4 :=
forall (source: (@list Z)) (style: Z) (repeats: Z) (direction: Z) (input: Z) (length: Z) (output: Z) (index: Z) (used: Z)  (PreH1 : ((Znth index source 0) = 45)) (PreH2 : (index < length)) (PreH3 : (1 <= style)) (PreH4 : (style <= 3)) (PreH5 : (1 <= repeats)) (PreH6 : (repeats <= 8)) (PreH7 : (1 <= direction)) (PreH8 : (direction <= 2)) (PreH9 : (0 <= length)) (PreH10 : (length <= 100)) (PreH11 : (0 <= index)) (PreH12 : (index <= length)) (PreH13 : (0 <= used)) (PreH14 : (used <= (192 * index ))),
  (IntArray.full input 100 source )
  **  ((( &( "code" ) )) # Int  |-> (Znth index source 0))
  **  ((( &( "style" ) )) # Int  |-> style)
  **  ((( &( "repeats" ) )) # Int  |-> repeats)
  **  ((( &( "direction" ) )) # Int  |-> direction)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "used" ) )) # Int  |-> used)
  **  (IntArray.full output used (ExpansionPrefix (style) (repeats) (direction) (source) (length) (index)) )
  **  (IntArray.undef_seg output used 19201 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition expand_abbreviated_string_safety_wit_5 :=
forall (source: (@list Z)) (style: Z) (repeats: Z) (direction: Z) (input: Z) (length: Z) (output: Z) (index: Z) (used: Z)  (PreH1 : (0 < index)) (PreH2 : ((Znth index source 0) = 45)) (PreH3 : (index < length)) (PreH4 : (1 <= style)) (PreH5 : (style <= 3)) (PreH6 : (1 <= repeats)) (PreH7 : (repeats <= 8)) (PreH8 : (1 <= direction)) (PreH9 : (direction <= 2)) (PreH10 : (0 <= length)) (PreH11 : (length <= 100)) (PreH12 : (0 <= index)) (PreH13 : (index <= length)) (PreH14 : (0 <= used)) (PreH15 : (used <= (192 * index ))),
  (IntArray.full input 100 source )
  **  ((( &( "code" ) )) # Int  |-> (Znth index source 0))
  **  ((( &( "style" ) )) # Int  |-> style)
  **  ((( &( "repeats" ) )) # Int  |-> repeats)
  **  ((( &( "direction" ) )) # Int  |-> direction)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "used" ) )) # Int  |-> used)
  **  (IntArray.full output used (ExpansionPrefix (style) (repeats) (direction) (source) (length) (index)) )
  **  (IntArray.undef_seg output used 19201 )
|--
  “ ((index + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (index + 1 )) ”
.

Definition expand_abbreviated_string_safety_wit_6 :=
forall (source: (@list Z)) (style: Z) (repeats: Z) (direction: Z) (input: Z) (length: Z) (output: Z) (index: Z) (used: Z)  (PreH1 : (0 < index)) (PreH2 : ((Znth index source 0) = 45)) (PreH3 : (index < length)) (PreH4 : (1 <= style)) (PreH5 : (style <= 3)) (PreH6 : (1 <= repeats)) (PreH7 : (repeats <= 8)) (PreH8 : (1 <= direction)) (PreH9 : (direction <= 2)) (PreH10 : (0 <= length)) (PreH11 : (length <= 100)) (PreH12 : (0 <= index)) (PreH13 : (index <= length)) (PreH14 : (0 <= used)) (PreH15 : (used <= (192 * index ))),
  (IntArray.full input 100 source )
  **  ((( &( "code" ) )) # Int  |-> (Znth index source 0))
  **  ((( &( "style" ) )) # Int  |-> style)
  **  ((( &( "repeats" ) )) # Int  |-> repeats)
  **  ((( &( "direction" ) )) # Int  |-> direction)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "used" ) )) # Int  |-> used)
  **  (IntArray.full output used (ExpansionPrefix (style) (repeats) (direction) (source) (length) (index)) )
  **  (IntArray.undef_seg output used 19201 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition expand_abbreviated_string_safety_wit_7 :=
forall (source: (@list Z)) (style: Z) (repeats: Z) (direction: Z) (input: Z) (length: Z) (output: Z) (index: Z) (used: Z)  (PreH1 : ((index + 1 ) < length)) (PreH2 : (0 < index)) (PreH3 : ((Znth index source 0) = 45)) (PreH4 : (index < length)) (PreH5 : (1 <= style)) (PreH6 : (style <= 3)) (PreH7 : (1 <= repeats)) (PreH8 : (repeats <= 8)) (PreH9 : (1 <= direction)) (PreH10 : (direction <= 2)) (PreH11 : (0 <= length)) (PreH12 : (length <= 100)) (PreH13 : (0 <= index)) (PreH14 : (index <= length)) (PreH15 : (0 <= used)) (PreH16 : (used <= (192 * index ))),
  ((( &( "left" ) )) # Int  |->_)
  **  (IntArray.full input 100 source )
  **  ((( &( "code" ) )) # Int  |-> (Znth index source 0))
  **  ((( &( "style" ) )) # Int  |-> style)
  **  ((( &( "repeats" ) )) # Int  |-> repeats)
  **  ((( &( "direction" ) )) # Int  |-> direction)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "used" ) )) # Int  |-> used)
  **  (IntArray.full output used (ExpansionPrefix (style) (repeats) (direction) (source) (length) (index)) )
  **  (IntArray.undef_seg output used 19201 )
|--
  “ ((index - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (index - 1 )) ”
.

Definition expand_abbreviated_string_safety_wit_8 :=
forall (source: (@list Z)) (style: Z) (repeats: Z) (direction: Z) (input: Z) (length: Z) (output: Z) (index: Z) (used: Z)  (PreH1 : ((index + 1 ) < length)) (PreH2 : (0 < index)) (PreH3 : ((Znth index source 0) = 45)) (PreH4 : (index < length)) (PreH5 : (1 <= style)) (PreH6 : (style <= 3)) (PreH7 : (1 <= repeats)) (PreH8 : (repeats <= 8)) (PreH9 : (1 <= direction)) (PreH10 : (direction <= 2)) (PreH11 : (0 <= length)) (PreH12 : (length <= 100)) (PreH13 : (0 <= index)) (PreH14 : (index <= length)) (PreH15 : (0 <= used)) (PreH16 : (used <= (192 * index ))),
  ((( &( "left" ) )) # Int  |->_)
  **  (IntArray.full input 100 source )
  **  ((( &( "code" ) )) # Int  |-> (Znth index source 0))
  **  ((( &( "style" ) )) # Int  |-> style)
  **  ((( &( "repeats" ) )) # Int  |-> repeats)
  **  ((( &( "direction" ) )) # Int  |-> direction)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "used" ) )) # Int  |-> used)
  **  (IntArray.full output used (ExpansionPrefix (style) (repeats) (direction) (source) (length) (index)) )
  **  (IntArray.undef_seg output used 19201 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition expand_abbreviated_string_safety_wit_9 :=
forall (source: (@list Z)) (style: Z) (repeats: Z) (direction: Z) (input: Z) (length: Z) (output: Z) (index: Z) (used: Z)  (PreH1 : ((index + 1 ) < length)) (PreH2 : (0 < index)) (PreH3 : ((Znth index source 0) = 45)) (PreH4 : (index < length)) (PreH5 : (1 <= style)) (PreH6 : (style <= 3)) (PreH7 : (1 <= repeats)) (PreH8 : (repeats <= 8)) (PreH9 : (1 <= direction)) (PreH10 : (direction <= 2)) (PreH11 : (0 <= length)) (PreH12 : (length <= 100)) (PreH13 : (0 <= index)) (PreH14 : (index <= length)) (PreH15 : (0 <= used)) (PreH16 : (used <= (192 * index ))),
  ((( &( "right" ) )) # Int  |->_)
  **  (IntArray.full input 100 source )
  **  ((( &( "left" ) )) # Int  |-> (Znth (index - 1 ) source 0))
  **  ((( &( "code" ) )) # Int  |-> (Znth index source 0))
  **  ((( &( "style" ) )) # Int  |-> style)
  **  ((( &( "repeats" ) )) # Int  |-> repeats)
  **  ((( &( "direction" ) )) # Int  |-> direction)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "used" ) )) # Int  |-> used)
  **  (IntArray.full output used (ExpansionPrefix (style) (repeats) (direction) (source) (length) (index)) )
  **  (IntArray.undef_seg output used 19201 )
|--
  “ ((index + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (index + 1 )) ”
.

Definition expand_abbreviated_string_safety_wit_10 :=
forall (source: (@list Z)) (style: Z) (repeats: Z) (direction: Z) (input: Z) (length: Z) (output: Z) (index: Z) (used: Z)  (PreH1 : ((index + 1 ) < length)) (PreH2 : (0 < index)) (PreH3 : ((Znth index source 0) = 45)) (PreH4 : (index < length)) (PreH5 : (1 <= style)) (PreH6 : (style <= 3)) (PreH7 : (1 <= repeats)) (PreH8 : (repeats <= 8)) (PreH9 : (1 <= direction)) (PreH10 : (direction <= 2)) (PreH11 : (0 <= length)) (PreH12 : (length <= 100)) (PreH13 : (0 <= index)) (PreH14 : (index <= length)) (PreH15 : (0 <= used)) (PreH16 : (used <= (192 * index ))),
  ((( &( "right" ) )) # Int  |->_)
  **  (IntArray.full input 100 source )
  **  ((( &( "left" ) )) # Int  |-> (Znth (index - 1 ) source 0))
  **  ((( &( "code" ) )) # Int  |-> (Znth index source 0))
  **  ((( &( "style" ) )) # Int  |-> style)
  **  ((( &( "repeats" ) )) # Int  |-> repeats)
  **  ((( &( "direction" ) )) # Int  |-> direction)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "used" ) )) # Int  |-> used)
  **  (IntArray.full output used (ExpansionPrefix (style) (repeats) (direction) (source) (length) (index)) )
  **  (IntArray.undef_seg output used 19201 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition expand_abbreviated_string_safety_wit_11 :=
forall (source: (@list Z)) (style: Z) (repeats: Z) (direction: Z) (input: Z) (length: Z) (output: Z) (index: Z) (used: Z) (retval: Z)  (PreH1 : (retval = 1)) (PreH2 : (RangeExpandable (Znth (index - 1 ) source 0) (Znth (index + 1 ) source 0) )) (PreH3 : (48 <= (Znth (index - 1 ) source 0))) (PreH4 : ((Znth (index - 1 ) source 0) < (Znth (index + 1 ) source 0))) (PreH5 : ((Znth (index + 1 ) source 0) <= 122)) (PreH6 : (((Znth (index + 1 ) source 0) - (Znth (index - 1 ) source 0) ) <= 25)) (PreH7 : ((index + 1 ) < length)) (PreH8 : (0 < index)) (PreH9 : ((Znth index source 0) = 45)) (PreH10 : (index < length)) (PreH11 : (1 <= style)) (PreH12 : (style <= 3)) (PreH13 : (1 <= repeats)) (PreH14 : (repeats <= 8)) (PreH15 : (1 <= direction)) (PreH16 : (direction <= 2)) (PreH17 : (0 <= length)) (PreH18 : (length <= 100)) (PreH19 : (0 <= index)) (PreH20 : (index <= length)) (PreH21 : (0 <= used)) (PreH22 : (used <= (192 * index ))) (PreH23 : (retval = 0)),
  (IntArray.full input 100 source )
  **  ((( &( "right" ) )) # Int  |-> (Znth (index + 1 ) source 0))
  **  ((( &( "left" ) )) # Int  |-> (Znth (index - 1 ) source 0))
  **  ((( &( "code" ) )) # Int  |-> (Znth index source 0))
  **  ((( &( "style" ) )) # Int  |-> style)
  **  ((( &( "repeats" ) )) # Int  |-> repeats)
  **  ((( &( "direction" ) )) # Int  |-> direction)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "used" ) )) # Int  |-> used)
  **  (IntArray.full output used (ExpansionPrefix (style) (repeats) (direction) (source) (length) (index)) )
  **  (IntArray.undef_seg output used 19201 )
|--
  “ False ”
.

Definition expand_abbreviated_string_safety_wit_12 :=
forall (source: (@list Z)) (style: Z) (repeats: Z) (direction: Z) (input: Z) (length: Z) (output: Z) (index: Z) (used: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : ~((RangeExpandable (Znth (index - 1 ) source 0) (Znth (index + 1 ) source 0) ))) (PreH3 : ((index + 1 ) < length)) (PreH4 : (0 < index)) (PreH5 : ((Znth index source 0) = 45)) (PreH6 : (index < length)) (PreH7 : (1 <= style)) (PreH8 : (style <= 3)) (PreH9 : (1 <= repeats)) (PreH10 : (repeats <= 8)) (PreH11 : (1 <= direction)) (PreH12 : (direction <= 2)) (PreH13 : (0 <= length)) (PreH14 : (length <= 100)) (PreH15 : (0 <= index)) (PreH16 : (index <= length)) (PreH17 : (0 <= used)) (PreH18 : (used <= (192 * index ))) (PreH19 : (retval <> 0)),
  (IntArray.full input 100 source )
  **  ((( &( "right" ) )) # Int  |-> (Znth (index + 1 ) source 0))
  **  ((( &( "left" ) )) # Int  |-> (Znth (index - 1 ) source 0))
  **  ((( &( "code" ) )) # Int  |-> (Znth index source 0))
  **  ((( &( "style" ) )) # Int  |-> style)
  **  ((( &( "repeats" ) )) # Int  |-> repeats)
  **  ((( &( "direction" ) )) # Int  |-> direction)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "used" ) )) # Int  |-> used)
  **  (IntArray.full output used (ExpansionPrefix (style) (repeats) (direction) (source) (length) (index)) )
  **  (IntArray.undef_seg output used 19201 )
|--
  “ False ”
.

Definition expand_abbreviated_string_safety_wit_13 :=
forall (source: (@list Z)) (style: Z) (repeats: Z) (direction: Z) (input: Z) (length: Z) (output: Z) (index: Z) (used: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : ~((RangeExpandable (Znth (index - 1 ) source 0) (Znth (index + 1 ) source 0) ))) (PreH3 : ((index + 1 ) < length)) (PreH4 : (0 < index)) (PreH5 : ((Znth index source 0) = 45)) (PreH6 : (index < length)) (PreH7 : (1 <= style)) (PreH8 : (style <= 3)) (PreH9 : (1 <= repeats)) (PreH10 : (repeats <= 8)) (PreH11 : (1 <= direction)) (PreH12 : (direction <= 2)) (PreH13 : (0 <= length)) (PreH14 : (length <= 100)) (PreH15 : (0 <= index)) (PreH16 : (index <= length)) (PreH17 : (0 <= used)) (PreH18 : (used <= (192 * index ))) (PreH19 : (retval = 0)),
  (IntArray.full output (used + 1 ) ((@app Z) ((ExpansionPrefix (style) (repeats) (direction) (source) (length) (index))) (((@cons Z) ((Znth index source 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg output (used + 1 ) 19201 )
  **  (IntArray.full input 100 source )
  **  ((( &( "code" ) )) # Int  |-> (Znth index source 0))
  **  ((( &( "style" ) )) # Int  |-> style)
  **  ((( &( "repeats" ) )) # Int  |-> repeats)
  **  ((( &( "direction" ) )) # Int  |-> direction)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "used" ) )) # Int  |-> used)
|--
  “ ((used + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (used + 1 )) ”
.

Definition expand_abbreviated_string_safety_wit_14 :=
forall (source: (@list Z)) (style: Z) (repeats: Z) (direction: Z) (input: Z) (length: Z) (output: Z) (index: Z) (used: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : ~((RangeExpandable (Znth (index - 1 ) source 0) (Znth (index + 1 ) source 0) ))) (PreH3 : ((index + 1 ) < length)) (PreH4 : (0 < index)) (PreH5 : ((Znth index source 0) = 45)) (PreH6 : (index < length)) (PreH7 : (1 <= style)) (PreH8 : (style <= 3)) (PreH9 : (1 <= repeats)) (PreH10 : (repeats <= 8)) (PreH11 : (1 <= direction)) (PreH12 : (direction <= 2)) (PreH13 : (0 <= length)) (PreH14 : (length <= 100)) (PreH15 : (0 <= index)) (PreH16 : (index <= length)) (PreH17 : (0 <= used)) (PreH18 : (used <= (192 * index ))) (PreH19 : (retval = 0)),
  (IntArray.full output (used + 1 ) ((@app Z) ((ExpansionPrefix (style) (repeats) (direction) (source) (length) (index))) (((@cons Z) ((Znth index source 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg output (used + 1 ) 19201 )
  **  (IntArray.full input 100 source )
  **  ((( &( "code" ) )) # Int  |-> (Znth index source 0))
  **  ((( &( "style" ) )) # Int  |-> style)
  **  ((( &( "repeats" ) )) # Int  |-> repeats)
  **  ((( &( "direction" ) )) # Int  |-> direction)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "used" ) )) # Int  |-> used)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition expand_abbreviated_string_safety_wit_15 :=
forall (source: (@list Z)) (style: Z) (repeats: Z) (direction: Z) (input: Z) (length: Z) (output: Z) (index: Z) (used: Z)  (PreH1 : (0 >= index)) (PreH2 : ((Znth index source 0) = 45)) (PreH3 : (index < length)) (PreH4 : (1 <= style)) (PreH5 : (style <= 3)) (PreH6 : (1 <= repeats)) (PreH7 : (repeats <= 8)) (PreH8 : (1 <= direction)) (PreH9 : (direction <= 2)) (PreH10 : (0 <= length)) (PreH11 : (length <= 100)) (PreH12 : (0 <= index)) (PreH13 : (index <= length)) (PreH14 : (0 <= used)) (PreH15 : (used <= (192 * index ))),
  (IntArray.full output (used + 1 ) ((@app Z) ((ExpansionPrefix (style) (repeats) (direction) (source) (length) (index))) (((@cons Z) ((Znth index source 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg output (used + 1 ) 19201 )
  **  (IntArray.full input 100 source )
  **  ((( &( "code" ) )) # Int  |-> (Znth index source 0))
  **  ((( &( "style" ) )) # Int  |-> style)
  **  ((( &( "repeats" ) )) # Int  |-> repeats)
  **  ((( &( "direction" ) )) # Int  |-> direction)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "used" ) )) # Int  |-> used)
|--
  “ ((used + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (used + 1 )) ”
.

Definition expand_abbreviated_string_safety_wit_16 :=
forall (source: (@list Z)) (style: Z) (repeats: Z) (direction: Z) (input: Z) (length: Z) (output: Z) (index: Z) (used: Z)  (PreH1 : (0 >= index)) (PreH2 : ((Znth index source 0) = 45)) (PreH3 : (index < length)) (PreH4 : (1 <= style)) (PreH5 : (style <= 3)) (PreH6 : (1 <= repeats)) (PreH7 : (repeats <= 8)) (PreH8 : (1 <= direction)) (PreH9 : (direction <= 2)) (PreH10 : (0 <= length)) (PreH11 : (length <= 100)) (PreH12 : (0 <= index)) (PreH13 : (index <= length)) (PreH14 : (0 <= used)) (PreH15 : (used <= (192 * index ))),
  (IntArray.full output (used + 1 ) ((@app Z) ((ExpansionPrefix (style) (repeats) (direction) (source) (length) (index))) (((@cons Z) ((Znth index source 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg output (used + 1 ) 19201 )
  **  (IntArray.full input 100 source )
  **  ((( &( "code" ) )) # Int  |-> (Znth index source 0))
  **  ((( &( "style" ) )) # Int  |-> style)
  **  ((( &( "repeats" ) )) # Int  |-> repeats)
  **  ((( &( "direction" ) )) # Int  |-> direction)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "used" ) )) # Int  |-> used)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition expand_abbreviated_string_safety_wit_17 :=
forall (source: (@list Z)) (style: Z) (repeats: Z) (direction: Z) (input: Z) (length: Z) (output: Z) (index: Z) (used: Z)  (PreH1 : ((Znth index source 0) <> 45)) (PreH2 : (index < length)) (PreH3 : (1 <= style)) (PreH4 : (style <= 3)) (PreH5 : (1 <= repeats)) (PreH6 : (repeats <= 8)) (PreH7 : (1 <= direction)) (PreH8 : (direction <= 2)) (PreH9 : (0 <= length)) (PreH10 : (length <= 100)) (PreH11 : (0 <= index)) (PreH12 : (index <= length)) (PreH13 : (0 <= used)) (PreH14 : (used <= (192 * index ))),
  (IntArray.full output (used + 1 ) ((@app Z) ((ExpansionPrefix (style) (repeats) (direction) (source) (length) (index))) (((@cons Z) ((Znth index source 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg output (used + 1 ) 19201 )
  **  (IntArray.full input 100 source )
  **  ((( &( "code" ) )) # Int  |-> (Znth index source 0))
  **  ((( &( "style" ) )) # Int  |-> style)
  **  ((( &( "repeats" ) )) # Int  |-> repeats)
  **  ((( &( "direction" ) )) # Int  |-> direction)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "used" ) )) # Int  |-> used)
|--
  “ ((used + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (used + 1 )) ”
.

Definition expand_abbreviated_string_safety_wit_18 :=
forall (source: (@list Z)) (style: Z) (repeats: Z) (direction: Z) (input: Z) (length: Z) (output: Z) (index: Z) (used: Z)  (PreH1 : ((Znth index source 0) <> 45)) (PreH2 : (index < length)) (PreH3 : (1 <= style)) (PreH4 : (style <= 3)) (PreH5 : (1 <= repeats)) (PreH6 : (repeats <= 8)) (PreH7 : (1 <= direction)) (PreH8 : (direction <= 2)) (PreH9 : (0 <= length)) (PreH10 : (length <= 100)) (PreH11 : (0 <= index)) (PreH12 : (index <= length)) (PreH13 : (0 <= used)) (PreH14 : (used <= (192 * index ))),
  (IntArray.full output (used + 1 ) ((@app Z) ((ExpansionPrefix (style) (repeats) (direction) (source) (length) (index))) (((@cons Z) ((Znth index source 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg output (used + 1 ) 19201 )
  **  (IntArray.full input 100 source )
  **  ((( &( "code" ) )) # Int  |-> (Znth index source 0))
  **  ((( &( "style" ) )) # Int  |-> style)
  **  ((( &( "repeats" ) )) # Int  |-> repeats)
  **  ((( &( "direction" ) )) # Int  |-> direction)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "used" ) )) # Int  |-> used)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition expand_abbreviated_string_safety_wit_19 :=
forall (source: (@list Z)) (style: Z) (repeats: Z) (direction: Z) (input: Z) (length: Z) (output: Z) (index: Z) (used: Z)  (PreH1 : ((index + 1 ) >= length)) (PreH2 : (0 < index)) (PreH3 : ((Znth index source 0) = 45)) (PreH4 : (index < length)) (PreH5 : (1 <= style)) (PreH6 : (style <= 3)) (PreH7 : (1 <= repeats)) (PreH8 : (repeats <= 8)) (PreH9 : (1 <= direction)) (PreH10 : (direction <= 2)) (PreH11 : (0 <= length)) (PreH12 : (length <= 100)) (PreH13 : (0 <= index)) (PreH14 : (index <= length)) (PreH15 : (0 <= used)) (PreH16 : (used <= (192 * index ))),
  (IntArray.full output (used + 1 ) ((@app Z) ((ExpansionPrefix (style) (repeats) (direction) (source) (length) (index))) (((@cons Z) ((Znth index source 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg output (used + 1 ) 19201 )
  **  (IntArray.full input 100 source )
  **  ((( &( "code" ) )) # Int  |-> (Znth index source 0))
  **  ((( &( "style" ) )) # Int  |-> style)
  **  ((( &( "repeats" ) )) # Int  |-> repeats)
  **  ((( &( "direction" ) )) # Int  |-> direction)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "used" ) )) # Int  |-> used)
|--
  “ ((used + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (used + 1 )) ”
.

Definition expand_abbreviated_string_safety_wit_20 :=
forall (source: (@list Z)) (style: Z) (repeats: Z) (direction: Z) (input: Z) (length: Z) (output: Z) (index: Z) (used: Z)  (PreH1 : ((index + 1 ) >= length)) (PreH2 : (0 < index)) (PreH3 : ((Znth index source 0) = 45)) (PreH4 : (index < length)) (PreH5 : (1 <= style)) (PreH6 : (style <= 3)) (PreH7 : (1 <= repeats)) (PreH8 : (repeats <= 8)) (PreH9 : (1 <= direction)) (PreH10 : (direction <= 2)) (PreH11 : (0 <= length)) (PreH12 : (length <= 100)) (PreH13 : (0 <= index)) (PreH14 : (index <= length)) (PreH15 : (0 <= used)) (PreH16 : (used <= (192 * index ))),
  (IntArray.full output (used + 1 ) ((@app Z) ((ExpansionPrefix (style) (repeats) (direction) (source) (length) (index))) (((@cons Z) ((Znth index source 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg output (used + 1 ) 19201 )
  **  (IntArray.full input 100 source )
  **  ((( &( "code" ) )) # Int  |-> (Znth index source 0))
  **  ((( &( "style" ) )) # Int  |-> style)
  **  ((( &( "repeats" ) )) # Int  |-> repeats)
  **  ((( &( "direction" ) )) # Int  |-> direction)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "used" ) )) # Int  |-> used)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition expand_abbreviated_string_safety_wit_21 :=
forall (source: (@list Z)) (style: Z) (repeats: Z) (direction: Z) (input: Z) (length: Z) (output: Z) (index: Z) (used: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : ~((RangeExpandable (Znth (index - 1 ) source 0) (Znth (index + 1 ) source 0) ))) (PreH3 : ((index + 1 ) < length)) (PreH4 : (0 < index)) (PreH5 : ((Znth index source 0) = 45)) (PreH6 : (index < length)) (PreH7 : (1 <= style)) (PreH8 : (style <= 3)) (PreH9 : (1 <= repeats)) (PreH10 : (repeats <= 8)) (PreH11 : (1 <= direction)) (PreH12 : (direction <= 2)) (PreH13 : (0 <= length)) (PreH14 : (length <= 100)) (PreH15 : (0 <= index)) (PreH16 : (index <= length)) (PreH17 : (0 <= used)) (PreH18 : (used <= (192 * index ))) (PreH19 : (retval = 0)),
  (IntArray.full output (used + 1 ) ((@app Z) ((ExpansionPrefix (style) (repeats) (direction) (source) (length) (index))) (((@cons Z) ((Znth index source 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg output (used + 1 ) 19201 )
  **  (IntArray.full input 100 source )
  **  ((( &( "style" ) )) # Int  |-> style)
  **  ((( &( "repeats" ) )) # Int  |-> repeats)
  **  ((( &( "direction" ) )) # Int  |-> direction)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "used" ) )) # Int  |-> (used + 1 ))
|--
  “ ((index + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (index + 1 )) ”
.

Definition expand_abbreviated_string_safety_wit_22 :=
forall (source: (@list Z)) (style: Z) (repeats: Z) (direction: Z) (input: Z) (length: Z) (output: Z) (index: Z) (used: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : ~((RangeExpandable (Znth (index - 1 ) source 0) (Znth (index + 1 ) source 0) ))) (PreH3 : ((index + 1 ) < length)) (PreH4 : (0 < index)) (PreH5 : ((Znth index source 0) = 45)) (PreH6 : (index < length)) (PreH7 : (1 <= style)) (PreH8 : (style <= 3)) (PreH9 : (1 <= repeats)) (PreH10 : (repeats <= 8)) (PreH11 : (1 <= direction)) (PreH12 : (direction <= 2)) (PreH13 : (0 <= length)) (PreH14 : (length <= 100)) (PreH15 : (0 <= index)) (PreH16 : (index <= length)) (PreH17 : (0 <= used)) (PreH18 : (used <= (192 * index ))) (PreH19 : (retval = 0)),
  (IntArray.full output (used + 1 ) ((@app Z) ((ExpansionPrefix (style) (repeats) (direction) (source) (length) (index))) (((@cons Z) ((Znth index source 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg output (used + 1 ) 19201 )
  **  (IntArray.full input 100 source )
  **  ((( &( "style" ) )) # Int  |-> style)
  **  ((( &( "repeats" ) )) # Int  |-> repeats)
  **  ((( &( "direction" ) )) # Int  |-> direction)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "used" ) )) # Int  |-> (used + 1 ))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition expand_abbreviated_string_safety_wit_23 :=
forall (source: (@list Z)) (style: Z) (repeats: Z) (direction: Z) (input: Z) (length: Z) (output: Z) (index: Z) (used: Z)  (PreH1 : (0 >= index)) (PreH2 : ((Znth index source 0) = 45)) (PreH3 : (index < length)) (PreH4 : (1 <= style)) (PreH5 : (style <= 3)) (PreH6 : (1 <= repeats)) (PreH7 : (repeats <= 8)) (PreH8 : (1 <= direction)) (PreH9 : (direction <= 2)) (PreH10 : (0 <= length)) (PreH11 : (length <= 100)) (PreH12 : (0 <= index)) (PreH13 : (index <= length)) (PreH14 : (0 <= used)) (PreH15 : (used <= (192 * index ))),
  (IntArray.full output (used + 1 ) ((@app Z) ((ExpansionPrefix (style) (repeats) (direction) (source) (length) (index))) (((@cons Z) ((Znth index source 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg output (used + 1 ) 19201 )
  **  (IntArray.full input 100 source )
  **  ((( &( "style" ) )) # Int  |-> style)
  **  ((( &( "repeats" ) )) # Int  |-> repeats)
  **  ((( &( "direction" ) )) # Int  |-> direction)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "used" ) )) # Int  |-> (used + 1 ))
|--
  “ ((index + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (index + 1 )) ”
.

Definition expand_abbreviated_string_safety_wit_24 :=
forall (source: (@list Z)) (style: Z) (repeats: Z) (direction: Z) (input: Z) (length: Z) (output: Z) (index: Z) (used: Z)  (PreH1 : (0 >= index)) (PreH2 : ((Znth index source 0) = 45)) (PreH3 : (index < length)) (PreH4 : (1 <= style)) (PreH5 : (style <= 3)) (PreH6 : (1 <= repeats)) (PreH7 : (repeats <= 8)) (PreH8 : (1 <= direction)) (PreH9 : (direction <= 2)) (PreH10 : (0 <= length)) (PreH11 : (length <= 100)) (PreH12 : (0 <= index)) (PreH13 : (index <= length)) (PreH14 : (0 <= used)) (PreH15 : (used <= (192 * index ))),
  (IntArray.full output (used + 1 ) ((@app Z) ((ExpansionPrefix (style) (repeats) (direction) (source) (length) (index))) (((@cons Z) ((Znth index source 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg output (used + 1 ) 19201 )
  **  (IntArray.full input 100 source )
  **  ((( &( "style" ) )) # Int  |-> style)
  **  ((( &( "repeats" ) )) # Int  |-> repeats)
  **  ((( &( "direction" ) )) # Int  |-> direction)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "used" ) )) # Int  |-> (used + 1 ))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition expand_abbreviated_string_safety_wit_25 :=
forall (source: (@list Z)) (style: Z) (repeats: Z) (direction: Z) (input: Z) (length: Z) (output: Z) (index: Z) (used: Z)  (PreH1 : ((Znth index source 0) <> 45)) (PreH2 : (index < length)) (PreH3 : (1 <= style)) (PreH4 : (style <= 3)) (PreH5 : (1 <= repeats)) (PreH6 : (repeats <= 8)) (PreH7 : (1 <= direction)) (PreH8 : (direction <= 2)) (PreH9 : (0 <= length)) (PreH10 : (length <= 100)) (PreH11 : (0 <= index)) (PreH12 : (index <= length)) (PreH13 : (0 <= used)) (PreH14 : (used <= (192 * index ))),
  (IntArray.full output (used + 1 ) ((@app Z) ((ExpansionPrefix (style) (repeats) (direction) (source) (length) (index))) (((@cons Z) ((Znth index source 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg output (used + 1 ) 19201 )
  **  (IntArray.full input 100 source )
  **  ((( &( "style" ) )) # Int  |-> style)
  **  ((( &( "repeats" ) )) # Int  |-> repeats)
  **  ((( &( "direction" ) )) # Int  |-> direction)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "used" ) )) # Int  |-> (used + 1 ))
|--
  “ ((index + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (index + 1 )) ”
.

Definition expand_abbreviated_string_safety_wit_26 :=
forall (source: (@list Z)) (style: Z) (repeats: Z) (direction: Z) (input: Z) (length: Z) (output: Z) (index: Z) (used: Z)  (PreH1 : ((Znth index source 0) <> 45)) (PreH2 : (index < length)) (PreH3 : (1 <= style)) (PreH4 : (style <= 3)) (PreH5 : (1 <= repeats)) (PreH6 : (repeats <= 8)) (PreH7 : (1 <= direction)) (PreH8 : (direction <= 2)) (PreH9 : (0 <= length)) (PreH10 : (length <= 100)) (PreH11 : (0 <= index)) (PreH12 : (index <= length)) (PreH13 : (0 <= used)) (PreH14 : (used <= (192 * index ))),
  (IntArray.full output (used + 1 ) ((@app Z) ((ExpansionPrefix (style) (repeats) (direction) (source) (length) (index))) (((@cons Z) ((Znth index source 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg output (used + 1 ) 19201 )
  **  (IntArray.full input 100 source )
  **  ((( &( "style" ) )) # Int  |-> style)
  **  ((( &( "repeats" ) )) # Int  |-> repeats)
  **  ((( &( "direction" ) )) # Int  |-> direction)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "used" ) )) # Int  |-> (used + 1 ))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition expand_abbreviated_string_safety_wit_27 :=
forall (source: (@list Z)) (style: Z) (repeats: Z) (direction: Z) (input: Z) (length: Z) (output: Z) (index: Z) (used: Z)  (PreH1 : ((index + 1 ) >= length)) (PreH2 : (0 < index)) (PreH3 : ((Znth index source 0) = 45)) (PreH4 : (index < length)) (PreH5 : (1 <= style)) (PreH6 : (style <= 3)) (PreH7 : (1 <= repeats)) (PreH8 : (repeats <= 8)) (PreH9 : (1 <= direction)) (PreH10 : (direction <= 2)) (PreH11 : (0 <= length)) (PreH12 : (length <= 100)) (PreH13 : (0 <= index)) (PreH14 : (index <= length)) (PreH15 : (0 <= used)) (PreH16 : (used <= (192 * index ))),
  (IntArray.full output (used + 1 ) ((@app Z) ((ExpansionPrefix (style) (repeats) (direction) (source) (length) (index))) (((@cons Z) ((Znth index source 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg output (used + 1 ) 19201 )
  **  (IntArray.full input 100 source )
  **  ((( &( "style" ) )) # Int  |-> style)
  **  ((( &( "repeats" ) )) # Int  |-> repeats)
  **  ((( &( "direction" ) )) # Int  |-> direction)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "used" ) )) # Int  |-> (used + 1 ))
|--
  “ ((index + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (index + 1 )) ”
.

Definition expand_abbreviated_string_safety_wit_28 :=
forall (source: (@list Z)) (style: Z) (repeats: Z) (direction: Z) (input: Z) (length: Z) (output: Z) (index: Z) (used: Z)  (PreH1 : ((index + 1 ) >= length)) (PreH2 : (0 < index)) (PreH3 : ((Znth index source 0) = 45)) (PreH4 : (index < length)) (PreH5 : (1 <= style)) (PreH6 : (style <= 3)) (PreH7 : (1 <= repeats)) (PreH8 : (repeats <= 8)) (PreH9 : (1 <= direction)) (PreH10 : (direction <= 2)) (PreH11 : (0 <= length)) (PreH12 : (length <= 100)) (PreH13 : (0 <= index)) (PreH14 : (index <= length)) (PreH15 : (0 <= used)) (PreH16 : (used <= (192 * index ))),
  (IntArray.full output (used + 1 ) ((@app Z) ((ExpansionPrefix (style) (repeats) (direction) (source) (length) (index))) (((@cons Z) ((Znth index source 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg output (used + 1 ) 19201 )
  **  (IntArray.full input 100 source )
  **  ((( &( "style" ) )) # Int  |-> style)
  **  ((( &( "repeats" ) )) # Int  |-> repeats)
  **  ((( &( "direction" ) )) # Int  |-> direction)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "used" ) )) # Int  |-> (used + 1 ))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition expand_abbreviated_string_safety_wit_29 :=
forall (source: (@list Z)) (style: Z) (repeats: Z) (direction: Z) (input: Z) (length: Z) (output: Z) (index: Z) (used: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (used + ((((Znth (index + 1 ) source 0) - (Znth (index - 1 ) source 0) ) - 1 ) * repeats ) ))) (PreH2 : (retval = 1)) (PreH3 : (RangeExpandable (Znth (index - 1 ) source 0) (Znth (index + 1 ) source 0) )) (PreH4 : (48 <= (Znth (index - 1 ) source 0))) (PreH5 : ((Znth (index - 1 ) source 0) < (Znth (index + 1 ) source 0))) (PreH6 : ((Znth (index + 1 ) source 0) <= 122)) (PreH7 : (((Znth (index + 1 ) source 0) - (Znth (index - 1 ) source 0) ) <= 25)) (PreH8 : ((index + 1 ) < length)) (PreH9 : (0 < index)) (PreH10 : ((Znth index source 0) = 45)) (PreH11 : (index < length)) (PreH12 : (1 <= style)) (PreH13 : (style <= 3)) (PreH14 : (1 <= repeats)) (PreH15 : (repeats <= 8)) (PreH16 : (1 <= direction)) (PreH17 : (direction <= 2)) (PreH18 : (0 <= length)) (PreH19 : (length <= 100)) (PreH20 : (0 <= index)) (PreH21 : (index <= length)) (PreH22 : (0 <= used)) (PreH23 : (used <= (192 * index ))) (PreH24 : (retval <> 0)),
  (IntArray.full output retval_2 ((@app Z) ((ExpansionPrefix (style) (repeats) (direction) (source) (length) (index))) ((RangeFillPrefix (style) (repeats) (direction) ((Znth (index - 1 ) source 0)) ((Znth (index + 1 ) source 0)) ((((Znth (index + 1 ) source 0) - (Znth (index - 1 ) source 0) ) - 1 ))))) )
  **  (IntArray.undef_seg output retval_2 19201 )
  **  (IntArray.full input 100 source )
  **  ((( &( "style" ) )) # Int  |-> style)
  **  ((( &( "repeats" ) )) # Int  |-> repeats)
  **  ((( &( "direction" ) )) # Int  |-> direction)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "used" ) )) # Int  |-> retval_2)
|--
  “ ((index + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (index + 1 )) ”
.

Definition expand_abbreviated_string_safety_wit_30 :=
forall (source: (@list Z)) (style: Z) (repeats: Z) (direction: Z) (input: Z) (length: Z) (output: Z) (index: Z) (used: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (used + ((((Znth (index + 1 ) source 0) - (Znth (index - 1 ) source 0) ) - 1 ) * repeats ) ))) (PreH2 : (retval = 1)) (PreH3 : (RangeExpandable (Znth (index - 1 ) source 0) (Znth (index + 1 ) source 0) )) (PreH4 : (48 <= (Znth (index - 1 ) source 0))) (PreH5 : ((Znth (index - 1 ) source 0) < (Znth (index + 1 ) source 0))) (PreH6 : ((Znth (index + 1 ) source 0) <= 122)) (PreH7 : (((Znth (index + 1 ) source 0) - (Znth (index - 1 ) source 0) ) <= 25)) (PreH8 : ((index + 1 ) < length)) (PreH9 : (0 < index)) (PreH10 : ((Znth index source 0) = 45)) (PreH11 : (index < length)) (PreH12 : (1 <= style)) (PreH13 : (style <= 3)) (PreH14 : (1 <= repeats)) (PreH15 : (repeats <= 8)) (PreH16 : (1 <= direction)) (PreH17 : (direction <= 2)) (PreH18 : (0 <= length)) (PreH19 : (length <= 100)) (PreH20 : (0 <= index)) (PreH21 : (index <= length)) (PreH22 : (0 <= used)) (PreH23 : (used <= (192 * index ))) (PreH24 : (retval <> 0)),
  (IntArray.full output retval_2 ((@app Z) ((ExpansionPrefix (style) (repeats) (direction) (source) (length) (index))) ((RangeFillPrefix (style) (repeats) (direction) ((Znth (index - 1 ) source 0)) ((Znth (index + 1 ) source 0)) ((((Znth (index + 1 ) source 0) - (Znth (index - 1 ) source 0) ) - 1 ))))) )
  **  (IntArray.undef_seg output retval_2 19201 )
  **  (IntArray.full input 100 source )
  **  ((( &( "style" ) )) # Int  |-> style)
  **  ((( &( "repeats" ) )) # Int  |-> repeats)
  **  ((( &( "direction" ) )) # Int  |-> direction)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "used" ) )) # Int  |-> retval_2)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition expand_abbreviated_string_safety_wit_31 :=
forall (source: (@list Z)) (style: Z) (repeats: Z) (direction: Z) (input: Z) (length: Z) (output: Z) (index: Z) (used: Z)  (PreH1 : (index >= length)) (PreH2 : (1 <= style)) (PreH3 : (style <= 3)) (PreH4 : (1 <= repeats)) (PreH5 : (repeats <= 8)) (PreH6 : (1 <= direction)) (PreH7 : (direction <= 2)) (PreH8 : (0 <= length)) (PreH9 : (length <= 100)) (PreH10 : (0 <= index)) (PreH11 : (index <= length)) (PreH12 : (0 <= used)) (PreH13 : (used <= (192 * index ))),
  ((( &( "style" ) )) # Int  |-> style)
  **  ((( &( "repeats" ) )) # Int  |-> repeats)
  **  ((( &( "direction" ) )) # Int  |-> direction)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  ((( &( "used" ) )) # Int  |-> used)
  **  (IntArray.full input 100 source )
  **  (IntArray.full output used (ExpansionPrefix (style) (repeats) (direction) (source) (length) (index)) )
  **  (IntArray.undef_seg output used 19201 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition expand_abbreviated_string_entail_wit_1 :=
(
forall (source: (@list Z)) (style: Z) (repeats: Z) (direction: Z) (input: Z) (length: Z) (output: Z)  (PreH1 : (1 <= style)) (PreH2 : (style <= 3)) (PreH3 : (1 <= repeats)) (PreH4 : (repeats <= 8)) (PreH5 : (1 <= direction)) (PreH6 : (direction <= 2)) (PreH7 : (0 <= length)) (PreH8 : (length <= 100)) (PreH9 : ((@Forall Z) InputASCII ((@sublist Z) (0) (length) (source)) )),
  (IntArray.full input 100 source )
  **  (IntArray.undef_seg output 0 19201 )
|--
  “ (1 <= style) ”
  &&  “ (style <= 3) ”
  &&  “ (1 <= repeats) ”
  &&  “ (repeats <= 8) ”
  &&  “ (1 <= direction) ”
  &&  “ (direction <= 2) ”
  &&  “ (0 <= length) ”
  &&  “ (length <= 100) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= length) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (192 * 0 )) ”
  &&  (IntArray.full input 100 source )
  **  (IntArray.full output 0 (ExpansionPrefix (style) (repeats) (direction) (source) (length) (0)) )
  **  (IntArray.undef_seg output 0 19201 )
) \/
(
forall (source: (@list Z)) (style: Z) (repeats: Z) (direction: Z) (length: Z)  (PreH1 : (1 <= style)) (PreH2 : (style <= 3)) (PreH3 : (1 <= repeats)) (PreH4 : (repeats <= 8)) (PreH5 : (1 <= direction)) (PreH6 : (direction <= 2)) (PreH7 : (0 <= length)) (PreH8 : (length <= 100)) (PreH9 : ((@Forall Z) InputASCII ((@sublist Z) (0) (length) (source)) )),
  TT && emp 
|--
  “ ((ExpansionPrefix (style) (repeats) (direction) (source) (length) (0)) = (@nil Z)) ”
  &&  emp
).

Definition expand_abbreviated_string_entail_wit_1_split_goal_1 :=
forall (source: (@list Z)) (style: Z) (repeats: Z) (direction: Z) (length: Z)  (PreH1 : (1 <= style)) (PreH2 : (style <= 3)) (PreH3 : (1 <= repeats)) (PreH4 : (repeats <= 8)) (PreH5 : (1 <= direction)) (PreH6 : (direction <= 2)) (PreH7 : (0 <= length)) (PreH8 : (length <= 100)) (PreH9 : ((@Forall Z) InputASCII ((@sublist Z) (0) (length) (source)) )),
  ((ExpansionPrefix (style) (repeats) (direction) (source) (length) (0)) = (@nil Z))
.

Definition expand_abbreviated_string_entail_wit_2_1 :=
forall (source: (@list Z)) (style: Z) (repeats: Z) (direction: Z) (input: Z) (length: Z) (output: Z) (index: Z) (used: Z) (retval: Z)  (PreH1 : (retval = 1)) (PreH2 : (RangeExpandable (Znth (index - 1 ) source 0) (Znth (index + 1 ) source 0) )) (PreH3 : (48 <= (Znth (index - 1 ) source 0))) (PreH4 : ((Znth (index - 1 ) source 0) < (Znth (index + 1 ) source 0))) (PreH5 : ((Znth (index + 1 ) source 0) <= 122)) (PreH6 : (((Znth (index + 1 ) source 0) - (Znth (index - 1 ) source 0) ) <= 25)) (PreH7 : ((index + 1 ) < length)) (PreH8 : (0 < index)) (PreH9 : ((Znth index source 0) = 45)) (PreH10 : (index < length)) (PreH11 : (1 <= style)) (PreH12 : (style <= 3)) (PreH13 : (1 <= repeats)) (PreH14 : (repeats <= 8)) (PreH15 : (1 <= direction)) (PreH16 : (direction <= 2)) (PreH17 : (0 <= length)) (PreH18 : (length <= 100)) (PreH19 : (0 <= index)) (PreH20 : (index <= length)) (PreH21 : (0 <= used)) (PreH22 : (used <= (192 * index ))) (PreH23 : (retval = 0)),
  (IntArray.full input 100 source )
  **  (IntArray.full output used (ExpansionPrefix (style) (repeats) (direction) (source) (length) (index)) )
  **  (IntArray.undef_seg output used 19201 )
|--
  “ (retval = 0) ”
  &&  “ ~((RangeExpandable (Znth (index - 1 ) source 0) (Znth (index + 1 ) source 0) )) ”
  &&  “ ((index + 1 ) < length) ”
  &&  “ (0 < index) ”
  &&  “ ((Znth index source 0) = 45) ”
  &&  “ (index < length) ”
  &&  “ (1 <= style) ”
  &&  “ (style <= 3) ”
  &&  “ (1 <= repeats) ”
  &&  “ (repeats <= 8) ”
  &&  “ (1 <= direction) ”
  &&  “ (direction <= 2) ”
  &&  “ (0 <= length) ”
  &&  “ (length <= 100) ”
  &&  “ (0 <= index) ”
  &&  “ (index <= length) ”
  &&  “ (0 <= used) ”
  &&  “ (used <= (192 * index )) ”
  &&  “ (retval = 0) ”
  &&  (IntArray.full input 100 source )
  **  (IntArray.full output used (ExpansionPrefix (style) (repeats) (direction) (source) (length) (index)) )
  **  (IntArray.undef_seg output used 19201 )
.

Definition expand_abbreviated_string_entail_wit_2_2 :=
forall (source: (@list Z)) (style: Z) (repeats: Z) (direction: Z) (input: Z) (length: Z) (output: Z) (index: Z) (used: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : ~((RangeExpandable (Znth (index - 1 ) source 0) (Znth (index + 1 ) source 0) ))) (PreH3 : ((index + 1 ) < length)) (PreH4 : (0 < index)) (PreH5 : ((Znth index source 0) = 45)) (PreH6 : (index < length)) (PreH7 : (1 <= style)) (PreH8 : (style <= 3)) (PreH9 : (1 <= repeats)) (PreH10 : (repeats <= 8)) (PreH11 : (1 <= direction)) (PreH12 : (direction <= 2)) (PreH13 : (0 <= length)) (PreH14 : (length <= 100)) (PreH15 : (0 <= index)) (PreH16 : (index <= length)) (PreH17 : (0 <= used)) (PreH18 : (used <= (192 * index ))) (PreH19 : (retval = 0)),
  (IntArray.full input 100 source )
  **  (IntArray.full output used (ExpansionPrefix (style) (repeats) (direction) (source) (length) (index)) )
  **  (IntArray.undef_seg output used 19201 )
|--
  “ (retval = 0) ”
  &&  “ ~((RangeExpandable (Znth (index - 1 ) source 0) (Znth (index + 1 ) source 0) )) ”
  &&  “ ((index + 1 ) < length) ”
  &&  “ (0 < index) ”
  &&  “ ((Znth index source 0) = 45) ”
  &&  “ (index < length) ”
  &&  “ (1 <= style) ”
  &&  “ (style <= 3) ”
  &&  “ (1 <= repeats) ”
  &&  “ (repeats <= 8) ”
  &&  “ (1 <= direction) ”
  &&  “ (direction <= 2) ”
  &&  “ (0 <= length) ”
  &&  “ (length <= 100) ”
  &&  “ (0 <= index) ”
  &&  “ (index <= length) ”
  &&  “ (0 <= used) ”
  &&  “ (used <= (192 * index )) ”
  &&  “ (retval = 0) ”
  &&  (IntArray.full input 100 source )
  **  (IntArray.full output used (ExpansionPrefix (style) (repeats) (direction) (source) (length) (index)) )
  **  (IntArray.undef_seg output used 19201 )
.

Definition expand_abbreviated_string_entail_wit_3_1 :=
forall (source: (@list Z)) (style: Z) (repeats: Z) (direction: Z) (input: Z) (length: Z) (output: Z) (index: Z) (used: Z) (retval: Z)  (PreH1 : (retval = 1)) (PreH2 : (RangeExpandable (Znth (index - 1 ) source 0) (Znth (index + 1 ) source 0) )) (PreH3 : (48 <= (Znth (index - 1 ) source 0))) (PreH4 : ((Znth (index - 1 ) source 0) < (Znth (index + 1 ) source 0))) (PreH5 : ((Znth (index + 1 ) source 0) <= 122)) (PreH6 : (((Znth (index + 1 ) source 0) - (Znth (index - 1 ) source 0) ) <= 25)) (PreH7 : ((index + 1 ) < length)) (PreH8 : (0 < index)) (PreH9 : ((Znth index source 0) = 45)) (PreH10 : (index < length)) (PreH11 : (1 <= style)) (PreH12 : (style <= 3)) (PreH13 : (1 <= repeats)) (PreH14 : (repeats <= 8)) (PreH15 : (1 <= direction)) (PreH16 : (direction <= 2)) (PreH17 : (0 <= length)) (PreH18 : (length <= 100)) (PreH19 : (0 <= index)) (PreH20 : (index <= length)) (PreH21 : (0 <= used)) (PreH22 : (used <= (192 * index ))) (PreH23 : (retval <> 0)),
  (IntArray.full input 100 source )
  **  (IntArray.full output used (ExpansionPrefix (style) (repeats) (direction) (source) (length) (index)) )
  **  (IntArray.undef_seg output used 19201 )
|--
  “ (retval = 1) ”
  &&  “ (RangeExpandable (Znth (index - 1 ) source 0) (Znth (index + 1 ) source 0) ) ”
  &&  “ (48 <= (Znth (index - 1 ) source 0)) ”
  &&  “ ((Znth (index - 1 ) source 0) < (Znth (index + 1 ) source 0)) ”
  &&  “ ((Znth (index + 1 ) source 0) <= 122) ”
  &&  “ (((Znth (index + 1 ) source 0) - (Znth (index - 1 ) source 0) ) <= 25) ”
  &&  “ ((index + 1 ) < length) ”
  &&  “ (0 < index) ”
  &&  “ ((Znth index source 0) = 45) ”
  &&  “ (index < length) ”
  &&  “ (1 <= style) ”
  &&  “ (style <= 3) ”
  &&  “ (1 <= repeats) ”
  &&  “ (repeats <= 8) ”
  &&  “ (1 <= direction) ”
  &&  “ (direction <= 2) ”
  &&  “ (0 <= length) ”
  &&  “ (length <= 100) ”
  &&  “ (0 <= index) ”
  &&  “ (index <= length) ”
  &&  “ (0 <= used) ”
  &&  “ (used <= (192 * index )) ”
  &&  “ (retval <> 0) ”
  &&  (IntArray.full input 100 source )
  **  (IntArray.full output used (ExpansionPrefix (style) (repeats) (direction) (source) (length) (index)) )
  **  (IntArray.undef_seg output used 19201 )
.

Definition expand_abbreviated_string_entail_wit_3_2 :=
forall (source: (@list Z)) (style: Z) (repeats: Z) (direction: Z) (input: Z) (length: Z) (output: Z) (index: Z) (used: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : ~((RangeExpandable (Znth (index - 1 ) source 0) (Znth (index + 1 ) source 0) ))) (PreH3 : ((index + 1 ) < length)) (PreH4 : (0 < index)) (PreH5 : ((Znth index source 0) = 45)) (PreH6 : (index < length)) (PreH7 : (1 <= style)) (PreH8 : (style <= 3)) (PreH9 : (1 <= repeats)) (PreH10 : (repeats <= 8)) (PreH11 : (1 <= direction)) (PreH12 : (direction <= 2)) (PreH13 : (0 <= length)) (PreH14 : (length <= 100)) (PreH15 : (0 <= index)) (PreH16 : (index <= length)) (PreH17 : (0 <= used)) (PreH18 : (used <= (192 * index ))) (PreH19 : (retval <> 0)),
  (IntArray.full input 100 source )
  **  (IntArray.full output used (ExpansionPrefix (style) (repeats) (direction) (source) (length) (index)) )
  **  (IntArray.undef_seg output used 19201 )
|--
  “ (retval = 1) ”
  &&  “ (RangeExpandable (Znth (index - 1 ) source 0) (Znth (index + 1 ) source 0) ) ”
  &&  “ (48 <= (Znth (index - 1 ) source 0)) ”
  &&  “ ((Znth (index - 1 ) source 0) < (Znth (index + 1 ) source 0)) ”
  &&  “ ((Znth (index + 1 ) source 0) <= 122) ”
  &&  “ (((Znth (index + 1 ) source 0) - (Znth (index - 1 ) source 0) ) <= 25) ”
  &&  “ ((index + 1 ) < length) ”
  &&  “ (0 < index) ”
  &&  “ ((Znth index source 0) = 45) ”
  &&  “ (index < length) ”
  &&  “ (1 <= style) ”
  &&  “ (style <= 3) ”
  &&  “ (1 <= repeats) ”
  &&  “ (repeats <= 8) ”
  &&  “ (1 <= direction) ”
  &&  “ (direction <= 2) ”
  &&  “ (0 <= length) ”
  &&  “ (length <= 100) ”
  &&  “ (0 <= index) ”
  &&  “ (index <= length) ”
  &&  “ (0 <= used) ”
  &&  “ (used <= (192 * index )) ”
  &&  “ (retval <> 0) ”
  &&  (IntArray.full input 100 source )
  **  (IntArray.full output used (ExpansionPrefix (style) (repeats) (direction) (source) (length) (index)) )
  **  (IntArray.undef_seg output used 19201 )
.

Definition expand_abbreviated_string_entail_wit_4_1 :=
(
forall (source: (@list Z)) (style: Z) (repeats: Z) (direction: Z) (input: Z) (length: Z) (output: Z) (index: Z) (used: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : ~((RangeExpandable (Znth (index - 1 ) source 0) (Znth (index + 1 ) source 0) ))) (PreH3 : ((index + 1 ) < length)) (PreH4 : (0 < index)) (PreH5 : ((Znth index source 0) = 45)) (PreH6 : (index < length)) (PreH7 : (1 <= style)) (PreH8 : (style <= 3)) (PreH9 : (1 <= repeats)) (PreH10 : (repeats <= 8)) (PreH11 : (1 <= direction)) (PreH12 : (direction <= 2)) (PreH13 : (0 <= length)) (PreH14 : (length <= 100)) (PreH15 : (0 <= index)) (PreH16 : (index <= length)) (PreH17 : (0 <= used)) (PreH18 : (used <= (192 * index ))) (PreH19 : (retval = 0)),
  (IntArray.full output (used + 1 ) ((@app Z) ((ExpansionPrefix (style) (repeats) (direction) (source) (length) (index))) (((@cons Z) ((Znth index source 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg output (used + 1 ) 19201 )
  **  (IntArray.full input 100 source )
|--
  “ (1 <= style) ”
  &&  “ (style <= 3) ”
  &&  “ (1 <= repeats) ”
  &&  “ (repeats <= 8) ”
  &&  “ (1 <= direction) ”
  &&  “ (direction <= 2) ”
  &&  “ (0 <= length) ”
  &&  “ (length <= 100) ”
  &&  “ (0 <= (index + 1 )) ”
  &&  “ ((index + 1 ) <= length) ”
  &&  “ (0 <= (used + 1 )) ”
  &&  “ ((used + 1 ) <= (192 * (index + 1 ) )) ”
  &&  (IntArray.full input 100 source )
  **  (IntArray.full output (used + 1 ) (ExpansionPrefix (style) (repeats) (direction) (source) (length) ((index + 1 ))) )
  **  (IntArray.undef_seg output (used + 1 ) 19201 )
) \/
(
forall (source: (@list Z)) (style: Z) (repeats: Z) (direction: Z) (length: Z) (index: Z) (used: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : ~((RangeExpandable (Znth (index - 1 ) source 0) (Znth (index + 1 ) source 0) ))) (PreH3 : ((index + 1 ) < length)) (PreH4 : (0 < index)) (PreH5 : ((Znth index source 0) = 45)) (PreH6 : (index < length)) (PreH7 : (1 <= style)) (PreH8 : (style <= 3)) (PreH9 : (1 <= repeats)) (PreH10 : (repeats <= 8)) (PreH11 : (1 <= direction)) (PreH12 : (direction <= 2)) (PreH13 : (0 <= length)) (PreH14 : (length <= 100)) (PreH15 : (0 <= index)) (PreH16 : (index <= length)) (PreH17 : (0 <= used)) (PreH18 : (used <= (192 * index ))) (PreH19 : (retval = 0)),
  TT && emp 
|--
  “ (((@app Z) ((ExpansionPrefix (style) (repeats) (direction) (source) (length) (index))) (((@cons Z) (45) ((@nil Z))))) = (ExpansionPrefix (style) (repeats) (direction) (source) (length) ((index + 1 )))) ”
  &&  emp
).

Definition expand_abbreviated_string_entail_wit_4_1_split_goal_1 :=
forall (source: (@list Z)) (style: Z) (repeats: Z) (direction: Z) (length: Z) (index: Z) (used: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : ~((RangeExpandable (Znth (index - 1 ) source 0) (Znth (index + 1 ) source 0) ))) (PreH3 : ((index + 1 ) < length)) (PreH4 : (0 < index)) (PreH5 : ((Znth index source 0) = 45)) (PreH6 : (index < length)) (PreH7 : (1 <= style)) (PreH8 : (style <= 3)) (PreH9 : (1 <= repeats)) (PreH10 : (repeats <= 8)) (PreH11 : (1 <= direction)) (PreH12 : (direction <= 2)) (PreH13 : (0 <= length)) (PreH14 : (length <= 100)) (PreH15 : (0 <= index)) (PreH16 : (index <= length)) (PreH17 : (0 <= used)) (PreH18 : (used <= (192 * index ))) (PreH19 : (retval = 0)),
  (((@app Z) ((ExpansionPrefix (style) (repeats) (direction) (source) (length) (index))) (((@cons Z) (45) ((@nil Z))))) = (ExpansionPrefix (style) (repeats) (direction) (source) (length) ((index + 1 ))))
.

Definition expand_abbreviated_string_entail_wit_4_2 :=
(
forall (source: (@list Z)) (style: Z) (repeats: Z) (direction: Z) (input: Z) (length: Z) (output: Z) (index: Z) (used: Z)  (PreH1 : (0 >= index)) (PreH2 : ((Znth index source 0) = 45)) (PreH3 : (index < length)) (PreH4 : (1 <= style)) (PreH5 : (style <= 3)) (PreH6 : (1 <= repeats)) (PreH7 : (repeats <= 8)) (PreH8 : (1 <= direction)) (PreH9 : (direction <= 2)) (PreH10 : (0 <= length)) (PreH11 : (length <= 100)) (PreH12 : (0 <= index)) (PreH13 : (index <= length)) (PreH14 : (0 <= used)) (PreH15 : (used <= (192 * index ))),
  (IntArray.full output (used + 1 ) ((@app Z) ((ExpansionPrefix (style) (repeats) (direction) (source) (length) (index))) (((@cons Z) ((Znth index source 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg output (used + 1 ) 19201 )
  **  (IntArray.full input 100 source )
|--
  “ (1 <= style) ”
  &&  “ (style <= 3) ”
  &&  “ (1 <= repeats) ”
  &&  “ (repeats <= 8) ”
  &&  “ (1 <= direction) ”
  &&  “ (direction <= 2) ”
  &&  “ (0 <= length) ”
  &&  “ (length <= 100) ”
  &&  “ (0 <= (index + 1 )) ”
  &&  “ ((index + 1 ) <= length) ”
  &&  “ (0 <= (used + 1 )) ”
  &&  “ ((used + 1 ) <= (192 * (index + 1 ) )) ”
  &&  (IntArray.full input 100 source )
  **  (IntArray.full output (used + 1 ) (ExpansionPrefix (style) (repeats) (direction) (source) (length) ((index + 1 ))) )
  **  (IntArray.undef_seg output (used + 1 ) 19201 )
) \/
(
forall (source: (@list Z)) (style: Z) (repeats: Z) (direction: Z) (length: Z) (index: Z) (used: Z)  (PreH1 : (0 >= index)) (PreH2 : ((Znth index source 0) = 45)) (PreH3 : (index < length)) (PreH4 : (1 <= style)) (PreH5 : (style <= 3)) (PreH6 : (1 <= repeats)) (PreH7 : (repeats <= 8)) (PreH8 : (1 <= direction)) (PreH9 : (direction <= 2)) (PreH10 : (0 <= length)) (PreH11 : (length <= 100)) (PreH12 : (0 <= index)) (PreH13 : (index <= length)) (PreH14 : (0 <= used)) (PreH15 : (used <= (192 * index ))),
  TT && emp 
|--
  “ (((@app Z) ((ExpansionPrefix (style) (repeats) (direction) (source) (length) (index))) (((@cons Z) (45) ((@nil Z))))) = (ExpansionPrefix (style) (repeats) (direction) (source) (length) ((index + 1 )))) ”
  &&  emp
).

Definition expand_abbreviated_string_entail_wit_4_2_split_goal_1 :=
forall (source: (@list Z)) (style: Z) (repeats: Z) (direction: Z) (length: Z) (index: Z) (used: Z)  (PreH1 : (0 >= index)) (PreH2 : ((Znth index source 0) = 45)) (PreH3 : (index < length)) (PreH4 : (1 <= style)) (PreH5 : (style <= 3)) (PreH6 : (1 <= repeats)) (PreH7 : (repeats <= 8)) (PreH8 : (1 <= direction)) (PreH9 : (direction <= 2)) (PreH10 : (0 <= length)) (PreH11 : (length <= 100)) (PreH12 : (0 <= index)) (PreH13 : (index <= length)) (PreH14 : (0 <= used)) (PreH15 : (used <= (192 * index ))),
  (((@app Z) ((ExpansionPrefix (style) (repeats) (direction) (source) (length) (index))) (((@cons Z) (45) ((@nil Z))))) = (ExpansionPrefix (style) (repeats) (direction) (source) (length) ((index + 1 ))))
.

Definition expand_abbreviated_string_entail_wit_4_3 :=
(
forall (source: (@list Z)) (style: Z) (repeats: Z) (direction: Z) (input: Z) (length: Z) (output: Z) (index: Z) (used: Z)  (PreH1 : ((Znth index source 0) <> 45)) (PreH2 : (index < length)) (PreH3 : (1 <= style)) (PreH4 : (style <= 3)) (PreH5 : (1 <= repeats)) (PreH6 : (repeats <= 8)) (PreH7 : (1 <= direction)) (PreH8 : (direction <= 2)) (PreH9 : (0 <= length)) (PreH10 : (length <= 100)) (PreH11 : (0 <= index)) (PreH12 : (index <= length)) (PreH13 : (0 <= used)) (PreH14 : (used <= (192 * index ))),
  (IntArray.full output (used + 1 ) ((@app Z) ((ExpansionPrefix (style) (repeats) (direction) (source) (length) (index))) (((@cons Z) ((Znth index source 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg output (used + 1 ) 19201 )
  **  (IntArray.full input 100 source )
|--
  “ (1 <= style) ”
  &&  “ (style <= 3) ”
  &&  “ (1 <= repeats) ”
  &&  “ (repeats <= 8) ”
  &&  “ (1 <= direction) ”
  &&  “ (direction <= 2) ”
  &&  “ (0 <= length) ”
  &&  “ (length <= 100) ”
  &&  “ (0 <= (index + 1 )) ”
  &&  “ ((index + 1 ) <= length) ”
  &&  “ (0 <= (used + 1 )) ”
  &&  “ ((used + 1 ) <= (192 * (index + 1 ) )) ”
  &&  (IntArray.full input 100 source )
  **  (IntArray.full output (used + 1 ) (ExpansionPrefix (style) (repeats) (direction) (source) (length) ((index + 1 ))) )
  **  (IntArray.undef_seg output (used + 1 ) 19201 )
) \/
(
forall (source: (@list Z)) (style: Z) (repeats: Z) (direction: Z) (length: Z) (index: Z) (used: Z)  (PreH1 : ((Znth index source 0) <> 45)) (PreH2 : (index < length)) (PreH3 : (1 <= style)) (PreH4 : (style <= 3)) (PreH5 : (1 <= repeats)) (PreH6 : (repeats <= 8)) (PreH7 : (1 <= direction)) (PreH8 : (direction <= 2)) (PreH9 : (0 <= length)) (PreH10 : (length <= 100)) (PreH11 : (0 <= index)) (PreH12 : (index <= length)) (PreH13 : (0 <= used)) (PreH14 : (used <= (192 * index ))),
  TT && emp 
|--
  “ (((@app Z) ((ExpansionPrefix (style) (repeats) (direction) (source) (length) (index))) (((@cons Z) ((Znth index source 0)) ((@nil Z))))) = (ExpansionPrefix (style) (repeats) (direction) (source) (length) ((index + 1 )))) ”
  &&  emp
).

Definition expand_abbreviated_string_entail_wit_4_3_split_goal_1 :=
forall (source: (@list Z)) (style: Z) (repeats: Z) (direction: Z) (length: Z) (index: Z) (used: Z)  (PreH1 : ((Znth index source 0) <> 45)) (PreH2 : (index < length)) (PreH3 : (1 <= style)) (PreH4 : (style <= 3)) (PreH5 : (1 <= repeats)) (PreH6 : (repeats <= 8)) (PreH7 : (1 <= direction)) (PreH8 : (direction <= 2)) (PreH9 : (0 <= length)) (PreH10 : (length <= 100)) (PreH11 : (0 <= index)) (PreH12 : (index <= length)) (PreH13 : (0 <= used)) (PreH14 : (used <= (192 * index ))),
  (((@app Z) ((ExpansionPrefix (style) (repeats) (direction) (source) (length) (index))) (((@cons Z) ((Znth index source 0)) ((@nil Z))))) = (ExpansionPrefix (style) (repeats) (direction) (source) (length) ((index + 1 ))))
.

Definition expand_abbreviated_string_entail_wit_4_4 :=
(
forall (source: (@list Z)) (style: Z) (repeats: Z) (direction: Z) (input: Z) (length: Z) (output: Z) (index: Z) (used: Z)  (PreH1 : ((index + 1 ) >= length)) (PreH2 : (0 < index)) (PreH3 : ((Znth index source 0) = 45)) (PreH4 : (index < length)) (PreH5 : (1 <= style)) (PreH6 : (style <= 3)) (PreH7 : (1 <= repeats)) (PreH8 : (repeats <= 8)) (PreH9 : (1 <= direction)) (PreH10 : (direction <= 2)) (PreH11 : (0 <= length)) (PreH12 : (length <= 100)) (PreH13 : (0 <= index)) (PreH14 : (index <= length)) (PreH15 : (0 <= used)) (PreH16 : (used <= (192 * index ))),
  (IntArray.full output (used + 1 ) ((@app Z) ((ExpansionPrefix (style) (repeats) (direction) (source) (length) (index))) (((@cons Z) ((Znth index source 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg output (used + 1 ) 19201 )
  **  (IntArray.full input 100 source )
|--
  “ (1 <= style) ”
  &&  “ (style <= 3) ”
  &&  “ (1 <= repeats) ”
  &&  “ (repeats <= 8) ”
  &&  “ (1 <= direction) ”
  &&  “ (direction <= 2) ”
  &&  “ (0 <= length) ”
  &&  “ (length <= 100) ”
  &&  “ (0 <= (index + 1 )) ”
  &&  “ ((index + 1 ) <= length) ”
  &&  “ (0 <= (used + 1 )) ”
  &&  “ ((used + 1 ) <= (192 * (index + 1 ) )) ”
  &&  (IntArray.full input 100 source )
  **  (IntArray.full output (used + 1 ) (ExpansionPrefix (style) (repeats) (direction) (source) (length) ((index + 1 ))) )
  **  (IntArray.undef_seg output (used + 1 ) 19201 )
) \/
(
forall (source: (@list Z)) (style: Z) (repeats: Z) (direction: Z) (length: Z) (index: Z) (used: Z)  (PreH1 : ((index + 1 ) >= length)) (PreH2 : (0 < index)) (PreH3 : ((Znth index source 0) = 45)) (PreH4 : (index < length)) (PreH5 : (1 <= style)) (PreH6 : (style <= 3)) (PreH7 : (1 <= repeats)) (PreH8 : (repeats <= 8)) (PreH9 : (1 <= direction)) (PreH10 : (direction <= 2)) (PreH11 : (0 <= length)) (PreH12 : (length <= 100)) (PreH13 : (0 <= index)) (PreH14 : (index <= length)) (PreH15 : (0 <= used)) (PreH16 : (used <= (192 * index ))),
  TT && emp 
|--
  “ (((@app Z) ((ExpansionPrefix (style) (repeats) (direction) (source) (length) (index))) (((@cons Z) (45) ((@nil Z))))) = (ExpansionPrefix (style) (repeats) (direction) (source) (length) ((index + 1 )))) ”
  &&  emp
).

Definition expand_abbreviated_string_entail_wit_4_4_split_goal_1 :=
forall (source: (@list Z)) (style: Z) (repeats: Z) (direction: Z) (length: Z) (index: Z) (used: Z)  (PreH1 : ((index + 1 ) >= length)) (PreH2 : (0 < index)) (PreH3 : ((Znth index source 0) = 45)) (PreH4 : (index < length)) (PreH5 : (1 <= style)) (PreH6 : (style <= 3)) (PreH7 : (1 <= repeats)) (PreH8 : (repeats <= 8)) (PreH9 : (1 <= direction)) (PreH10 : (direction <= 2)) (PreH11 : (0 <= length)) (PreH12 : (length <= 100)) (PreH13 : (0 <= index)) (PreH14 : (index <= length)) (PreH15 : (0 <= used)) (PreH16 : (used <= (192 * index ))),
  (((@app Z) ((ExpansionPrefix (style) (repeats) (direction) (source) (length) (index))) (((@cons Z) (45) ((@nil Z))))) = (ExpansionPrefix (style) (repeats) (direction) (source) (length) ((index + 1 ))))
.

Definition expand_abbreviated_string_entail_wit_4_5 :=
(
forall (source: (@list Z)) (style: Z) (repeats: Z) (direction: Z) (input: Z) (length: Z) (output: Z) (index: Z) (used: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (used + ((((Znth (index + 1 ) source 0) - (Znth (index - 1 ) source 0) ) - 1 ) * repeats ) ))) (PreH2 : (retval = 1)) (PreH3 : (RangeExpandable (Znth (index - 1 ) source 0) (Znth (index + 1 ) source 0) )) (PreH4 : (48 <= (Znth (index - 1 ) source 0))) (PreH5 : ((Znth (index - 1 ) source 0) < (Znth (index + 1 ) source 0))) (PreH6 : ((Znth (index + 1 ) source 0) <= 122)) (PreH7 : (((Znth (index + 1 ) source 0) - (Znth (index - 1 ) source 0) ) <= 25)) (PreH8 : ((index + 1 ) < length)) (PreH9 : (0 < index)) (PreH10 : ((Znth index source 0) = 45)) (PreH11 : (index < length)) (PreH12 : (1 <= style)) (PreH13 : (style <= 3)) (PreH14 : (1 <= repeats)) (PreH15 : (repeats <= 8)) (PreH16 : (1 <= direction)) (PreH17 : (direction <= 2)) (PreH18 : (0 <= length)) (PreH19 : (length <= 100)) (PreH20 : (0 <= index)) (PreH21 : (index <= length)) (PreH22 : (0 <= used)) (PreH23 : (used <= (192 * index ))) (PreH24 : (retval <> 0)),
  (IntArray.full output retval_2 ((@app Z) ((ExpansionPrefix (style) (repeats) (direction) (source) (length) (index))) ((RangeFillPrefix (style) (repeats) (direction) ((Znth (index - 1 ) source 0)) ((Znth (index + 1 ) source 0)) ((((Znth (index + 1 ) source 0) - (Znth (index - 1 ) source 0) ) - 1 ))))) )
  **  (IntArray.undef_seg output retval_2 19201 )
  **  (IntArray.full input 100 source )
|--
  “ (1 <= style) ”
  &&  “ (style <= 3) ”
  &&  “ (1 <= repeats) ”
  &&  “ (repeats <= 8) ”
  &&  “ (1 <= direction) ”
  &&  “ (direction <= 2) ”
  &&  “ (0 <= length) ”
  &&  “ (length <= 100) ”
  &&  “ (0 <= (index + 1 )) ”
  &&  “ ((index + 1 ) <= length) ”
  &&  “ (0 <= retval_2) ”
  &&  “ (retval_2 <= (192 * (index + 1 ) )) ”
  &&  (IntArray.full input 100 source )
  **  (IntArray.full output retval_2 (ExpansionPrefix (style) (repeats) (direction) (source) (length) ((index + 1 ))) )
  **  (IntArray.undef_seg output retval_2 19201 )
) \/
(
forall (source: (@list Z)) (style: Z) (repeats: Z) (direction: Z) (length: Z) (index: Z) (used: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (used + ((((Znth (index + 1 ) source 0) - (Znth (index - 1 ) source 0) ) - 1 ) * repeats ) ))) (PreH2 : (retval = 1)) (PreH3 : (RangeExpandable (Znth (index - 1 ) source 0) (Znth (index + 1 ) source 0) )) (PreH4 : (48 <= (Znth (index - 1 ) source 0))) (PreH5 : ((Znth (index - 1 ) source 0) < (Znth (index + 1 ) source 0))) (PreH6 : ((Znth (index + 1 ) source 0) <= 122)) (PreH7 : (((Znth (index + 1 ) source 0) - (Znth (index - 1 ) source 0) ) <= 25)) (PreH8 : ((index + 1 ) < length)) (PreH9 : (0 < index)) (PreH10 : ((Znth index source 0) = 45)) (PreH11 : (index < length)) (PreH12 : (1 <= style)) (PreH13 : (style <= 3)) (PreH14 : (1 <= repeats)) (PreH15 : (repeats <= 8)) (PreH16 : (1 <= direction)) (PreH17 : (direction <= 2)) (PreH18 : (0 <= length)) (PreH19 : (length <= 100)) (PreH20 : (0 <= index)) (PreH21 : (index <= length)) (PreH22 : (0 <= used)) (PreH23 : (used <= (192 * index ))) (PreH24 : (retval <> 0)),
  TT && emp 
|--
  “ (retval_2 <= (192 * (index + 1 ) )) ”
  &&  “ (0 <= retval_2) ”
  &&  “ (((@app Z) ((ExpansionPrefix (style) (repeats) (direction) (source) (length) (index))) ((RangeFillPrefix (style) (repeats) (direction) ((Znth (index - 1 ) source 0)) ((Znth (index + 1 ) source 0)) ((((Znth (index + 1 ) source 0) - (Znth (index - 1 ) source 0) ) - 1 ))))) = (ExpansionPrefix (style) (repeats) (direction) (source) (length) ((index + 1 )))) ”
  &&  emp
).

Definition expand_abbreviated_string_entail_wit_4_5_split_goal_1 :=
forall (source: (@list Z)) (style: Z) (repeats: Z) (direction: Z) (length: Z) (index: Z) (used: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (used + ((((Znth (index + 1 ) source 0) - (Znth (index - 1 ) source 0) ) - 1 ) * repeats ) ))) (PreH2 : (retval = 1)) (PreH3 : (RangeExpandable (Znth (index - 1 ) source 0) (Znth (index + 1 ) source 0) )) (PreH4 : (48 <= (Znth (index - 1 ) source 0))) (PreH5 : ((Znth (index - 1 ) source 0) < (Znth (index + 1 ) source 0))) (PreH6 : ((Znth (index + 1 ) source 0) <= 122)) (PreH7 : (((Znth (index + 1 ) source 0) - (Znth (index - 1 ) source 0) ) <= 25)) (PreH8 : ((index + 1 ) < length)) (PreH9 : (0 < index)) (PreH10 : ((Znth index source 0) = 45)) (PreH11 : (index < length)) (PreH12 : (1 <= style)) (PreH13 : (style <= 3)) (PreH14 : (1 <= repeats)) (PreH15 : (repeats <= 8)) (PreH16 : (1 <= direction)) (PreH17 : (direction <= 2)) (PreH18 : (0 <= length)) (PreH19 : (length <= 100)) (PreH20 : (0 <= index)) (PreH21 : (index <= length)) (PreH22 : (0 <= used)) (PreH23 : (used <= (192 * index ))) (PreH24 : (retval <> 0)),
  (retval_2 <= (192 * (index + 1 ) ))
.

Definition expand_abbreviated_string_entail_wit_4_5_split_goal_2 :=
forall (source: (@list Z)) (style: Z) (repeats: Z) (direction: Z) (length: Z) (index: Z) (used: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (used + ((((Znth (index + 1 ) source 0) - (Znth (index - 1 ) source 0) ) - 1 ) * repeats ) ))) (PreH2 : (retval = 1)) (PreH3 : (RangeExpandable (Znth (index - 1 ) source 0) (Znth (index + 1 ) source 0) )) (PreH4 : (48 <= (Znth (index - 1 ) source 0))) (PreH5 : ((Znth (index - 1 ) source 0) < (Znth (index + 1 ) source 0))) (PreH6 : ((Znth (index + 1 ) source 0) <= 122)) (PreH7 : (((Znth (index + 1 ) source 0) - (Znth (index - 1 ) source 0) ) <= 25)) (PreH8 : ((index + 1 ) < length)) (PreH9 : (0 < index)) (PreH10 : ((Znth index source 0) = 45)) (PreH11 : (index < length)) (PreH12 : (1 <= style)) (PreH13 : (style <= 3)) (PreH14 : (1 <= repeats)) (PreH15 : (repeats <= 8)) (PreH16 : (1 <= direction)) (PreH17 : (direction <= 2)) (PreH18 : (0 <= length)) (PreH19 : (length <= 100)) (PreH20 : (0 <= index)) (PreH21 : (index <= length)) (PreH22 : (0 <= used)) (PreH23 : (used <= (192 * index ))) (PreH24 : (retval <> 0)),
  (0 <= retval_2)
.

Definition expand_abbreviated_string_entail_wit_4_5_split_goal_3 :=
forall (source: (@list Z)) (style: Z) (repeats: Z) (direction: Z) (length: Z) (index: Z) (used: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (used + ((((Znth (index + 1 ) source 0) - (Znth (index - 1 ) source 0) ) - 1 ) * repeats ) ))) (PreH2 : (retval = 1)) (PreH3 : (RangeExpandable (Znth (index - 1 ) source 0) (Znth (index + 1 ) source 0) )) (PreH4 : (48 <= (Znth (index - 1 ) source 0))) (PreH5 : ((Znth (index - 1 ) source 0) < (Znth (index + 1 ) source 0))) (PreH6 : ((Znth (index + 1 ) source 0) <= 122)) (PreH7 : (((Znth (index + 1 ) source 0) - (Znth (index - 1 ) source 0) ) <= 25)) (PreH8 : ((index + 1 ) < length)) (PreH9 : (0 < index)) (PreH10 : ((Znth index source 0) = 45)) (PreH11 : (index < length)) (PreH12 : (1 <= style)) (PreH13 : (style <= 3)) (PreH14 : (1 <= repeats)) (PreH15 : (repeats <= 8)) (PreH16 : (1 <= direction)) (PreH17 : (direction <= 2)) (PreH18 : (0 <= length)) (PreH19 : (length <= 100)) (PreH20 : (0 <= index)) (PreH21 : (index <= length)) (PreH22 : (0 <= used)) (PreH23 : (used <= (192 * index ))) (PreH24 : (retval <> 0)),
  (((@app Z) ((ExpansionPrefix (style) (repeats) (direction) (source) (length) (index))) ((RangeFillPrefix (style) (repeats) (direction) ((Znth (index - 1 ) source 0)) ((Znth (index + 1 ) source 0)) ((((Znth (index + 1 ) source 0) - (Znth (index - 1 ) source 0) ) - 1 ))))) = (ExpansionPrefix (style) (repeats) (direction) (source) (length) ((index + 1 ))))
.

Definition expand_abbreviated_string_return_wit_1 :=
(
forall (source: (@list Z)) (style: Z) (repeats: Z) (direction: Z) (input: Z) (length: Z) (output: Z) (index: Z) (used: Z)  (PreH1 : (index >= length)) (PreH2 : (1 <= style)) (PreH3 : (style <= 3)) (PreH4 : (1 <= repeats)) (PreH5 : (repeats <= 8)) (PreH6 : (1 <= direction)) (PreH7 : (direction <= 2)) (PreH8 : (0 <= length)) (PreH9 : (length <= 100)) (PreH10 : (0 <= index)) (PreH11 : (index <= length)) (PreH12 : (0 <= used)) (PreH13 : (used <= (192 * index ))),
  (IntArray.full output (used + 1 ) ((@app Z) ((ExpansionPrefix (style) (repeats) (direction) (source) (length) (index))) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg output (used + 1 ) 19201 )
  **  (IntArray.full input 100 source )
|--
  (IntArray.full input 100 source )
  **  (IntArray.full output (used + 1 ) ((@app Z) ((ExpansionPrefix (style) (repeats) (direction) (source) (length) (length))) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg output (used + 1 ) 19201 )
) \/
(
forall (source: (@list Z)) (style: Z) (repeats: Z) (direction: Z) (length: Z) (index: Z) (used: Z)  (PreH1 : (index >= length)) (PreH2 : (1 <= style)) (PreH3 : (style <= 3)) (PreH4 : (1 <= repeats)) (PreH5 : (repeats <= 8)) (PreH6 : (1 <= direction)) (PreH7 : (direction <= 2)) (PreH8 : (0 <= length)) (PreH9 : (length <= 100)) (PreH10 : (0 <= index)) (PreH11 : (index <= length)) (PreH12 : (0 <= used)) (PreH13 : (used <= (192 * index ))),
  TT && emp 
|--
  “ (((@app Z) ((ExpansionPrefix (style) (repeats) (direction) (source) (length) (index))) (((@cons Z) (0) ((@nil Z))))) = ((@app Z) ((ExpansionPrefix (style) (repeats) (direction) (source) (length) (length))) (((@cons Z) (0) ((@nil Z)))))) ”
  &&  emp
).

Definition expand_abbreviated_string_return_wit_1_split_goal_1 :=
forall (source: (@list Z)) (style: Z) (repeats: Z) (direction: Z) (length: Z) (index: Z) (used: Z)  (PreH1 : (index >= length)) (PreH2 : (1 <= style)) (PreH3 : (style <= 3)) (PreH4 : (1 <= repeats)) (PreH5 : (repeats <= 8)) (PreH6 : (1 <= direction)) (PreH7 : (direction <= 2)) (PreH8 : (0 <= length)) (PreH9 : (length <= 100)) (PreH10 : (0 <= index)) (PreH11 : (index <= length)) (PreH12 : (0 <= used)) (PreH13 : (used <= (192 * index ))),
  (((@app Z) ((ExpansionPrefix (style) (repeats) (direction) (source) (length) (index))) (((@cons Z) (0) ((@nil Z))))) = ((@app Z) ((ExpansionPrefix (style) (repeats) (direction) (source) (length) (length))) (((@cons Z) (0) ((@nil Z))))))
.

Definition expand_abbreviated_string_partial_solve_wit_1 :=
forall (source: (@list Z)) (style: Z) (repeats: Z) (direction: Z) (input: Z) (length: Z) (output: Z) (index: Z) (used: Z)  (PreH1 : (index < length)) (PreH2 : (1 <= style)) (PreH3 : (style <= 3)) (PreH4 : (1 <= repeats)) (PreH5 : (repeats <= 8)) (PreH6 : (1 <= direction)) (PreH7 : (direction <= 2)) (PreH8 : (0 <= length)) (PreH9 : (length <= 100)) (PreH10 : (0 <= index)) (PreH11 : (index <= length)) (PreH12 : (0 <= used)) (PreH13 : (used <= (192 * index ))),
  (IntArray.full input 100 source )
  **  (IntArray.full output used (ExpansionPrefix (style) (repeats) (direction) (source) (length) (index)) )
  **  (IntArray.undef_seg output used 19201 )
|--
  “ (index < length) ”
  &&  “ (1 <= style) ”
  &&  “ (style <= 3) ”
  &&  “ (1 <= repeats) ”
  &&  “ (repeats <= 8) ”
  &&  “ (1 <= direction) ”
  &&  “ (direction <= 2) ”
  &&  “ (0 <= length) ”
  &&  “ (length <= 100) ”
  &&  “ (0 <= index) ”
  &&  “ (index <= length) ”
  &&  “ (0 <= used) ”
  &&  “ (used <= (192 * index )) ”
  &&  (((input + (index * sizeof(INT)))) # Int  |-> (Znth index source 0))
  **  (IntArray.missing_i input index 0 100 source )
  **  (IntArray.full output used (ExpansionPrefix (style) (repeats) (direction) (source) (length) (index)) )
  **  (IntArray.undef_seg output used 19201 )
.

Definition expand_abbreviated_string_partial_solve_wit_2 :=
forall (source: (@list Z)) (style: Z) (repeats: Z) (direction: Z) (input: Z) (length: Z) (output: Z) (index: Z) (used: Z)  (PreH1 : ((index + 1 ) < length)) (PreH2 : (0 < index)) (PreH3 : ((Znth index source 0) = 45)) (PreH4 : (index < length)) (PreH5 : (1 <= style)) (PreH6 : (style <= 3)) (PreH7 : (1 <= repeats)) (PreH8 : (repeats <= 8)) (PreH9 : (1 <= direction)) (PreH10 : (direction <= 2)) (PreH11 : (0 <= length)) (PreH12 : (length <= 100)) (PreH13 : (0 <= index)) (PreH14 : (index <= length)) (PreH15 : (0 <= used)) (PreH16 : (used <= (192 * index ))),
  (IntArray.full input 100 source )
  **  (IntArray.full output used (ExpansionPrefix (style) (repeats) (direction) (source) (length) (index)) )
  **  (IntArray.undef_seg output used 19201 )
|--
  “ ((index + 1 ) < length) ”
  &&  “ (0 < index) ”
  &&  “ ((Znth index source 0) = 45) ”
  &&  “ (index < length) ”
  &&  “ (1 <= style) ”
  &&  “ (style <= 3) ”
  &&  “ (1 <= repeats) ”
  &&  “ (repeats <= 8) ”
  &&  “ (1 <= direction) ”
  &&  “ (direction <= 2) ”
  &&  “ (0 <= length) ”
  &&  “ (length <= 100) ”
  &&  “ (0 <= index) ”
  &&  “ (index <= length) ”
  &&  “ (0 <= used) ”
  &&  “ (used <= (192 * index )) ”
  &&  (((input + ((index - 1 ) * sizeof(INT)))) # Int  |-> (Znth (index - 1 ) source 0))
  **  (IntArray.missing_i input (index - 1 ) 0 100 source )
  **  (IntArray.full output used (ExpansionPrefix (style) (repeats) (direction) (source) (length) (index)) )
  **  (IntArray.undef_seg output used 19201 )
.

Definition expand_abbreviated_string_partial_solve_wit_3 :=
forall (source: (@list Z)) (style: Z) (repeats: Z) (direction: Z) (input: Z) (length: Z) (output: Z) (index: Z) (used: Z)  (PreH1 : ((index + 1 ) < length)) (PreH2 : (0 < index)) (PreH3 : ((Znth index source 0) = 45)) (PreH4 : (index < length)) (PreH5 : (1 <= style)) (PreH6 : (style <= 3)) (PreH7 : (1 <= repeats)) (PreH8 : (repeats <= 8)) (PreH9 : (1 <= direction)) (PreH10 : (direction <= 2)) (PreH11 : (0 <= length)) (PreH12 : (length <= 100)) (PreH13 : (0 <= index)) (PreH14 : (index <= length)) (PreH15 : (0 <= used)) (PreH16 : (used <= (192 * index ))),
  (IntArray.full input 100 source )
  **  (IntArray.full output used (ExpansionPrefix (style) (repeats) (direction) (source) (length) (index)) )
  **  (IntArray.undef_seg output used 19201 )
|--
  “ ((index + 1 ) < length) ”
  &&  “ (0 < index) ”
  &&  “ ((Znth index source 0) = 45) ”
  &&  “ (index < length) ”
  &&  “ (1 <= style) ”
  &&  “ (style <= 3) ”
  &&  “ (1 <= repeats) ”
  &&  “ (repeats <= 8) ”
  &&  “ (1 <= direction) ”
  &&  “ (direction <= 2) ”
  &&  “ (0 <= length) ”
  &&  “ (length <= 100) ”
  &&  “ (0 <= index) ”
  &&  “ (index <= length) ”
  &&  “ (0 <= used) ”
  &&  “ (used <= (192 * index )) ”
  &&  (((input + ((index + 1 ) * sizeof(INT)))) # Int  |-> (Znth (index + 1 ) source 0))
  **  (IntArray.missing_i input (index + 1 ) 0 100 source )
  **  (IntArray.full output used (ExpansionPrefix (style) (repeats) (direction) (source) (length) (index)) )
  **  (IntArray.undef_seg output used 19201 )
.

Definition expand_abbreviated_string_partial_solve_wit_4 :=
forall (source: (@list Z)) (style: Z) (repeats: Z) (direction: Z) (input: Z) (length: Z) (output: Z) (index: Z) (used: Z)  (PreH1 : ((index + 1 ) < length)) (PreH2 : (0 < index)) (PreH3 : ((Znth index source 0) = 45)) (PreH4 : (index < length)) (PreH5 : (1 <= style)) (PreH6 : (style <= 3)) (PreH7 : (1 <= repeats)) (PreH8 : (repeats <= 8)) (PreH9 : (1 <= direction)) (PreH10 : (direction <= 2)) (PreH11 : (0 <= length)) (PreH12 : (length <= 100)) (PreH13 : (0 <= index)) (PreH14 : (index <= length)) (PreH15 : (0 <= used)) (PreH16 : (used <= (192 * index ))),
  (IntArray.full input 100 source )
  **  (IntArray.full output used (ExpansionPrefix (style) (repeats) (direction) (source) (length) (index)) )
  **  (IntArray.undef_seg output used 19201 )
|--
  “ ((index + 1 ) < length) ”
  &&  “ (0 < index) ”
  &&  “ ((Znth index source 0) = 45) ”
  &&  “ (index < length) ”
  &&  “ (1 <= style) ”
  &&  “ (style <= 3) ”
  &&  “ (1 <= repeats) ”
  &&  “ (repeats <= 8) ”
  &&  “ (1 <= direction) ”
  &&  “ (direction <= 2) ”
  &&  “ (0 <= length) ”
  &&  “ (length <= 100) ”
  &&  “ (0 <= index) ”
  &&  “ (index <= length) ”
  &&  “ (0 <= used) ”
  &&  “ (used <= (192 * index )) ”
  &&  (IntArray.full input 100 source )
  **  (IntArray.full output used (ExpansionPrefix (style) (repeats) (direction) (source) (length) (index)) )
  **  (IntArray.undef_seg output used 19201 )
.

Definition expand_abbreviated_string_partial_solve_wit_5 :=
forall (source: (@list Z)) (style: Z) (repeats: Z) (direction: Z) (input: Z) (length: Z) (output: Z) (index: Z) (used: Z) (retval: Z)  (PreH1 : (retval = 1)) (PreH2 : (RangeExpandable (Znth (index - 1 ) source 0) (Znth (index + 1 ) source 0) )) (PreH3 : (48 <= (Znth (index - 1 ) source 0))) (PreH4 : ((Znth (index - 1 ) source 0) < (Znth (index + 1 ) source 0))) (PreH5 : ((Znth (index + 1 ) source 0) <= 122)) (PreH6 : (((Znth (index + 1 ) source 0) - (Znth (index - 1 ) source 0) ) <= 25)) (PreH7 : ((index + 1 ) < length)) (PreH8 : (0 < index)) (PreH9 : ((Znth index source 0) = 45)) (PreH10 : (index < length)) (PreH11 : (1 <= style)) (PreH12 : (style <= 3)) (PreH13 : (1 <= repeats)) (PreH14 : (repeats <= 8)) (PreH15 : (1 <= direction)) (PreH16 : (direction <= 2)) (PreH17 : (0 <= length)) (PreH18 : (length <= 100)) (PreH19 : (0 <= index)) (PreH20 : (index <= length)) (PreH21 : (0 <= used)) (PreH22 : (used <= (192 * index ))) (PreH23 : (retval <> 0)),
  (IntArray.full input 100 source )
  **  (IntArray.full output used (ExpansionPrefix (style) (repeats) (direction) (source) (length) (index)) )
  **  (IntArray.undef_seg output used 19201 )
|--
  “ (1 <= style) ”
  &&  “ (style <= 3) ”
  &&  “ (1 <= repeats) ”
  &&  “ (repeats <= 8) ”
  &&  “ (1 <= direction) ”
  &&  “ (direction <= 2) ”
  &&  “ (48 <= (Znth (index - 1 ) source 0)) ”
  &&  “ ((Znth (index - 1 ) source 0) < (Znth (index + 1 ) source 0)) ”
  &&  “ ((Znth (index + 1 ) source 0) <= 122) ”
  &&  “ (((Znth (index + 1 ) source 0) - (Znth (index - 1 ) source 0) ) <= 25) ”
  &&  “ (0 <= used) ”
  &&  “ ((used + 192 ) <= 19200) ”
  &&  “ (retval = 1) ”
  &&  “ (RangeExpandable (Znth (index - 1 ) source 0) (Znth (index + 1 ) source 0) ) ”
  &&  “ (48 <= (Znth (index - 1 ) source 0)) ”
  &&  “ ((Znth (index - 1 ) source 0) < (Znth (index + 1 ) source 0)) ”
  &&  “ ((Znth (index + 1 ) source 0) <= 122) ”
  &&  “ (((Znth (index + 1 ) source 0) - (Znth (index - 1 ) source 0) ) <= 25) ”
  &&  “ ((index + 1 ) < length) ”
  &&  “ (0 < index) ”
  &&  “ ((Znth index source 0) = 45) ”
  &&  “ (index < length) ”
  &&  “ (1 <= style) ”
  &&  “ (style <= 3) ”
  &&  “ (1 <= repeats) ”
  &&  “ (repeats <= 8) ”
  &&  “ (1 <= direction) ”
  &&  “ (direction <= 2) ”
  &&  “ (0 <= length) ”
  &&  “ (length <= 100) ”
  &&  “ (0 <= index) ”
  &&  “ (index <= length) ”
  &&  “ (0 <= used) ”
  &&  “ (used <= (192 * index )) ”
  &&  “ (retval <> 0) ”
  &&  (IntArray.full output used (ExpansionPrefix (style) (repeats) (direction) (source) (length) (index)) )
  **  (IntArray.undef_seg output used 19201 )
  **  (IntArray.full input 100 source )
.

Definition expand_abbreviated_string_partial_solve_wit_6 :=
forall (source: (@list Z)) (style: Z) (repeats: Z) (direction: Z) (input: Z) (length: Z) (output: Z) (index: Z) (used: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : ~((RangeExpandable (Znth (index - 1 ) source 0) (Znth (index + 1 ) source 0) ))) (PreH3 : ((index + 1 ) < length)) (PreH4 : (0 < index)) (PreH5 : ((Znth index source 0) = 45)) (PreH6 : (index < length)) (PreH7 : (1 <= style)) (PreH8 : (style <= 3)) (PreH9 : (1 <= repeats)) (PreH10 : (repeats <= 8)) (PreH11 : (1 <= direction)) (PreH12 : (direction <= 2)) (PreH13 : (0 <= length)) (PreH14 : (length <= 100)) (PreH15 : (0 <= index)) (PreH16 : (index <= length)) (PreH17 : (0 <= used)) (PreH18 : (used <= (192 * index ))) (PreH19 : (retval = 0)),
  (IntArray.full input 100 source )
  **  (IntArray.full output used (ExpansionPrefix (style) (repeats) (direction) (source) (length) (index)) )
  **  (IntArray.undef_seg output used 19201 )
|--
  “ (retval = 0) ”
  &&  “ ~((RangeExpandable (Znth (index - 1 ) source 0) (Znth (index + 1 ) source 0) )) ”
  &&  “ ((index + 1 ) < length) ”
  &&  “ (0 < index) ”
  &&  “ ((Znth index source 0) = 45) ”
  &&  “ (index < length) ”
  &&  “ (1 <= style) ”
  &&  “ (style <= 3) ”
  &&  “ (1 <= repeats) ”
  &&  “ (repeats <= 8) ”
  &&  “ (1 <= direction) ”
  &&  “ (direction <= 2) ”
  &&  “ (0 <= length) ”
  &&  “ (length <= 100) ”
  &&  “ (0 <= index) ”
  &&  “ (index <= length) ”
  &&  “ (0 <= used) ”
  &&  “ (used <= (192 * index )) ”
  &&  “ (retval = 0) ”
  &&  (((output + (used * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg output (used + 1 ) 19201 )
  **  (IntArray.full input 100 source )
  **  (IntArray.full output used (ExpansionPrefix (style) (repeats) (direction) (source) (length) (index)) )
.

Definition expand_abbreviated_string_partial_solve_wit_7 :=
forall (source: (@list Z)) (style: Z) (repeats: Z) (direction: Z) (input: Z) (length: Z) (output: Z) (index: Z) (used: Z)  (PreH1 : (0 >= index)) (PreH2 : ((Znth index source 0) = 45)) (PreH3 : (index < length)) (PreH4 : (1 <= style)) (PreH5 : (style <= 3)) (PreH6 : (1 <= repeats)) (PreH7 : (repeats <= 8)) (PreH8 : (1 <= direction)) (PreH9 : (direction <= 2)) (PreH10 : (0 <= length)) (PreH11 : (length <= 100)) (PreH12 : (0 <= index)) (PreH13 : (index <= length)) (PreH14 : (0 <= used)) (PreH15 : (used <= (192 * index ))),
  (IntArray.full input 100 source )
  **  (IntArray.full output used (ExpansionPrefix (style) (repeats) (direction) (source) (length) (index)) )
  **  (IntArray.undef_seg output used 19201 )
|--
  “ (0 >= index) ”
  &&  “ ((Znth index source 0) = 45) ”
  &&  “ (index < length) ”
  &&  “ (1 <= style) ”
  &&  “ (style <= 3) ”
  &&  “ (1 <= repeats) ”
  &&  “ (repeats <= 8) ”
  &&  “ (1 <= direction) ”
  &&  “ (direction <= 2) ”
  &&  “ (0 <= length) ”
  &&  “ (length <= 100) ”
  &&  “ (0 <= index) ”
  &&  “ (index <= length) ”
  &&  “ (0 <= used) ”
  &&  “ (used <= (192 * index )) ”
  &&  (((output + (used * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg output (used + 1 ) 19201 )
  **  (IntArray.full input 100 source )
  **  (IntArray.full output used (ExpansionPrefix (style) (repeats) (direction) (source) (length) (index)) )
.

Definition expand_abbreviated_string_partial_solve_wit_8 :=
forall (source: (@list Z)) (style: Z) (repeats: Z) (direction: Z) (input: Z) (length: Z) (output: Z) (index: Z) (used: Z)  (PreH1 : ((Znth index source 0) <> 45)) (PreH2 : (index < length)) (PreH3 : (1 <= style)) (PreH4 : (style <= 3)) (PreH5 : (1 <= repeats)) (PreH6 : (repeats <= 8)) (PreH7 : (1 <= direction)) (PreH8 : (direction <= 2)) (PreH9 : (0 <= length)) (PreH10 : (length <= 100)) (PreH11 : (0 <= index)) (PreH12 : (index <= length)) (PreH13 : (0 <= used)) (PreH14 : (used <= (192 * index ))),
  (IntArray.full input 100 source )
  **  (IntArray.full output used (ExpansionPrefix (style) (repeats) (direction) (source) (length) (index)) )
  **  (IntArray.undef_seg output used 19201 )
|--
  “ ((Znth index source 0) <> 45) ”
  &&  “ (index < length) ”
  &&  “ (1 <= style) ”
  &&  “ (style <= 3) ”
  &&  “ (1 <= repeats) ”
  &&  “ (repeats <= 8) ”
  &&  “ (1 <= direction) ”
  &&  “ (direction <= 2) ”
  &&  “ (0 <= length) ”
  &&  “ (length <= 100) ”
  &&  “ (0 <= index) ”
  &&  “ (index <= length) ”
  &&  “ (0 <= used) ”
  &&  “ (used <= (192 * index )) ”
  &&  (((output + (used * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg output (used + 1 ) 19201 )
  **  (IntArray.full input 100 source )
  **  (IntArray.full output used (ExpansionPrefix (style) (repeats) (direction) (source) (length) (index)) )
.

Definition expand_abbreviated_string_partial_solve_wit_9 :=
forall (source: (@list Z)) (style: Z) (repeats: Z) (direction: Z) (input: Z) (length: Z) (output: Z) (index: Z) (used: Z)  (PreH1 : ((index + 1 ) >= length)) (PreH2 : (0 < index)) (PreH3 : ((Znth index source 0) = 45)) (PreH4 : (index < length)) (PreH5 : (1 <= style)) (PreH6 : (style <= 3)) (PreH7 : (1 <= repeats)) (PreH8 : (repeats <= 8)) (PreH9 : (1 <= direction)) (PreH10 : (direction <= 2)) (PreH11 : (0 <= length)) (PreH12 : (length <= 100)) (PreH13 : (0 <= index)) (PreH14 : (index <= length)) (PreH15 : (0 <= used)) (PreH16 : (used <= (192 * index ))),
  (IntArray.full input 100 source )
  **  (IntArray.full output used (ExpansionPrefix (style) (repeats) (direction) (source) (length) (index)) )
  **  (IntArray.undef_seg output used 19201 )
|--
  “ ((index + 1 ) >= length) ”
  &&  “ (0 < index) ”
  &&  “ ((Znth index source 0) = 45) ”
  &&  “ (index < length) ”
  &&  “ (1 <= style) ”
  &&  “ (style <= 3) ”
  &&  “ (1 <= repeats) ”
  &&  “ (repeats <= 8) ”
  &&  “ (1 <= direction) ”
  &&  “ (direction <= 2) ”
  &&  “ (0 <= length) ”
  &&  “ (length <= 100) ”
  &&  “ (0 <= index) ”
  &&  “ (index <= length) ”
  &&  “ (0 <= used) ”
  &&  “ (used <= (192 * index )) ”
  &&  (((output + (used * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg output (used + 1 ) 19201 )
  **  (IntArray.full input 100 source )
  **  (IntArray.full output used (ExpansionPrefix (style) (repeats) (direction) (source) (length) (index)) )
.

Definition expand_abbreviated_string_partial_solve_wit_10 :=
forall (source: (@list Z)) (style: Z) (repeats: Z) (direction: Z) (input: Z) (length: Z) (output: Z) (index: Z) (used: Z)  (PreH1 : (index >= length)) (PreH2 : (1 <= style)) (PreH3 : (style <= 3)) (PreH4 : (1 <= repeats)) (PreH5 : (repeats <= 8)) (PreH6 : (1 <= direction)) (PreH7 : (direction <= 2)) (PreH8 : (0 <= length)) (PreH9 : (length <= 100)) (PreH10 : (0 <= index)) (PreH11 : (index <= length)) (PreH12 : (0 <= used)) (PreH13 : (used <= (192 * index ))),
  (IntArray.full input 100 source )
  **  (IntArray.full output used (ExpansionPrefix (style) (repeats) (direction) (source) (length) (index)) )
  **  (IntArray.undef_seg output used 19201 )
|--
  “ (index >= length) ”
  &&  “ (1 <= style) ”
  &&  “ (style <= 3) ”
  &&  “ (1 <= repeats) ”
  &&  “ (repeats <= 8) ”
  &&  “ (1 <= direction) ”
  &&  “ (direction <= 2) ”
  &&  “ (0 <= length) ”
  &&  “ (length <= 100) ”
  &&  “ (0 <= index) ”
  &&  “ (index <= length) ”
  &&  “ (0 <= used) ”
  &&  “ (used <= (192 * index )) ”
  &&  (((output + (used * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg output (used + 1 ) 19201 )
  **  (IntArray.full input 100 source )
  **  (IntArray.full output used (ExpansionPrefix (style) (repeats) (direction) (source) (length) (index)) )
.

Module Type VC_Correct.


Axiom proof_of_is_expandable_range_safety_wit_1 : is_expandable_range_safety_wit_1.
Axiom proof_of_is_expandable_range_safety_wit_2 : is_expandable_range_safety_wit_2.
Axiom proof_of_is_expandable_range_safety_wit_3 : is_expandable_range_safety_wit_3.
Axiom proof_of_is_expandable_range_safety_wit_4 : is_expandable_range_safety_wit_4.
Axiom proof_of_is_expandable_range_safety_wit_5 : is_expandable_range_safety_wit_5.
Axiom proof_of_is_expandable_range_safety_wit_6 : is_expandable_range_safety_wit_6.
Axiom proof_of_is_expandable_range_safety_wit_7 : is_expandable_range_safety_wit_7.
Axiom proof_of_is_expandable_range_safety_wit_8 : is_expandable_range_safety_wit_8.
Axiom proof_of_is_expandable_range_safety_wit_9 : is_expandable_range_safety_wit_9.
Axiom proof_of_is_expandable_range_safety_wit_10 : is_expandable_range_safety_wit_10.
Axiom proof_of_is_expandable_range_safety_wit_11 : is_expandable_range_safety_wit_11.
Axiom proof_of_is_expandable_range_safety_wit_12 : is_expandable_range_safety_wit_12.
Axiom proof_of_is_expandable_range_return_wit_1 : is_expandable_range_return_wit_1.
Axiom proof_of_is_expandable_range_return_wit_2 : is_expandable_range_return_wit_2.
Axiom proof_of_is_expandable_range_return_wit_3 : is_expandable_range_return_wit_3.
Axiom proof_of_is_expandable_range_return_wit_4 : is_expandable_range_return_wit_4.
Axiom proof_of_is_expandable_range_return_wit_5 : is_expandable_range_return_wit_5.
Axiom proof_of_is_expandable_range_return_wit_6 : is_expandable_range_return_wit_6.
Axiom proof_of_render_range_character_safety_wit_1 : render_range_character_safety_wit_1.
Axiom proof_of_render_range_character_safety_wit_2 : render_range_character_safety_wit_2.
Axiom proof_of_render_range_character_safety_wit_3 : render_range_character_safety_wit_3.
Axiom proof_of_render_range_character_safety_wit_4 : render_range_character_safety_wit_4.
Axiom proof_of_render_range_character_safety_wit_5 : render_range_character_safety_wit_5.
Axiom proof_of_render_range_character_safety_wit_6 : render_range_character_safety_wit_6.
Axiom proof_of_render_range_character_return_wit_1 : render_range_character_return_wit_1.
Axiom proof_of_render_range_character_return_wit_2 : render_range_character_return_wit_2.
Axiom proof_of_render_range_character_return_wit_3 : render_range_character_return_wit_3.
Axiom proof_of_render_range_character_return_wit_4 : render_range_character_return_wit_4.
Axiom proof_of_append_expanded_range_safety_wit_1 : append_expanded_range_safety_wit_1.
Axiom proof_of_append_expanded_range_safety_wit_2 : append_expanded_range_safety_wit_2.
Axiom proof_of_append_expanded_range_safety_wit_3 : append_expanded_range_safety_wit_3.
Axiom proof_of_append_expanded_range_safety_wit_4 : append_expanded_range_safety_wit_4.
Axiom proof_of_append_expanded_range_safety_wit_5 : append_expanded_range_safety_wit_5.
Axiom proof_of_append_expanded_range_safety_wit_6 : append_expanded_range_safety_wit_6.
Axiom proof_of_append_expanded_range_safety_wit_7 : append_expanded_range_safety_wit_7.
Axiom proof_of_append_expanded_range_safety_wit_8 : append_expanded_range_safety_wit_8.
Axiom proof_of_append_expanded_range_safety_wit_9 : append_expanded_range_safety_wit_9.
Axiom proof_of_append_expanded_range_safety_wit_10 : append_expanded_range_safety_wit_10.
Axiom proof_of_append_expanded_range_safety_wit_11 : append_expanded_range_safety_wit_11.
Axiom proof_of_append_expanded_range_safety_wit_12 : append_expanded_range_safety_wit_12.
Axiom proof_of_append_expanded_range_safety_wit_13 : append_expanded_range_safety_wit_13.
Axiom proof_of_append_expanded_range_safety_wit_14 : append_expanded_range_safety_wit_14.
Axiom proof_of_append_expanded_range_safety_wit_15 : append_expanded_range_safety_wit_15.
Axiom proof_of_append_expanded_range_safety_wit_16 : append_expanded_range_safety_wit_16.
Axiom proof_of_append_expanded_range_safety_wit_17 : append_expanded_range_safety_wit_17.
Axiom proof_of_append_expanded_range_safety_wit_18 : append_expanded_range_safety_wit_18.
Axiom proof_of_append_expanded_range_safety_wit_19 : append_expanded_range_safety_wit_19.
Axiom proof_of_append_expanded_range_entail_wit_1 : append_expanded_range_entail_wit_1.
Axiom proof_of_append_expanded_range_entail_wit_2_1 : append_expanded_range_entail_wit_2_1.
Axiom proof_of_append_expanded_range_entail_wit_2_2 : append_expanded_range_entail_wit_2_2.
Axiom proof_of_append_expanded_range_entail_wit_3 : append_expanded_range_entail_wit_3.
Axiom proof_of_append_expanded_range_entail_wit_4 : append_expanded_range_entail_wit_4.
Axiom proof_of_append_expanded_range_return_wit_1 : append_expanded_range_return_wit_1.
Axiom proof_of_append_expanded_range_partial_solve_wit_1 : append_expanded_range_partial_solve_wit_1.
Axiom proof_of_append_expanded_range_partial_solve_wit_2 : append_expanded_range_partial_solve_wit_2.
Axiom proof_of_append_expanded_range_partial_solve_wit_3 : append_expanded_range_partial_solve_wit_3.
Axiom proof_of_expand_abbreviated_string_safety_wit_1 : expand_abbreviated_string_safety_wit_1.
Axiom proof_of_expand_abbreviated_string_safety_wit_2 : expand_abbreviated_string_safety_wit_2.
Axiom proof_of_expand_abbreviated_string_safety_wit_3 : expand_abbreviated_string_safety_wit_3.
Axiom proof_of_expand_abbreviated_string_safety_wit_4 : expand_abbreviated_string_safety_wit_4.
Axiom proof_of_expand_abbreviated_string_safety_wit_5 : expand_abbreviated_string_safety_wit_5.
Axiom proof_of_expand_abbreviated_string_safety_wit_6 : expand_abbreviated_string_safety_wit_6.
Axiom proof_of_expand_abbreviated_string_safety_wit_7 : expand_abbreviated_string_safety_wit_7.
Axiom proof_of_expand_abbreviated_string_safety_wit_8 : expand_abbreviated_string_safety_wit_8.
Axiom proof_of_expand_abbreviated_string_safety_wit_9 : expand_abbreviated_string_safety_wit_9.
Axiom proof_of_expand_abbreviated_string_safety_wit_10 : expand_abbreviated_string_safety_wit_10.
Axiom proof_of_expand_abbreviated_string_safety_wit_11 : expand_abbreviated_string_safety_wit_11.
Axiom proof_of_expand_abbreviated_string_safety_wit_12 : expand_abbreviated_string_safety_wit_12.
Axiom proof_of_expand_abbreviated_string_safety_wit_13 : expand_abbreviated_string_safety_wit_13.
Axiom proof_of_expand_abbreviated_string_safety_wit_14 : expand_abbreviated_string_safety_wit_14.
Axiom proof_of_expand_abbreviated_string_safety_wit_15 : expand_abbreviated_string_safety_wit_15.
Axiom proof_of_expand_abbreviated_string_safety_wit_16 : expand_abbreviated_string_safety_wit_16.
Axiom proof_of_expand_abbreviated_string_safety_wit_17 : expand_abbreviated_string_safety_wit_17.
Axiom proof_of_expand_abbreviated_string_safety_wit_18 : expand_abbreviated_string_safety_wit_18.
Axiom proof_of_expand_abbreviated_string_safety_wit_19 : expand_abbreviated_string_safety_wit_19.
Axiom proof_of_expand_abbreviated_string_safety_wit_20 : expand_abbreviated_string_safety_wit_20.
Axiom proof_of_expand_abbreviated_string_safety_wit_21 : expand_abbreviated_string_safety_wit_21.
Axiom proof_of_expand_abbreviated_string_safety_wit_22 : expand_abbreviated_string_safety_wit_22.
Axiom proof_of_expand_abbreviated_string_safety_wit_23 : expand_abbreviated_string_safety_wit_23.
Axiom proof_of_expand_abbreviated_string_safety_wit_24 : expand_abbreviated_string_safety_wit_24.
Axiom proof_of_expand_abbreviated_string_safety_wit_25 : expand_abbreviated_string_safety_wit_25.
Axiom proof_of_expand_abbreviated_string_safety_wit_26 : expand_abbreviated_string_safety_wit_26.
Axiom proof_of_expand_abbreviated_string_safety_wit_27 : expand_abbreviated_string_safety_wit_27.
Axiom proof_of_expand_abbreviated_string_safety_wit_28 : expand_abbreviated_string_safety_wit_28.
Axiom proof_of_expand_abbreviated_string_safety_wit_29 : expand_abbreviated_string_safety_wit_29.
Axiom proof_of_expand_abbreviated_string_safety_wit_30 : expand_abbreviated_string_safety_wit_30.
Axiom proof_of_expand_abbreviated_string_safety_wit_31 : expand_abbreviated_string_safety_wit_31.
Axiom proof_of_expand_abbreviated_string_entail_wit_1 : expand_abbreviated_string_entail_wit_1.
Axiom proof_of_expand_abbreviated_string_entail_wit_2_1 : expand_abbreviated_string_entail_wit_2_1.
Axiom proof_of_expand_abbreviated_string_entail_wit_2_2 : expand_abbreviated_string_entail_wit_2_2.
Axiom proof_of_expand_abbreviated_string_entail_wit_3_1 : expand_abbreviated_string_entail_wit_3_1.
Axiom proof_of_expand_abbreviated_string_entail_wit_3_2 : expand_abbreviated_string_entail_wit_3_2.
Axiom proof_of_expand_abbreviated_string_entail_wit_4_1 : expand_abbreviated_string_entail_wit_4_1.
Axiom proof_of_expand_abbreviated_string_entail_wit_4_2 : expand_abbreviated_string_entail_wit_4_2.
Axiom proof_of_expand_abbreviated_string_entail_wit_4_3 : expand_abbreviated_string_entail_wit_4_3.
Axiom proof_of_expand_abbreviated_string_entail_wit_4_4 : expand_abbreviated_string_entail_wit_4_4.
Axiom proof_of_expand_abbreviated_string_entail_wit_4_5 : expand_abbreviated_string_entail_wit_4_5.
Axiom proof_of_expand_abbreviated_string_return_wit_1 : expand_abbreviated_string_return_wit_1.
Axiom proof_of_expand_abbreviated_string_partial_solve_wit_1 : expand_abbreviated_string_partial_solve_wit_1.
Axiom proof_of_expand_abbreviated_string_partial_solve_wit_2 : expand_abbreviated_string_partial_solve_wit_2.
Axiom proof_of_expand_abbreviated_string_partial_solve_wit_3 : expand_abbreviated_string_partial_solve_wit_3.
Axiom proof_of_expand_abbreviated_string_partial_solve_wit_4 : expand_abbreviated_string_partial_solve_wit_4.
Axiom proof_of_expand_abbreviated_string_partial_solve_wit_5 : expand_abbreviated_string_partial_solve_wit_5.
Axiom proof_of_expand_abbreviated_string_partial_solve_wit_6 : expand_abbreviated_string_partial_solve_wit_6.
Axiom proof_of_expand_abbreviated_string_partial_solve_wit_7 : expand_abbreviated_string_partial_solve_wit_7.
Axiom proof_of_expand_abbreviated_string_partial_solve_wit_8 : expand_abbreviated_string_partial_solve_wit_8.
Axiom proof_of_expand_abbreviated_string_partial_solve_wit_9 : expand_abbreviated_string_partial_solve_wit_9.
Axiom proof_of_expand_abbreviated_string_partial_solve_wit_10 : expand_abbreviated_string_partial_solve_wit_10.

End VC_Correct.
