From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.NOIP.y2011.P1003 Require Import p1003_c_program.
From SimpleC.EE.LLM_bench.NOIP.y2011.P1003 Require Import p1003_c_program_spec.
Import p1003_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2011.P1003.p1003_lib.
Local Open Scope sac_scope.

(*----- Function rectangle_covers -----*)

Definition rectangle_covers_safety_wit_1 :=
forall (left: Z) (bottom: Z) (width: Z) (height: Z) (x: Z) (y: Z)  (PreH1 : (x < left)) (PreH2 : (0 <= left)) (PreH3 : (left <= 100000)) (PreH4 : (0 <= bottom)) (PreH5 : (bottom <= 100000)) (PreH6 : (0 <= width)) (PreH7 : (width <= 100000)) (PreH8 : (0 <= height)) (PreH9 : (height <= 100000)),
  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "bottom" ) )) # Int  |-> bottom)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "height" ) )) # Int  |-> height)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition rectangle_covers_safety_wit_2 :=
forall (left: Z) (bottom: Z) (width: Z) (height: Z) (x: Z) (y: Z)  (PreH1 : (x >= left)) (PreH2 : (0 <= left)) (PreH3 : (left <= 100000)) (PreH4 : (0 <= bottom)) (PreH5 : (bottom <= 100000)) (PreH6 : (0 <= width)) (PreH7 : (width <= 100000)) (PreH8 : (0 <= height)) (PreH9 : (height <= 100000)),
  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "bottom" ) )) # Int  |-> bottom)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "height" ) )) # Int  |-> height)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
|--
  “ ((left + width ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (left + width )) ”
.

Definition rectangle_covers_safety_wit_3 :=
forall (left: Z) (bottom: Z) (width: Z) (height: Z) (x: Z) (y: Z)  (PreH1 : (x > (left + width ))) (PreH2 : (x >= left)) (PreH3 : (0 <= left)) (PreH4 : (left <= 100000)) (PreH5 : (0 <= bottom)) (PreH6 : (bottom <= 100000)) (PreH7 : (0 <= width)) (PreH8 : (width <= 100000)) (PreH9 : (0 <= height)) (PreH10 : (height <= 100000)),
  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "bottom" ) )) # Int  |-> bottom)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "height" ) )) # Int  |-> height)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition rectangle_covers_safety_wit_4 :=
forall (left: Z) (bottom: Z) (width: Z) (height: Z) (x: Z) (y: Z)  (PreH1 : (y < bottom)) (PreH2 : (x <= (left + width ))) (PreH3 : (x >= left)) (PreH4 : (0 <= left)) (PreH5 : (left <= 100000)) (PreH6 : (0 <= bottom)) (PreH7 : (bottom <= 100000)) (PreH8 : (0 <= width)) (PreH9 : (width <= 100000)) (PreH10 : (0 <= height)) (PreH11 : (height <= 100000)),
  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "bottom" ) )) # Int  |-> bottom)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "height" ) )) # Int  |-> height)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition rectangle_covers_safety_wit_5 :=
forall (left: Z) (bottom: Z) (width: Z) (height: Z) (x: Z) (y: Z)  (PreH1 : (y >= bottom)) (PreH2 : (x <= (left + width ))) (PreH3 : (x >= left)) (PreH4 : (0 <= left)) (PreH5 : (left <= 100000)) (PreH6 : (0 <= bottom)) (PreH7 : (bottom <= 100000)) (PreH8 : (0 <= width)) (PreH9 : (width <= 100000)) (PreH10 : (0 <= height)) (PreH11 : (height <= 100000)),
  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "bottom" ) )) # Int  |-> bottom)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "height" ) )) # Int  |-> height)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
|--
  “ ((bottom + height ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (bottom + height )) ”
.

Definition rectangle_covers_safety_wit_6 :=
forall (left: Z) (bottom: Z) (width: Z) (height: Z) (x: Z) (y: Z)  (PreH1 : (y > (bottom + height ))) (PreH2 : (y >= bottom)) (PreH3 : (x <= (left + width ))) (PreH4 : (x >= left)) (PreH5 : (0 <= left)) (PreH6 : (left <= 100000)) (PreH7 : (0 <= bottom)) (PreH8 : (bottom <= 100000)) (PreH9 : (0 <= width)) (PreH10 : (width <= 100000)) (PreH11 : (0 <= height)) (PreH12 : (height <= 100000)),
  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "bottom" ) )) # Int  |-> bottom)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "height" ) )) # Int  |-> height)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition rectangle_covers_safety_wit_7 :=
forall (left: Z) (bottom: Z) (width: Z) (height: Z) (x: Z) (y: Z)  (PreH1 : (y <= (bottom + height ))) (PreH2 : (y >= bottom)) (PreH3 : (x <= (left + width ))) (PreH4 : (x >= left)) (PreH5 : (0 <= left)) (PreH6 : (left <= 100000)) (PreH7 : (0 <= bottom)) (PreH8 : (bottom <= 100000)) (PreH9 : (0 <= width)) (PreH10 : (width <= 100000)) (PreH11 : (0 <= height)) (PreH12 : (height <= 100000)),
  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "bottom" ) )) # Int  |-> bottom)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "height" ) )) # Int  |-> height)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition rectangle_covers_return_wit_1 :=
(
forall (left: Z) (bottom: Z) (width: Z) (height: Z) (x: Z) (y: Z)  (PreH1 : (y <= (bottom + height ))) (PreH2 : (y >= bottom)) (PreH3 : (x <= (left + width ))) (PreH4 : (x >= left)) (PreH5 : (0 <= left)) (PreH6 : (left <= 100000)) (PreH7 : (0 <= bottom)) (PreH8 : (bottom <= 100000)) (PreH9 : (0 <= width)) (PreH10 : (width <= 100000)) (PreH11 : (0 <= height)) (PreH12 : (height <= 100000)),
  TT && emp 
|--
  “ (1 = 1) ”
  &&  “ (RectangleCovers left bottom width height x y ) ”
  &&  emp
) \/
(
forall (left: Z) (bottom: Z) (width: Z) (height: Z) (x: Z) (y: Z)  (PreH1 : (y <= (bottom + height ))) (PreH2 : (y >= bottom)) (PreH3 : (x <= (left + width ))) (PreH4 : (x >= left)) (PreH5 : (0 <= left)) (PreH6 : (left <= 100000)) (PreH7 : (0 <= bottom)) (PreH8 : (bottom <= 100000)) (PreH9 : (0 <= width)) (PreH10 : (width <= 100000)) (PreH11 : (0 <= height)) (PreH12 : (height <= 100000)),
  TT && emp 
|--
  “ (RectangleCovers left bottom width height x y ) ”
  &&  emp
).

Definition rectangle_covers_return_wit_1_split_goal_1 :=
forall (left: Z) (bottom: Z) (width: Z) (height: Z) (x: Z) (y: Z)  (PreH1 : (y <= (bottom + height ))) (PreH2 : (y >= bottom)) (PreH3 : (x <= (left + width ))) (PreH4 : (x >= left)) (PreH5 : (0 <= left)) (PreH6 : (left <= 100000)) (PreH7 : (0 <= bottom)) (PreH8 : (bottom <= 100000)) (PreH9 : (0 <= width)) (PreH10 : (width <= 100000)) (PreH11 : (0 <= height)) (PreH12 : (height <= 100000)),
  (RectangleCovers left bottom width height x y )
.

Definition rectangle_covers_return_wit_2 :=
(
forall (left: Z) (bottom: Z) (width: Z) (height: Z) (x: Z) (y: Z)  (PreH1 : (y > (bottom + height ))) (PreH2 : (y >= bottom)) (PreH3 : (x <= (left + width ))) (PreH4 : (x >= left)) (PreH5 : (0 <= left)) (PreH6 : (left <= 100000)) (PreH7 : (0 <= bottom)) (PreH8 : (bottom <= 100000)) (PreH9 : (0 <= width)) (PreH10 : (width <= 100000)) (PreH11 : (0 <= height)) (PreH12 : (height <= 100000)),
  TT && emp 
|--
  “ (0 = 0) ”
  &&  “ ~((RectangleCovers left bottom width height x y )) ”
  &&  emp
) \/
(
forall (left: Z) (bottom: Z) (width: Z) (height: Z) (x: Z) (y: Z)  (PreH1 : (y > (bottom + height ))) (PreH2 : (y >= bottom)) (PreH3 : (x <= (left + width ))) (PreH4 : (x >= left)) (PreH5 : (0 <= left)) (PreH6 : (left <= 100000)) (PreH7 : (0 <= bottom)) (PreH8 : (bottom <= 100000)) (PreH9 : (0 <= width)) (PreH10 : (width <= 100000)) (PreH11 : (0 <= height)) (PreH12 : (height <= 100000)),
  TT && emp 
|--
  “ ~((RectangleCovers left bottom width height x y )) ”
  &&  emp
).

Definition rectangle_covers_return_wit_2_split_goal_1 :=
forall (left: Z) (bottom: Z) (width: Z) (height: Z) (x: Z) (y: Z)  (PreH1 : (y > (bottom + height ))) (PreH2 : (y >= bottom)) (PreH3 : (x <= (left + width ))) (PreH4 : (x >= left)) (PreH5 : (0 <= left)) (PreH6 : (left <= 100000)) (PreH7 : (0 <= bottom)) (PreH8 : (bottom <= 100000)) (PreH9 : (0 <= width)) (PreH10 : (width <= 100000)) (PreH11 : (0 <= height)) (PreH12 : (height <= 100000)),
  ~((RectangleCovers left bottom width height x y ))
.

Definition rectangle_covers_return_wit_3 :=
(
forall (left: Z) (bottom: Z) (width: Z) (height: Z) (x: Z) (y: Z)  (PreH1 : (y < bottom)) (PreH2 : (x <= (left + width ))) (PreH3 : (x >= left)) (PreH4 : (0 <= left)) (PreH5 : (left <= 100000)) (PreH6 : (0 <= bottom)) (PreH7 : (bottom <= 100000)) (PreH8 : (0 <= width)) (PreH9 : (width <= 100000)) (PreH10 : (0 <= height)) (PreH11 : (height <= 100000)),
  TT && emp 
|--
  “ (0 = 0) ”
  &&  “ ~((RectangleCovers left bottom width height x y )) ”
  &&  emp
) \/
(
forall (left: Z) (bottom: Z) (width: Z) (height: Z) (x: Z) (y: Z)  (PreH1 : (y < bottom)) (PreH2 : (x <= (left + width ))) (PreH3 : (x >= left)) (PreH4 : (0 <= left)) (PreH5 : (left <= 100000)) (PreH6 : (0 <= bottom)) (PreH7 : (bottom <= 100000)) (PreH8 : (0 <= width)) (PreH9 : (width <= 100000)) (PreH10 : (0 <= height)) (PreH11 : (height <= 100000)),
  TT && emp 
|--
  “ ~((RectangleCovers left bottom width height x y )) ”
  &&  emp
).

Definition rectangle_covers_return_wit_3_split_goal_1 :=
forall (left: Z) (bottom: Z) (width: Z) (height: Z) (x: Z) (y: Z)  (PreH1 : (y < bottom)) (PreH2 : (x <= (left + width ))) (PreH3 : (x >= left)) (PreH4 : (0 <= left)) (PreH5 : (left <= 100000)) (PreH6 : (0 <= bottom)) (PreH7 : (bottom <= 100000)) (PreH8 : (0 <= width)) (PreH9 : (width <= 100000)) (PreH10 : (0 <= height)) (PreH11 : (height <= 100000)),
  ~((RectangleCovers left bottom width height x y ))
.

Definition rectangle_covers_return_wit_4 :=
(
forall (left: Z) (bottom: Z) (width: Z) (height: Z) (x: Z) (y: Z)  (PreH1 : (x > (left + width ))) (PreH2 : (x >= left)) (PreH3 : (0 <= left)) (PreH4 : (left <= 100000)) (PreH5 : (0 <= bottom)) (PreH6 : (bottom <= 100000)) (PreH7 : (0 <= width)) (PreH8 : (width <= 100000)) (PreH9 : (0 <= height)) (PreH10 : (height <= 100000)),
  TT && emp 
|--
  “ (0 = 0) ”
  &&  “ ~((RectangleCovers left bottom width height x y )) ”
  &&  emp
) \/
(
forall (left: Z) (bottom: Z) (width: Z) (height: Z) (x: Z) (y: Z)  (PreH1 : (x > (left + width ))) (PreH2 : (x >= left)) (PreH3 : (0 <= left)) (PreH4 : (left <= 100000)) (PreH5 : (0 <= bottom)) (PreH6 : (bottom <= 100000)) (PreH7 : (0 <= width)) (PreH8 : (width <= 100000)) (PreH9 : (0 <= height)) (PreH10 : (height <= 100000)),
  TT && emp 
|--
  “ ~((RectangleCovers left bottom width height x y )) ”
  &&  emp
).

Definition rectangle_covers_return_wit_4_split_goal_1 :=
forall (left: Z) (bottom: Z) (width: Z) (height: Z) (x: Z) (y: Z)  (PreH1 : (x > (left + width ))) (PreH2 : (x >= left)) (PreH3 : (0 <= left)) (PreH4 : (left <= 100000)) (PreH5 : (0 <= bottom)) (PreH6 : (bottom <= 100000)) (PreH7 : (0 <= width)) (PreH8 : (width <= 100000)) (PreH9 : (0 <= height)) (PreH10 : (height <= 100000)),
  ~((RectangleCovers left bottom width height x y ))
.

Definition rectangle_covers_return_wit_5 :=
(
forall (left: Z) (bottom: Z) (width: Z) (height: Z) (x: Z) (y: Z)  (PreH1 : (x < left)) (PreH2 : (0 <= left)) (PreH3 : (left <= 100000)) (PreH4 : (0 <= bottom)) (PreH5 : (bottom <= 100000)) (PreH6 : (0 <= width)) (PreH7 : (width <= 100000)) (PreH8 : (0 <= height)) (PreH9 : (height <= 100000)),
  TT && emp 
|--
  “ (0 = 0) ”
  &&  “ ~((RectangleCovers left bottom width height x y )) ”
  &&  emp
) \/
(
forall (left: Z) (bottom: Z) (width: Z) (height: Z) (x: Z) (y: Z)  (PreH1 : (x < left)) (PreH2 : (0 <= left)) (PreH3 : (left <= 100000)) (PreH4 : (0 <= bottom)) (PreH5 : (bottom <= 100000)) (PreH6 : (0 <= width)) (PreH7 : (width <= 100000)) (PreH8 : (0 <= height)) (PreH9 : (height <= 100000)),
  TT && emp 
|--
  “ ~((RectangleCovers left bottom width height x y )) ”
  &&  emp
).

Definition rectangle_covers_return_wit_5_split_goal_1 :=
forall (left: Z) (bottom: Z) (width: Z) (height: Z) (x: Z) (y: Z)  (PreH1 : (x < left)) (PreH2 : (0 <= left)) (PreH3 : (left <= 100000)) (PreH4 : (0 <= bottom)) (PreH5 : (bottom <= 100000)) (PreH6 : (0 <= width)) (PreH7 : (width <= 100000)) (PreH8 : (0 <= height)) (PreH9 : (height <= 100000)),
  ~((RectangleCovers left bottom width height x y ))
.

(*----- Function top_carpet -----*)

Definition top_carpet_safety_wit_1 :=
forall (left_values: (@list Z)) (bottom_values: (@list Z)) (width_values: (@list Z)) (height_values: (@list Z)) (count: Z) (left: Z) (bottom: Z) (width: Z) (height: Z) (x: Z) (y: Z) (index: Z)  (PreH1 : (0 <= count)) (PreH2 : (count <= 10000)) (PreH3 : (0 <= index)) (PreH4 : (index <= count)) (PreH5 : (((@Zlength Z) (left_values)) = count)) (PreH6 : (((@Zlength Z) (bottom_values)) = count)) (PreH7 : (((@Zlength Z) (width_values)) = count)) (PreH8 : (((@Zlength Z) (height_values)) = count)) (PreH9 : (CoordinateList left_values )) (PreH10 : (CoordinateList bottom_values )) (PreH11 : (CoordinateList width_values )) (PreH12 : (CoordinateList height_values )) (PreH13 : (UncoveredSuffix left_values bottom_values width_values height_values index x y )),
  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "bottom" ) )) # Ptr  |-> bottom)
  **  ((( &( "width" ) )) # Ptr  |-> width)
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  (IntArray.full left count left_values )
  **  (IntArray.full bottom count bottom_values )
  **  (IntArray.full width count width_values )
  **  (IntArray.full height count height_values )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition top_carpet_safety_wit_2 :=
forall (left_values: (@list Z)) (bottom_values: (@list Z)) (width_values: (@list Z)) (height_values: (@list Z)) (count: Z) (left: Z) (bottom: Z) (width: Z) (height: Z) (x: Z) (y: Z) (index: Z)  (PreH1 : (index > 0)) (PreH2 : (0 <= count)) (PreH3 : (count <= 10000)) (PreH4 : (0 <= index)) (PreH5 : (index <= count)) (PreH6 : (((@Zlength Z) (left_values)) = count)) (PreH7 : (((@Zlength Z) (bottom_values)) = count)) (PreH8 : (((@Zlength Z) (width_values)) = count)) (PreH9 : (((@Zlength Z) (height_values)) = count)) (PreH10 : (CoordinateList left_values )) (PreH11 : (CoordinateList bottom_values )) (PreH12 : (CoordinateList width_values )) (PreH13 : (CoordinateList height_values )) (PreH14 : (UncoveredSuffix left_values bottom_values width_values height_values index x y )),
  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "bottom" ) )) # Ptr  |-> bottom)
  **  ((( &( "width" ) )) # Ptr  |-> width)
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  (IntArray.full left count left_values )
  **  (IntArray.full bottom count bottom_values )
  **  (IntArray.full width count width_values )
  **  (IntArray.full height count height_values )
|--
  “ ((index - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (index - 1 )) ”
.

Definition top_carpet_safety_wit_3 :=
forall (left_values: (@list Z)) (bottom_values: (@list Z)) (width_values: (@list Z)) (height_values: (@list Z)) (count: Z) (left: Z) (bottom: Z) (width: Z) (height: Z) (x: Z) (y: Z) (index: Z)  (PreH1 : (index > 0)) (PreH2 : (0 <= count)) (PreH3 : (count <= 10000)) (PreH4 : (0 <= index)) (PreH5 : (index <= count)) (PreH6 : (((@Zlength Z) (left_values)) = count)) (PreH7 : (((@Zlength Z) (bottom_values)) = count)) (PreH8 : (((@Zlength Z) (width_values)) = count)) (PreH9 : (((@Zlength Z) (height_values)) = count)) (PreH10 : (CoordinateList left_values )) (PreH11 : (CoordinateList bottom_values )) (PreH12 : (CoordinateList width_values )) (PreH13 : (CoordinateList height_values )) (PreH14 : (UncoveredSuffix left_values bottom_values width_values height_values index x y )),
  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "bottom" ) )) # Ptr  |-> bottom)
  **  ((( &( "width" ) )) # Ptr  |-> width)
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  (IntArray.full left count left_values )
  **  (IntArray.full bottom count bottom_values )
  **  (IntArray.full width count width_values )
  **  (IntArray.full height count height_values )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition top_carpet_safety_wit_4 :=
forall (left_values: (@list Z)) (bottom_values: (@list Z)) (width_values: (@list Z)) (height_values: (@list Z)) (count: Z) (left: Z) (bottom: Z) (width: Z) (height: Z) (x: Z) (y: Z) (index: Z) (retval: Z)  (PreH1 : (retval = 1)) (PreH2 : (RectangleCovers (Znth (index - 1 ) left_values 0) (Znth (index - 1 ) bottom_values 0) (Znth (index - 1 ) width_values 0) (Znth (index - 1 ) height_values 0) x y )) (PreH3 : (index > 0)) (PreH4 : (0 <= count)) (PreH5 : (count <= 10000)) (PreH6 : (0 <= index)) (PreH7 : (index <= count)) (PreH8 : (((@Zlength Z) (left_values)) = count)) (PreH9 : (((@Zlength Z) (bottom_values)) = count)) (PreH10 : (((@Zlength Z) (width_values)) = count)) (PreH11 : (((@Zlength Z) (height_values)) = count)) (PreH12 : (CoordinateList left_values )) (PreH13 : (CoordinateList bottom_values )) (PreH14 : (CoordinateList width_values )) (PreH15 : (CoordinateList height_values )) (PreH16 : (UncoveredSuffix left_values bottom_values width_values height_values index x y )),
  (IntArray.full height count height_values )
  **  (IntArray.full width count width_values )
  **  (IntArray.full bottom count bottom_values )
  **  (IntArray.full left count left_values )
  **  ((( &( "covered" ) )) # Int  |-> retval)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "bottom" ) )) # Ptr  |-> bottom)
  **  ((( &( "width" ) )) # Ptr  |-> width)
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "index" ) )) # Int  |-> (index - 1 ))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition top_carpet_safety_wit_5 :=
forall (left_values: (@list Z)) (bottom_values: (@list Z)) (width_values: (@list Z)) (height_values: (@list Z)) (count: Z) (left: Z) (bottom: Z) (width: Z) (height: Z) (x: Z) (y: Z) (index: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : ~((RectangleCovers (Znth (index - 1 ) left_values 0) (Znth (index - 1 ) bottom_values 0) (Znth (index - 1 ) width_values 0) (Znth (index - 1 ) height_values 0) x y ))) (PreH3 : (index > 0)) (PreH4 : (0 <= count)) (PreH5 : (count <= 10000)) (PreH6 : (0 <= index)) (PreH7 : (index <= count)) (PreH8 : (((@Zlength Z) (left_values)) = count)) (PreH9 : (((@Zlength Z) (bottom_values)) = count)) (PreH10 : (((@Zlength Z) (width_values)) = count)) (PreH11 : (((@Zlength Z) (height_values)) = count)) (PreH12 : (CoordinateList left_values )) (PreH13 : (CoordinateList bottom_values )) (PreH14 : (CoordinateList width_values )) (PreH15 : (CoordinateList height_values )) (PreH16 : (UncoveredSuffix left_values bottom_values width_values height_values index x y )),
  (IntArray.full height count height_values )
  **  (IntArray.full width count width_values )
  **  (IntArray.full bottom count bottom_values )
  **  (IntArray.full left count left_values )
  **  ((( &( "covered" ) )) # Int  |-> retval)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "bottom" ) )) # Ptr  |-> bottom)
  **  ((( &( "width" ) )) # Ptr  |-> width)
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "index" ) )) # Int  |-> (index - 1 ))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition top_carpet_safety_wit_6 :=
forall (left_values: (@list Z)) (bottom_values: (@list Z)) (width_values: (@list Z)) (height_values: (@list Z)) (count: Z) (left: Z) (bottom: Z) (width: Z) (height: Z) (x: Z) (y: Z) (index: Z) (retval: Z)  (PreH1 : (retval <> 1)) (PreH2 : (retval = 1)) (PreH3 : (RectangleCovers (Znth (index - 1 ) left_values 0) (Znth (index - 1 ) bottom_values 0) (Znth (index - 1 ) width_values 0) (Znth (index - 1 ) height_values 0) x y )) (PreH4 : (index > 0)) (PreH5 : (0 <= count)) (PreH6 : (count <= 10000)) (PreH7 : (0 <= index)) (PreH8 : (index <= count)) (PreH9 : (((@Zlength Z) (left_values)) = count)) (PreH10 : (((@Zlength Z) (bottom_values)) = count)) (PreH11 : (((@Zlength Z) (width_values)) = count)) (PreH12 : (((@Zlength Z) (height_values)) = count)) (PreH13 : (CoordinateList left_values )) (PreH14 : (CoordinateList bottom_values )) (PreH15 : (CoordinateList width_values )) (PreH16 : (CoordinateList height_values )) (PreH17 : (UncoveredSuffix left_values bottom_values width_values height_values index x y )),
  (IntArray.full height count height_values )
  **  (IntArray.full width count width_values )
  **  (IntArray.full bottom count bottom_values )
  **  (IntArray.full left count left_values )
  **  ((( &( "covered" ) )) # Int  |-> retval)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "bottom" ) )) # Ptr  |-> bottom)
  **  ((( &( "width" ) )) # Ptr  |-> width)
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "index" ) )) # Int  |-> (index - 1 ))
|--
  “ False ”
.

Definition top_carpet_safety_wit_7 :=
forall (left_values: (@list Z)) (bottom_values: (@list Z)) (width_values: (@list Z)) (height_values: (@list Z)) (count: Z) (left: Z) (bottom: Z) (width: Z) (height: Z) (x: Z) (y: Z) (index: Z) (retval: Z)  (PreH1 : (retval = 1)) (PreH2 : (retval = 0)) (PreH3 : ~((RectangleCovers (Znth (index - 1 ) left_values 0) (Znth (index - 1 ) bottom_values 0) (Znth (index - 1 ) width_values 0) (Znth (index - 1 ) height_values 0) x y ))) (PreH4 : (index > 0)) (PreH5 : (0 <= count)) (PreH6 : (count <= 10000)) (PreH7 : (0 <= index)) (PreH8 : (index <= count)) (PreH9 : (((@Zlength Z) (left_values)) = count)) (PreH10 : (((@Zlength Z) (bottom_values)) = count)) (PreH11 : (((@Zlength Z) (width_values)) = count)) (PreH12 : (((@Zlength Z) (height_values)) = count)) (PreH13 : (CoordinateList left_values )) (PreH14 : (CoordinateList bottom_values )) (PreH15 : (CoordinateList width_values )) (PreH16 : (CoordinateList height_values )) (PreH17 : (UncoveredSuffix left_values bottom_values width_values height_values index x y )),
  (IntArray.full height count height_values )
  **  (IntArray.full width count width_values )
  **  (IntArray.full bottom count bottom_values )
  **  (IntArray.full left count left_values )
  **  ((( &( "covered" ) )) # Int  |-> retval)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "bottom" ) )) # Ptr  |-> bottom)
  **  ((( &( "width" ) )) # Ptr  |-> width)
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "index" ) )) # Int  |-> (index - 1 ))
|--
  “ False ”
.

Definition top_carpet_safety_wit_8 :=
forall (left_values: (@list Z)) (bottom_values: (@list Z)) (width_values: (@list Z)) (height_values: (@list Z)) (count: Z) (left: Z) (bottom: Z) (width: Z) (height: Z) (x: Z) (y: Z) (index: Z) (retval: Z)  (PreH1 : (retval = 1)) (PreH2 : (retval = 1)) (PreH3 : (RectangleCovers (Znth (index - 1 ) left_values 0) (Znth (index - 1 ) bottom_values 0) (Znth (index - 1 ) width_values 0) (Znth (index - 1 ) height_values 0) x y )) (PreH4 : (index > 0)) (PreH5 : (0 <= count)) (PreH6 : (count <= 10000)) (PreH7 : (0 <= index)) (PreH8 : (index <= count)) (PreH9 : (((@Zlength Z) (left_values)) = count)) (PreH10 : (((@Zlength Z) (bottom_values)) = count)) (PreH11 : (((@Zlength Z) (width_values)) = count)) (PreH12 : (((@Zlength Z) (height_values)) = count)) (PreH13 : (CoordinateList left_values )) (PreH14 : (CoordinateList bottom_values )) (PreH15 : (CoordinateList width_values )) (PreH16 : (CoordinateList height_values )) (PreH17 : (UncoveredSuffix left_values bottom_values width_values height_values index x y )),
  (IntArray.full height count height_values )
  **  (IntArray.full width count width_values )
  **  (IntArray.full bottom count bottom_values )
  **  (IntArray.full left count left_values )
  **  ((( &( "covered" ) )) # Int  |-> retval)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "bottom" ) )) # Ptr  |-> bottom)
  **  ((( &( "width" ) )) # Ptr  |-> width)
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "index" ) )) # Int  |-> (index - 1 ))
|--
  “ (((index - 1 ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((index - 1 ) + 1 )) ”
.

Definition top_carpet_safety_wit_9 :=
forall (left_values: (@list Z)) (bottom_values: (@list Z)) (width_values: (@list Z)) (height_values: (@list Z)) (count: Z) (left: Z) (bottom: Z) (width: Z) (height: Z) (x: Z) (y: Z) (index: Z) (retval: Z)  (PreH1 : (retval = 1)) (PreH2 : (retval = 1)) (PreH3 : (RectangleCovers (Znth (index - 1 ) left_values 0) (Znth (index - 1 ) bottom_values 0) (Znth (index - 1 ) width_values 0) (Znth (index - 1 ) height_values 0) x y )) (PreH4 : (index > 0)) (PreH5 : (0 <= count)) (PreH6 : (count <= 10000)) (PreH7 : (0 <= index)) (PreH8 : (index <= count)) (PreH9 : (((@Zlength Z) (left_values)) = count)) (PreH10 : (((@Zlength Z) (bottom_values)) = count)) (PreH11 : (((@Zlength Z) (width_values)) = count)) (PreH12 : (((@Zlength Z) (height_values)) = count)) (PreH13 : (CoordinateList left_values )) (PreH14 : (CoordinateList bottom_values )) (PreH15 : (CoordinateList width_values )) (PreH16 : (CoordinateList height_values )) (PreH17 : (UncoveredSuffix left_values bottom_values width_values height_values index x y )),
  (IntArray.full height count height_values )
  **  (IntArray.full width count width_values )
  **  (IntArray.full bottom count bottom_values )
  **  (IntArray.full left count left_values )
  **  ((( &( "covered" ) )) # Int  |-> retval)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "bottom" ) )) # Ptr  |-> bottom)
  **  ((( &( "width" ) )) # Ptr  |-> width)
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "index" ) )) # Int  |-> (index - 1 ))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition top_carpet_safety_wit_10 :=
forall (left_values: (@list Z)) (bottom_values: (@list Z)) (width_values: (@list Z)) (height_values: (@list Z)) (count: Z) (left: Z) (bottom: Z) (width: Z) (height: Z) (x: Z) (y: Z) (index: Z)  (PreH1 : (index <= 0)) (PreH2 : (0 <= count)) (PreH3 : (count <= 10000)) (PreH4 : (0 <= index)) (PreH5 : (index <= count)) (PreH6 : (((@Zlength Z) (left_values)) = count)) (PreH7 : (((@Zlength Z) (bottom_values)) = count)) (PreH8 : (((@Zlength Z) (width_values)) = count)) (PreH9 : (((@Zlength Z) (height_values)) = count)) (PreH10 : (CoordinateList left_values )) (PreH11 : (CoordinateList bottom_values )) (PreH12 : (CoordinateList width_values )) (PreH13 : (CoordinateList height_values )) (PreH14 : (UncoveredSuffix left_values bottom_values width_values height_values index x y )),
  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "bottom" ) )) # Ptr  |-> bottom)
  **  ((( &( "width" ) )) # Ptr  |-> width)
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  (IntArray.full left count left_values )
  **  (IntArray.full bottom count bottom_values )
  **  (IntArray.full width count width_values )
  **  (IntArray.full height count height_values )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition top_carpet_safety_wit_11 :=
forall (left_values: (@list Z)) (bottom_values: (@list Z)) (width_values: (@list Z)) (height_values: (@list Z)) (count: Z) (left: Z) (bottom: Z) (width: Z) (height: Z) (x: Z) (y: Z) (index: Z)  (PreH1 : (index <= 0)) (PreH2 : (0 <= count)) (PreH3 : (count <= 10000)) (PreH4 : (0 <= index)) (PreH5 : (index <= count)) (PreH6 : (((@Zlength Z) (left_values)) = count)) (PreH7 : (((@Zlength Z) (bottom_values)) = count)) (PreH8 : (((@Zlength Z) (width_values)) = count)) (PreH9 : (((@Zlength Z) (height_values)) = count)) (PreH10 : (CoordinateList left_values )) (PreH11 : (CoordinateList bottom_values )) (PreH12 : (CoordinateList width_values )) (PreH13 : (CoordinateList height_values )) (PreH14 : (UncoveredSuffix left_values bottom_values width_values height_values index x y )),
  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "bottom" ) )) # Ptr  |-> bottom)
  **  ((( &( "width" ) )) # Ptr  |-> width)
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  (IntArray.full left count left_values )
  **  (IntArray.full bottom count bottom_values )
  **  (IntArray.full width count width_values )
  **  (IntArray.full height count height_values )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition top_carpet_entail_wit_1 :=
(
forall (left_values: (@list Z)) (bottom_values: (@list Z)) (width_values: (@list Z)) (height_values: (@list Z)) (count: Z) (left: Z) (bottom: Z) (width: Z) (height: Z) (x: Z) (y: Z)  (PreH1 : (0 <= count)) (PreH2 : (count <= 10000)) (PreH3 : (((@Zlength Z) (left_values)) = count)) (PreH4 : (((@Zlength Z) (bottom_values)) = count)) (PreH5 : (((@Zlength Z) (width_values)) = count)) (PreH6 : (((@Zlength Z) (height_values)) = count)) (PreH7 : (CoordinateList left_values )) (PreH8 : (CoordinateList bottom_values )) (PreH9 : (CoordinateList width_values )) (PreH10 : (CoordinateList height_values )),
  (IntArray.full left count left_values )
  **  (IntArray.full bottom count bottom_values )
  **  (IntArray.full width count width_values )
  **  (IntArray.full height count height_values )
|--
  “ (0 <= count) ”
  &&  “ (count <= 10000) ”
  &&  “ (0 <= count) ”
  &&  “ (count <= count) ”
  &&  “ (((@Zlength Z) (left_values)) = count) ”
  &&  “ (((@Zlength Z) (bottom_values)) = count) ”
  &&  “ (((@Zlength Z) (width_values)) = count) ”
  &&  “ (((@Zlength Z) (height_values)) = count) ”
  &&  “ (CoordinateList left_values ) ”
  &&  “ (CoordinateList bottom_values ) ”
  &&  “ (CoordinateList width_values ) ”
  &&  “ (CoordinateList height_values ) ”
  &&  “ (UncoveredSuffix left_values bottom_values width_values height_values count x y ) ”
  &&  (IntArray.full left count left_values )
  **  (IntArray.full bottom count bottom_values )
  **  (IntArray.full width count width_values )
  **  (IntArray.full height count height_values )
) \/
(
forall (left_values: (@list Z)) (bottom_values: (@list Z)) (width_values: (@list Z)) (height_values: (@list Z)) (count: Z) (x: Z) (y: Z)  (PreH1 : (0 <= count)) (PreH2 : (count <= 10000)) (PreH3 : (((@Zlength Z) (left_values)) = count)) (PreH4 : (((@Zlength Z) (bottom_values)) = count)) (PreH5 : (((@Zlength Z) (width_values)) = count)) (PreH6 : (((@Zlength Z) (height_values)) = count)) (PreH7 : (CoordinateList left_values )) (PreH8 : (CoordinateList bottom_values )) (PreH9 : (CoordinateList width_values )) (PreH10 : (CoordinateList height_values )),
  TT && emp 
|--
  “ (UncoveredSuffix left_values bottom_values width_values height_values count x y ) ”
  &&  emp
).

Definition top_carpet_entail_wit_1_split_goal_1 :=
forall (left_values: (@list Z)) (bottom_values: (@list Z)) (width_values: (@list Z)) (height_values: (@list Z)) (count: Z) (x: Z) (y: Z)  (PreH1 : (0 <= count)) (PreH2 : (count <= 10000)) (PreH3 : (((@Zlength Z) (left_values)) = count)) (PreH4 : (((@Zlength Z) (bottom_values)) = count)) (PreH5 : (((@Zlength Z) (width_values)) = count)) (PreH6 : (((@Zlength Z) (height_values)) = count)) (PreH7 : (CoordinateList left_values )) (PreH8 : (CoordinateList bottom_values )) (PreH9 : (CoordinateList width_values )) (PreH10 : (CoordinateList height_values )),
  (UncoveredSuffix left_values bottom_values width_values height_values count x y )
.

Definition top_carpet_entail_wit_2 :=
(
forall (left_values: (@list Z)) (bottom_values: (@list Z)) (width_values: (@list Z)) (height_values: (@list Z)) (count: Z) (left: Z) (bottom: Z) (width: Z) (height: Z) (x: Z) (y: Z) (index: Z) (retval: Z)  (PreH1 : (retval <> 1)) (PreH2 : (retval = 0)) (PreH3 : ~((RectangleCovers (Znth (index - 1 ) left_values 0) (Znth (index - 1 ) bottom_values 0) (Znth (index - 1 ) width_values 0) (Znth (index - 1 ) height_values 0) x y ))) (PreH4 : (index > 0)) (PreH5 : (0 <= count)) (PreH6 : (count <= 10000)) (PreH7 : (0 <= index)) (PreH8 : (index <= count)) (PreH9 : (((@Zlength Z) (left_values)) = count)) (PreH10 : (((@Zlength Z) (bottom_values)) = count)) (PreH11 : (((@Zlength Z) (width_values)) = count)) (PreH12 : (((@Zlength Z) (height_values)) = count)) (PreH13 : (CoordinateList left_values )) (PreH14 : (CoordinateList bottom_values )) (PreH15 : (CoordinateList width_values )) (PreH16 : (CoordinateList height_values )) (PreH17 : (UncoveredSuffix left_values bottom_values width_values height_values index x y )),
  (IntArray.full height count height_values )
  **  (IntArray.full width count width_values )
  **  (IntArray.full bottom count bottom_values )
  **  (IntArray.full left count left_values )
|--
  “ (0 <= count) ”
  &&  “ (count <= 10000) ”
  &&  “ (0 <= (index - 1 )) ”
  &&  “ ((index - 1 ) <= count) ”
  &&  “ (((@Zlength Z) (left_values)) = count) ”
  &&  “ (((@Zlength Z) (bottom_values)) = count) ”
  &&  “ (((@Zlength Z) (width_values)) = count) ”
  &&  “ (((@Zlength Z) (height_values)) = count) ”
  &&  “ (CoordinateList left_values ) ”
  &&  “ (CoordinateList bottom_values ) ”
  &&  “ (CoordinateList width_values ) ”
  &&  “ (CoordinateList height_values ) ”
  &&  “ (UncoveredSuffix left_values bottom_values width_values height_values (index - 1 ) x y ) ”
  &&  (IntArray.full left count left_values )
  **  (IntArray.full bottom count bottom_values )
  **  (IntArray.full width count width_values )
  **  (IntArray.full height count height_values )
) \/
(
forall (left_values: (@list Z)) (bottom_values: (@list Z)) (width_values: (@list Z)) (height_values: (@list Z)) (count: Z) (x: Z) (y: Z) (index: Z) (retval: Z)  (PreH1 : (retval <> 1)) (PreH2 : (retval = 0)) (PreH3 : ~((RectangleCovers (Znth (index - 1 ) left_values 0) (Znth (index - 1 ) bottom_values 0) (Znth (index - 1 ) width_values 0) (Znth (index - 1 ) height_values 0) x y ))) (PreH4 : (index > 0)) (PreH5 : (0 <= count)) (PreH6 : (count <= 10000)) (PreH7 : (0 <= index)) (PreH8 : (index <= count)) (PreH9 : (((@Zlength Z) (left_values)) = count)) (PreH10 : (((@Zlength Z) (bottom_values)) = count)) (PreH11 : (((@Zlength Z) (width_values)) = count)) (PreH12 : (((@Zlength Z) (height_values)) = count)) (PreH13 : (CoordinateList left_values )) (PreH14 : (CoordinateList bottom_values )) (PreH15 : (CoordinateList width_values )) (PreH16 : (CoordinateList height_values )) (PreH17 : (UncoveredSuffix left_values bottom_values width_values height_values index x y )),
  TT && emp 
|--
  “ (UncoveredSuffix left_values bottom_values width_values height_values (index - 1 ) x y ) ”
  &&  emp
).

Definition top_carpet_entail_wit_2_split_goal_1 :=
forall (left_values: (@list Z)) (bottom_values: (@list Z)) (width_values: (@list Z)) (height_values: (@list Z)) (count: Z) (x: Z) (y: Z) (index: Z) (retval: Z)  (PreH1 : (retval <> 1)) (PreH2 : (retval = 0)) (PreH3 : ~((RectangleCovers (Znth (index - 1 ) left_values 0) (Znth (index - 1 ) bottom_values 0) (Znth (index - 1 ) width_values 0) (Znth (index - 1 ) height_values 0) x y ))) (PreH4 : (index > 0)) (PreH5 : (0 <= count)) (PreH6 : (count <= 10000)) (PreH7 : (0 <= index)) (PreH8 : (index <= count)) (PreH9 : (((@Zlength Z) (left_values)) = count)) (PreH10 : (((@Zlength Z) (bottom_values)) = count)) (PreH11 : (((@Zlength Z) (width_values)) = count)) (PreH12 : (((@Zlength Z) (height_values)) = count)) (PreH13 : (CoordinateList left_values )) (PreH14 : (CoordinateList bottom_values )) (PreH15 : (CoordinateList width_values )) (PreH16 : (CoordinateList height_values )) (PreH17 : (UncoveredSuffix left_values bottom_values width_values height_values index x y )),
  (UncoveredSuffix left_values bottom_values width_values height_values (index - 1 ) x y )
.

Definition top_carpet_return_wit_1 :=
(
forall (left_values: (@list Z)) (bottom_values: (@list Z)) (width_values: (@list Z)) (height_values: (@list Z)) (count: Z) (left: Z) (bottom: Z) (width: Z) (height: Z) (x: Z) (y: Z) (index: Z)  (PreH1 : (index <= 0)) (PreH2 : (0 <= count)) (PreH3 : (count <= 10000)) (PreH4 : (0 <= index)) (PreH5 : (index <= count)) (PreH6 : (((@Zlength Z) (left_values)) = count)) (PreH7 : (((@Zlength Z) (bottom_values)) = count)) (PreH8 : (((@Zlength Z) (width_values)) = count)) (PreH9 : (((@Zlength Z) (height_values)) = count)) (PreH10 : (CoordinateList left_values )) (PreH11 : (CoordinateList bottom_values )) (PreH12 : (CoordinateList width_values )) (PreH13 : (CoordinateList height_values )) (PreH14 : (UncoveredSuffix left_values bottom_values width_values height_values index x y )),
  (IntArray.full left count left_values )
  **  (IntArray.full bottom count bottom_values )
  **  (IntArray.full width count width_values )
  **  (IntArray.full height count height_values )
|--
  “ (TopCarpet left_values bottom_values width_values height_values x y (-1) ) ”
  &&  (IntArray.full left count left_values )
  **  (IntArray.full bottom count bottom_values )
  **  (IntArray.full width count width_values )
  **  (IntArray.full height count height_values )
) \/
(
forall (left_values: (@list Z)) (bottom_values: (@list Z)) (width_values: (@list Z)) (height_values: (@list Z)) (count: Z) (x: Z) (y: Z) (index: Z)  (PreH1 : (index <= 0)) (PreH2 : (0 <= count)) (PreH3 : (count <= 10000)) (PreH4 : (0 <= index)) (PreH5 : (index <= count)) (PreH6 : (((@Zlength Z) (left_values)) = count)) (PreH7 : (((@Zlength Z) (bottom_values)) = count)) (PreH8 : (((@Zlength Z) (width_values)) = count)) (PreH9 : (((@Zlength Z) (height_values)) = count)) (PreH10 : (CoordinateList left_values )) (PreH11 : (CoordinateList bottom_values )) (PreH12 : (CoordinateList width_values )) (PreH13 : (CoordinateList height_values )) (PreH14 : (UncoveredSuffix left_values bottom_values width_values height_values index x y )),
  TT && emp 
|--
  “ (TopCarpet left_values bottom_values width_values height_values x y (-1) ) ”
  &&  emp
).

Definition top_carpet_return_wit_1_split_goal_1 :=
forall (left_values: (@list Z)) (bottom_values: (@list Z)) (width_values: (@list Z)) (height_values: (@list Z)) (count: Z) (x: Z) (y: Z) (index: Z)  (PreH1 : (index <= 0)) (PreH2 : (0 <= count)) (PreH3 : (count <= 10000)) (PreH4 : (0 <= index)) (PreH5 : (index <= count)) (PreH6 : (((@Zlength Z) (left_values)) = count)) (PreH7 : (((@Zlength Z) (bottom_values)) = count)) (PreH8 : (((@Zlength Z) (width_values)) = count)) (PreH9 : (((@Zlength Z) (height_values)) = count)) (PreH10 : (CoordinateList left_values )) (PreH11 : (CoordinateList bottom_values )) (PreH12 : (CoordinateList width_values )) (PreH13 : (CoordinateList height_values )) (PreH14 : (UncoveredSuffix left_values bottom_values width_values height_values index x y )),
  (TopCarpet left_values bottom_values width_values height_values x y (-1) )
.

Definition top_carpet_return_wit_2 :=
(
forall (left_values: (@list Z)) (bottom_values: (@list Z)) (width_values: (@list Z)) (height_values: (@list Z)) (count: Z) (left: Z) (bottom: Z) (width: Z) (height: Z) (x: Z) (y: Z) (index: Z) (retval: Z)  (PreH1 : (retval = 1)) (PreH2 : (retval = 1)) (PreH3 : (RectangleCovers (Znth (index - 1 ) left_values 0) (Znth (index - 1 ) bottom_values 0) (Znth (index - 1 ) width_values 0) (Znth (index - 1 ) height_values 0) x y )) (PreH4 : (index > 0)) (PreH5 : (0 <= count)) (PreH6 : (count <= 10000)) (PreH7 : (0 <= index)) (PreH8 : (index <= count)) (PreH9 : (((@Zlength Z) (left_values)) = count)) (PreH10 : (((@Zlength Z) (bottom_values)) = count)) (PreH11 : (((@Zlength Z) (width_values)) = count)) (PreH12 : (((@Zlength Z) (height_values)) = count)) (PreH13 : (CoordinateList left_values )) (PreH14 : (CoordinateList bottom_values )) (PreH15 : (CoordinateList width_values )) (PreH16 : (CoordinateList height_values )) (PreH17 : (UncoveredSuffix left_values bottom_values width_values height_values index x y )),
  (IntArray.full height count height_values )
  **  (IntArray.full width count width_values )
  **  (IntArray.full bottom count bottom_values )
  **  (IntArray.full left count left_values )
|--
  “ (TopCarpet left_values bottom_values width_values height_values x y ((index - 1 ) + 1 ) ) ”
  &&  (IntArray.full left count left_values )
  **  (IntArray.full bottom count bottom_values )
  **  (IntArray.full width count width_values )
  **  (IntArray.full height count height_values )
) \/
(
forall (left_values: (@list Z)) (bottom_values: (@list Z)) (width_values: (@list Z)) (height_values: (@list Z)) (count: Z) (x: Z) (y: Z) (index: Z) (retval: Z)  (PreH1 : (retval = 1)) (PreH2 : (retval = 1)) (PreH3 : (RectangleCovers (Znth (index - 1 ) left_values 0) (Znth (index - 1 ) bottom_values 0) (Znth (index - 1 ) width_values 0) (Znth (index - 1 ) height_values 0) x y )) (PreH4 : (index > 0)) (PreH5 : (0 <= count)) (PreH6 : (count <= 10000)) (PreH7 : (0 <= index)) (PreH8 : (index <= count)) (PreH9 : (((@Zlength Z) (left_values)) = count)) (PreH10 : (((@Zlength Z) (bottom_values)) = count)) (PreH11 : (((@Zlength Z) (width_values)) = count)) (PreH12 : (((@Zlength Z) (height_values)) = count)) (PreH13 : (CoordinateList left_values )) (PreH14 : (CoordinateList bottom_values )) (PreH15 : (CoordinateList width_values )) (PreH16 : (CoordinateList height_values )) (PreH17 : (UncoveredSuffix left_values bottom_values width_values height_values index x y )),
  TT && emp 
|--
  “ (TopCarpet left_values bottom_values width_values height_values x y ((index - 1 ) + 1 ) ) ”
  &&  emp
).

Definition top_carpet_return_wit_2_split_goal_1 :=
forall (left_values: (@list Z)) (bottom_values: (@list Z)) (width_values: (@list Z)) (height_values: (@list Z)) (count: Z) (x: Z) (y: Z) (index: Z) (retval: Z)  (PreH1 : (retval = 1)) (PreH2 : (retval = 1)) (PreH3 : (RectangleCovers (Znth (index - 1 ) left_values 0) (Znth (index - 1 ) bottom_values 0) (Znth (index - 1 ) width_values 0) (Znth (index - 1 ) height_values 0) x y )) (PreH4 : (index > 0)) (PreH5 : (0 <= count)) (PreH6 : (count <= 10000)) (PreH7 : (0 <= index)) (PreH8 : (index <= count)) (PreH9 : (((@Zlength Z) (left_values)) = count)) (PreH10 : (((@Zlength Z) (bottom_values)) = count)) (PreH11 : (((@Zlength Z) (width_values)) = count)) (PreH12 : (((@Zlength Z) (height_values)) = count)) (PreH13 : (CoordinateList left_values )) (PreH14 : (CoordinateList bottom_values )) (PreH15 : (CoordinateList width_values )) (PreH16 : (CoordinateList height_values )) (PreH17 : (UncoveredSuffix left_values bottom_values width_values height_values index x y )),
  (TopCarpet left_values bottom_values width_values height_values x y ((index - 1 ) + 1 ) )
.

Definition top_carpet_partial_solve_wit_1 :=
forall (left_values: (@list Z)) (bottom_values: (@list Z)) (width_values: (@list Z)) (height_values: (@list Z)) (count: Z) (left: Z) (bottom: Z) (width: Z) (height: Z) (x: Z) (y: Z) (index: Z)  (PreH1 : (index > 0)) (PreH2 : (0 <= count)) (PreH3 : (count <= 10000)) (PreH4 : (0 <= index)) (PreH5 : (index <= count)) (PreH6 : (((@Zlength Z) (left_values)) = count)) (PreH7 : (((@Zlength Z) (bottom_values)) = count)) (PreH8 : (((@Zlength Z) (width_values)) = count)) (PreH9 : (((@Zlength Z) (height_values)) = count)) (PreH10 : (CoordinateList left_values )) (PreH11 : (CoordinateList bottom_values )) (PreH12 : (CoordinateList width_values )) (PreH13 : (CoordinateList height_values )) (PreH14 : (UncoveredSuffix left_values bottom_values width_values height_values index x y )),
  (IntArray.full left count left_values )
  **  (IntArray.full bottom count bottom_values )
  **  (IntArray.full width count width_values )
  **  (IntArray.full height count height_values )
|--
  “ (index > 0) ”
  &&  “ (0 <= count) ”
  &&  “ (count <= 10000) ”
  &&  “ (0 <= index) ”
  &&  “ (index <= count) ”
  &&  “ (((@Zlength Z) (left_values)) = count) ”
  &&  “ (((@Zlength Z) (bottom_values)) = count) ”
  &&  “ (((@Zlength Z) (width_values)) = count) ”
  &&  “ (((@Zlength Z) (height_values)) = count) ”
  &&  “ (CoordinateList left_values ) ”
  &&  “ (CoordinateList bottom_values ) ”
  &&  “ (CoordinateList width_values ) ”
  &&  “ (CoordinateList height_values ) ”
  &&  “ (UncoveredSuffix left_values bottom_values width_values height_values index x y ) ”
  &&  (((left + ((index - 1 ) * sizeof(INT)))) # Int  |-> (Znth (index - 1 ) left_values 0))
  **  (IntArray.missing_i left (index - 1 ) 0 count left_values )
  **  (IntArray.full bottom count bottom_values )
  **  (IntArray.full width count width_values )
  **  (IntArray.full height count height_values )
.

Definition top_carpet_partial_solve_wit_2 :=
forall (left_values: (@list Z)) (bottom_values: (@list Z)) (width_values: (@list Z)) (height_values: (@list Z)) (count: Z) (left: Z) (bottom: Z) (width: Z) (height: Z) (x: Z) (y: Z) (index: Z)  (PreH1 : (index > 0)) (PreH2 : (0 <= count)) (PreH3 : (count <= 10000)) (PreH4 : (0 <= index)) (PreH5 : (index <= count)) (PreH6 : (((@Zlength Z) (left_values)) = count)) (PreH7 : (((@Zlength Z) (bottom_values)) = count)) (PreH8 : (((@Zlength Z) (width_values)) = count)) (PreH9 : (((@Zlength Z) (height_values)) = count)) (PreH10 : (CoordinateList left_values )) (PreH11 : (CoordinateList bottom_values )) (PreH12 : (CoordinateList width_values )) (PreH13 : (CoordinateList height_values )) (PreH14 : (UncoveredSuffix left_values bottom_values width_values height_values index x y )),
  (IntArray.full left count left_values )
  **  (IntArray.full bottom count bottom_values )
  **  (IntArray.full width count width_values )
  **  (IntArray.full height count height_values )
|--
  “ (index > 0) ”
  &&  “ (0 <= count) ”
  &&  “ (count <= 10000) ”
  &&  “ (0 <= index) ”
  &&  “ (index <= count) ”
  &&  “ (((@Zlength Z) (left_values)) = count) ”
  &&  “ (((@Zlength Z) (bottom_values)) = count) ”
  &&  “ (((@Zlength Z) (width_values)) = count) ”
  &&  “ (((@Zlength Z) (height_values)) = count) ”
  &&  “ (CoordinateList left_values ) ”
  &&  “ (CoordinateList bottom_values ) ”
  &&  “ (CoordinateList width_values ) ”
  &&  “ (CoordinateList height_values ) ”
  &&  “ (UncoveredSuffix left_values bottom_values width_values height_values index x y ) ”
  &&  (((bottom + ((index - 1 ) * sizeof(INT)))) # Int  |-> (Znth (index - 1 ) bottom_values 0))
  **  (IntArray.missing_i bottom (index - 1 ) 0 count bottom_values )
  **  (IntArray.full left count left_values )
  **  (IntArray.full width count width_values )
  **  (IntArray.full height count height_values )
.

Definition top_carpet_partial_solve_wit_3 :=
forall (left_values: (@list Z)) (bottom_values: (@list Z)) (width_values: (@list Z)) (height_values: (@list Z)) (count: Z) (left: Z) (bottom: Z) (width: Z) (height: Z) (x: Z) (y: Z) (index: Z)  (PreH1 : (index > 0)) (PreH2 : (0 <= count)) (PreH3 : (count <= 10000)) (PreH4 : (0 <= index)) (PreH5 : (index <= count)) (PreH6 : (((@Zlength Z) (left_values)) = count)) (PreH7 : (((@Zlength Z) (bottom_values)) = count)) (PreH8 : (((@Zlength Z) (width_values)) = count)) (PreH9 : (((@Zlength Z) (height_values)) = count)) (PreH10 : (CoordinateList left_values )) (PreH11 : (CoordinateList bottom_values )) (PreH12 : (CoordinateList width_values )) (PreH13 : (CoordinateList height_values )) (PreH14 : (UncoveredSuffix left_values bottom_values width_values height_values index x y )),
  (IntArray.full bottom count bottom_values )
  **  (IntArray.full left count left_values )
  **  (IntArray.full width count width_values )
  **  (IntArray.full height count height_values )
|--
  “ (index > 0) ”
  &&  “ (0 <= count) ”
  &&  “ (count <= 10000) ”
  &&  “ (0 <= index) ”
  &&  “ (index <= count) ”
  &&  “ (((@Zlength Z) (left_values)) = count) ”
  &&  “ (((@Zlength Z) (bottom_values)) = count) ”
  &&  “ (((@Zlength Z) (width_values)) = count) ”
  &&  “ (((@Zlength Z) (height_values)) = count) ”
  &&  “ (CoordinateList left_values ) ”
  &&  “ (CoordinateList bottom_values ) ”
  &&  “ (CoordinateList width_values ) ”
  &&  “ (CoordinateList height_values ) ”
  &&  “ (UncoveredSuffix left_values bottom_values width_values height_values index x y ) ”
  &&  (((width + ((index - 1 ) * sizeof(INT)))) # Int  |-> (Znth (index - 1 ) width_values 0))
  **  (IntArray.missing_i width (index - 1 ) 0 count width_values )
  **  (IntArray.full bottom count bottom_values )
  **  (IntArray.full left count left_values )
  **  (IntArray.full height count height_values )
.

Definition top_carpet_partial_solve_wit_4 :=
forall (left_values: (@list Z)) (bottom_values: (@list Z)) (width_values: (@list Z)) (height_values: (@list Z)) (count: Z) (left: Z) (bottom: Z) (width: Z) (height: Z) (x: Z) (y: Z) (index: Z)  (PreH1 : (index > 0)) (PreH2 : (0 <= count)) (PreH3 : (count <= 10000)) (PreH4 : (0 <= index)) (PreH5 : (index <= count)) (PreH6 : (((@Zlength Z) (left_values)) = count)) (PreH7 : (((@Zlength Z) (bottom_values)) = count)) (PreH8 : (((@Zlength Z) (width_values)) = count)) (PreH9 : (((@Zlength Z) (height_values)) = count)) (PreH10 : (CoordinateList left_values )) (PreH11 : (CoordinateList bottom_values )) (PreH12 : (CoordinateList width_values )) (PreH13 : (CoordinateList height_values )) (PreH14 : (UncoveredSuffix left_values bottom_values width_values height_values index x y )),
  (IntArray.full width count width_values )
  **  (IntArray.full bottom count bottom_values )
  **  (IntArray.full left count left_values )
  **  (IntArray.full height count height_values )
|--
  “ (index > 0) ”
  &&  “ (0 <= count) ”
  &&  “ (count <= 10000) ”
  &&  “ (0 <= index) ”
  &&  “ (index <= count) ”
  &&  “ (((@Zlength Z) (left_values)) = count) ”
  &&  “ (((@Zlength Z) (bottom_values)) = count) ”
  &&  “ (((@Zlength Z) (width_values)) = count) ”
  &&  “ (((@Zlength Z) (height_values)) = count) ”
  &&  “ (CoordinateList left_values ) ”
  &&  “ (CoordinateList bottom_values ) ”
  &&  “ (CoordinateList width_values ) ”
  &&  “ (CoordinateList height_values ) ”
  &&  “ (UncoveredSuffix left_values bottom_values width_values height_values index x y ) ”
  &&  (((height + ((index - 1 ) * sizeof(INT)))) # Int  |-> (Znth (index - 1 ) height_values 0))
  **  (IntArray.missing_i height (index - 1 ) 0 count height_values )
  **  (IntArray.full width count width_values )
  **  (IntArray.full bottom count bottom_values )
  **  (IntArray.full left count left_values )
.

Definition top_carpet_partial_solve_wit_5_pure :=
(
forall (left_values: (@list Z)) (bottom_values: (@list Z)) (width_values: (@list Z)) (height_values: (@list Z)) (count: Z) (left: Z) (bottom: Z) (width: Z) (height: Z) (x: Z) (y: Z) (index: Z)  (PreH1 : (index > 0)) (PreH2 : (0 <= count)) (PreH3 : (count <= 10000)) (PreH4 : (0 <= index)) (PreH5 : (index <= count)) (PreH6 : (((@Zlength Z) (left_values)) = count)) (PreH7 : (((@Zlength Z) (bottom_values)) = count)) (PreH8 : (((@Zlength Z) (width_values)) = count)) (PreH9 : (((@Zlength Z) (height_values)) = count)) (PreH10 : (CoordinateList left_values )) (PreH11 : (CoordinateList bottom_values )) (PreH12 : (CoordinateList width_values )) (PreH13 : (CoordinateList height_values )) (PreH14 : (UncoveredSuffix left_values bottom_values width_values height_values index x y )),
  (IntArray.full height count height_values )
  **  (IntArray.full width count width_values )
  **  (IntArray.full bottom count bottom_values )
  **  (IntArray.full left count left_values )
  **  ((( &( "covered" ) )) # Int  |->_)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "bottom" ) )) # Ptr  |-> bottom)
  **  ((( &( "width" ) )) # Ptr  |-> width)
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "index" ) )) # Int  |-> (index - 1 ))
|--
  “ ((Znth (index - 1 ) height_values 0) <= 100000) ”
  &&  “ (0 <= (Znth (index - 1 ) height_values 0)) ”
  &&  “ ((Znth (index - 1 ) width_values 0) <= 100000) ”
  &&  “ (0 <= (Znth (index - 1 ) width_values 0)) ”
  &&  “ ((Znth (index - 1 ) bottom_values 0) <= 100000) ”
  &&  “ (0 <= (Znth (index - 1 ) bottom_values 0)) ”
  &&  “ ((Znth (index - 1 ) left_values 0) <= 100000) ”
  &&  “ (0 <= (Znth (index - 1 ) left_values 0)) ”
) \/
(
forall (left_values: (@list Z)) (bottom_values: (@list Z)) (width_values: (@list Z)) (height_values: (@list Z)) (count: Z) (left: Z) (bottom: Z) (width: Z) (height: Z) (x: Z) (y: Z) (index: Z)  (PreH1 : ((index - 1 ) <= INT_MAX)) (PreH2 : (y <= INT_MAX)) (PreH3 : (x <= INT_MAX)) (PreH4 : (count <= INT_MAX)) (PreH5 : ((index - 1 ) >= INT_MIN)) (PreH6 : (y >= INT_MIN)) (PreH7 : (x >= INT_MIN)) (PreH8 : (count >= INT_MIN)) (PreH9 : (index > 0)) (PreH10 : (0 <= count)) (PreH11 : (count <= 10000)) (PreH12 : (0 <= index)) (PreH13 : (index <= count)) (PreH14 : (((@Zlength Z) (left_values)) = count)) (PreH15 : (((@Zlength Z) (bottom_values)) = count)) (PreH16 : (((@Zlength Z) (width_values)) = count)) (PreH17 : (((@Zlength Z) (height_values)) = count)) (PreH18 : (CoordinateList left_values )) (PreH19 : (CoordinateList bottom_values )) (PreH20 : (CoordinateList width_values )) (PreH21 : (CoordinateList height_values )) (PreH22 : (UncoveredSuffix left_values bottom_values width_values height_values index x y )),
  (IntArray.full height count height_values )
  **  (IntArray.full width count width_values )
  **  (IntArray.full bottom count bottom_values )
  **  (IntArray.full left count left_values )
  **  ((( &( "covered" ) )) # Int  |->_)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "bottom" ) )) # Ptr  |-> bottom)
  **  ((( &( "width" ) )) # Ptr  |-> width)
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "index" ) )) # Int  |-> (index - 1 ))
|--
  “ (0 <= (Znth (index - 1 ) left_values 0)) ”
  &&  “ ((Znth (index - 1 ) left_values 0) <= 100000) ”
  &&  “ (0 <= (Znth (index - 1 ) bottom_values 0)) ”
  &&  “ ((Znth (index - 1 ) bottom_values 0) <= 100000) ”
  &&  “ (0 <= (Znth (index - 1 ) width_values 0)) ”
  &&  “ ((Znth (index - 1 ) width_values 0) <= 100000) ”
  &&  “ (0 <= (Znth (index - 1 ) height_values 0)) ”
  &&  “ ((Znth (index - 1 ) height_values 0) <= 100000) ”
).

Definition top_carpet_partial_solve_wit_5_pure_split_goal_1 :=
forall (left_values: (@list Z)) (bottom_values: (@list Z)) (width_values: (@list Z)) (height_values: (@list Z)) (count: Z) (left: Z) (bottom: Z) (width: Z) (height: Z) (x: Z) (y: Z) (index: Z)  (PreH1 : ((index - 1 ) <= INT_MAX)) (PreH2 : (y <= INT_MAX)) (PreH3 : (x <= INT_MAX)) (PreH4 : (count <= INT_MAX)) (PreH5 : ((index - 1 ) >= INT_MIN)) (PreH6 : (y >= INT_MIN)) (PreH7 : (x >= INT_MIN)) (PreH8 : (count >= INT_MIN)) (PreH9 : (index > 0)) (PreH10 : (0 <= count)) (PreH11 : (count <= 10000)) (PreH12 : (0 <= index)) (PreH13 : (index <= count)) (PreH14 : (((@Zlength Z) (left_values)) = count)) (PreH15 : (((@Zlength Z) (bottom_values)) = count)) (PreH16 : (((@Zlength Z) (width_values)) = count)) (PreH17 : (((@Zlength Z) (height_values)) = count)) (PreH18 : (CoordinateList left_values )) (PreH19 : (CoordinateList bottom_values )) (PreH20 : (CoordinateList width_values )) (PreH21 : (CoordinateList height_values )) (PreH22 : (UncoveredSuffix left_values bottom_values width_values height_values index x y )),
  (IntArray.full height count height_values )
  **  (IntArray.full width count width_values )
  **  (IntArray.full bottom count bottom_values )
  **  (IntArray.full left count left_values )
  **  ((( &( "covered" ) )) # Int  |->_)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "bottom" ) )) # Ptr  |-> bottom)
  **  ((( &( "width" ) )) # Ptr  |-> width)
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "index" ) )) # Int  |-> (index - 1 ))
|--
  “ (0 <= (Znth (index - 1 ) left_values 0)) ”
.

Definition top_carpet_partial_solve_wit_5_pure_split_goal_2 :=
forall (left_values: (@list Z)) (bottom_values: (@list Z)) (width_values: (@list Z)) (height_values: (@list Z)) (count: Z) (left: Z) (bottom: Z) (width: Z) (height: Z) (x: Z) (y: Z) (index: Z)  (PreH1 : ((index - 1 ) <= INT_MAX)) (PreH2 : (y <= INT_MAX)) (PreH3 : (x <= INT_MAX)) (PreH4 : (count <= INT_MAX)) (PreH5 : ((index - 1 ) >= INT_MIN)) (PreH6 : (y >= INT_MIN)) (PreH7 : (x >= INT_MIN)) (PreH8 : (count >= INT_MIN)) (PreH9 : (index > 0)) (PreH10 : (0 <= count)) (PreH11 : (count <= 10000)) (PreH12 : (0 <= index)) (PreH13 : (index <= count)) (PreH14 : (((@Zlength Z) (left_values)) = count)) (PreH15 : (((@Zlength Z) (bottom_values)) = count)) (PreH16 : (((@Zlength Z) (width_values)) = count)) (PreH17 : (((@Zlength Z) (height_values)) = count)) (PreH18 : (CoordinateList left_values )) (PreH19 : (CoordinateList bottom_values )) (PreH20 : (CoordinateList width_values )) (PreH21 : (CoordinateList height_values )) (PreH22 : (UncoveredSuffix left_values bottom_values width_values height_values index x y )),
  (IntArray.full height count height_values )
  **  (IntArray.full width count width_values )
  **  (IntArray.full bottom count bottom_values )
  **  (IntArray.full left count left_values )
  **  ((( &( "covered" ) )) # Int  |->_)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "bottom" ) )) # Ptr  |-> bottom)
  **  ((( &( "width" ) )) # Ptr  |-> width)
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "index" ) )) # Int  |-> (index - 1 ))
|--
  “ ((Znth (index - 1 ) left_values 0) <= 100000) ”
.

Definition top_carpet_partial_solve_wit_5_pure_split_goal_3 :=
forall (left_values: (@list Z)) (bottom_values: (@list Z)) (width_values: (@list Z)) (height_values: (@list Z)) (count: Z) (left: Z) (bottom: Z) (width: Z) (height: Z) (x: Z) (y: Z) (index: Z)  (PreH1 : ((index - 1 ) <= INT_MAX)) (PreH2 : (y <= INT_MAX)) (PreH3 : (x <= INT_MAX)) (PreH4 : (count <= INT_MAX)) (PreH5 : ((index - 1 ) >= INT_MIN)) (PreH6 : (y >= INT_MIN)) (PreH7 : (x >= INT_MIN)) (PreH8 : (count >= INT_MIN)) (PreH9 : (index > 0)) (PreH10 : (0 <= count)) (PreH11 : (count <= 10000)) (PreH12 : (0 <= index)) (PreH13 : (index <= count)) (PreH14 : (((@Zlength Z) (left_values)) = count)) (PreH15 : (((@Zlength Z) (bottom_values)) = count)) (PreH16 : (((@Zlength Z) (width_values)) = count)) (PreH17 : (((@Zlength Z) (height_values)) = count)) (PreH18 : (CoordinateList left_values )) (PreH19 : (CoordinateList bottom_values )) (PreH20 : (CoordinateList width_values )) (PreH21 : (CoordinateList height_values )) (PreH22 : (UncoveredSuffix left_values bottom_values width_values height_values index x y )),
  (IntArray.full height count height_values )
  **  (IntArray.full width count width_values )
  **  (IntArray.full bottom count bottom_values )
  **  (IntArray.full left count left_values )
  **  ((( &( "covered" ) )) # Int  |->_)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "bottom" ) )) # Ptr  |-> bottom)
  **  ((( &( "width" ) )) # Ptr  |-> width)
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "index" ) )) # Int  |-> (index - 1 ))
|--
  “ (0 <= (Znth (index - 1 ) bottom_values 0)) ”
.

Definition top_carpet_partial_solve_wit_5_pure_split_goal_4 :=
forall (left_values: (@list Z)) (bottom_values: (@list Z)) (width_values: (@list Z)) (height_values: (@list Z)) (count: Z) (left: Z) (bottom: Z) (width: Z) (height: Z) (x: Z) (y: Z) (index: Z)  (PreH1 : ((index - 1 ) <= INT_MAX)) (PreH2 : (y <= INT_MAX)) (PreH3 : (x <= INT_MAX)) (PreH4 : (count <= INT_MAX)) (PreH5 : ((index - 1 ) >= INT_MIN)) (PreH6 : (y >= INT_MIN)) (PreH7 : (x >= INT_MIN)) (PreH8 : (count >= INT_MIN)) (PreH9 : (index > 0)) (PreH10 : (0 <= count)) (PreH11 : (count <= 10000)) (PreH12 : (0 <= index)) (PreH13 : (index <= count)) (PreH14 : (((@Zlength Z) (left_values)) = count)) (PreH15 : (((@Zlength Z) (bottom_values)) = count)) (PreH16 : (((@Zlength Z) (width_values)) = count)) (PreH17 : (((@Zlength Z) (height_values)) = count)) (PreH18 : (CoordinateList left_values )) (PreH19 : (CoordinateList bottom_values )) (PreH20 : (CoordinateList width_values )) (PreH21 : (CoordinateList height_values )) (PreH22 : (UncoveredSuffix left_values bottom_values width_values height_values index x y )),
  (IntArray.full height count height_values )
  **  (IntArray.full width count width_values )
  **  (IntArray.full bottom count bottom_values )
  **  (IntArray.full left count left_values )
  **  ((( &( "covered" ) )) # Int  |->_)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "bottom" ) )) # Ptr  |-> bottom)
  **  ((( &( "width" ) )) # Ptr  |-> width)
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "index" ) )) # Int  |-> (index - 1 ))
|--
  “ ((Znth (index - 1 ) bottom_values 0) <= 100000) ”
.

Definition top_carpet_partial_solve_wit_5_pure_split_goal_5 :=
forall (left_values: (@list Z)) (bottom_values: (@list Z)) (width_values: (@list Z)) (height_values: (@list Z)) (count: Z) (left: Z) (bottom: Z) (width: Z) (height: Z) (x: Z) (y: Z) (index: Z)  (PreH1 : ((index - 1 ) <= INT_MAX)) (PreH2 : (y <= INT_MAX)) (PreH3 : (x <= INT_MAX)) (PreH4 : (count <= INT_MAX)) (PreH5 : ((index - 1 ) >= INT_MIN)) (PreH6 : (y >= INT_MIN)) (PreH7 : (x >= INT_MIN)) (PreH8 : (count >= INT_MIN)) (PreH9 : (index > 0)) (PreH10 : (0 <= count)) (PreH11 : (count <= 10000)) (PreH12 : (0 <= index)) (PreH13 : (index <= count)) (PreH14 : (((@Zlength Z) (left_values)) = count)) (PreH15 : (((@Zlength Z) (bottom_values)) = count)) (PreH16 : (((@Zlength Z) (width_values)) = count)) (PreH17 : (((@Zlength Z) (height_values)) = count)) (PreH18 : (CoordinateList left_values )) (PreH19 : (CoordinateList bottom_values )) (PreH20 : (CoordinateList width_values )) (PreH21 : (CoordinateList height_values )) (PreH22 : (UncoveredSuffix left_values bottom_values width_values height_values index x y )),
  (IntArray.full height count height_values )
  **  (IntArray.full width count width_values )
  **  (IntArray.full bottom count bottom_values )
  **  (IntArray.full left count left_values )
  **  ((( &( "covered" ) )) # Int  |->_)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "bottom" ) )) # Ptr  |-> bottom)
  **  ((( &( "width" ) )) # Ptr  |-> width)
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "index" ) )) # Int  |-> (index - 1 ))
|--
  “ (0 <= (Znth (index - 1 ) width_values 0)) ”
.

Definition top_carpet_partial_solve_wit_5_pure_split_goal_6 :=
forall (left_values: (@list Z)) (bottom_values: (@list Z)) (width_values: (@list Z)) (height_values: (@list Z)) (count: Z) (left: Z) (bottom: Z) (width: Z) (height: Z) (x: Z) (y: Z) (index: Z)  (PreH1 : ((index - 1 ) <= INT_MAX)) (PreH2 : (y <= INT_MAX)) (PreH3 : (x <= INT_MAX)) (PreH4 : (count <= INT_MAX)) (PreH5 : ((index - 1 ) >= INT_MIN)) (PreH6 : (y >= INT_MIN)) (PreH7 : (x >= INT_MIN)) (PreH8 : (count >= INT_MIN)) (PreH9 : (index > 0)) (PreH10 : (0 <= count)) (PreH11 : (count <= 10000)) (PreH12 : (0 <= index)) (PreH13 : (index <= count)) (PreH14 : (((@Zlength Z) (left_values)) = count)) (PreH15 : (((@Zlength Z) (bottom_values)) = count)) (PreH16 : (((@Zlength Z) (width_values)) = count)) (PreH17 : (((@Zlength Z) (height_values)) = count)) (PreH18 : (CoordinateList left_values )) (PreH19 : (CoordinateList bottom_values )) (PreH20 : (CoordinateList width_values )) (PreH21 : (CoordinateList height_values )) (PreH22 : (UncoveredSuffix left_values bottom_values width_values height_values index x y )),
  (IntArray.full height count height_values )
  **  (IntArray.full width count width_values )
  **  (IntArray.full bottom count bottom_values )
  **  (IntArray.full left count left_values )
  **  ((( &( "covered" ) )) # Int  |->_)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "bottom" ) )) # Ptr  |-> bottom)
  **  ((( &( "width" ) )) # Ptr  |-> width)
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "index" ) )) # Int  |-> (index - 1 ))
|--
  “ ((Znth (index - 1 ) width_values 0) <= 100000) ”
.

Definition top_carpet_partial_solve_wit_5_pure_split_goal_7 :=
forall (left_values: (@list Z)) (bottom_values: (@list Z)) (width_values: (@list Z)) (height_values: (@list Z)) (count: Z) (left: Z) (bottom: Z) (width: Z) (height: Z) (x: Z) (y: Z) (index: Z)  (PreH1 : ((index - 1 ) <= INT_MAX)) (PreH2 : (y <= INT_MAX)) (PreH3 : (x <= INT_MAX)) (PreH4 : (count <= INT_MAX)) (PreH5 : ((index - 1 ) >= INT_MIN)) (PreH6 : (y >= INT_MIN)) (PreH7 : (x >= INT_MIN)) (PreH8 : (count >= INT_MIN)) (PreH9 : (index > 0)) (PreH10 : (0 <= count)) (PreH11 : (count <= 10000)) (PreH12 : (0 <= index)) (PreH13 : (index <= count)) (PreH14 : (((@Zlength Z) (left_values)) = count)) (PreH15 : (((@Zlength Z) (bottom_values)) = count)) (PreH16 : (((@Zlength Z) (width_values)) = count)) (PreH17 : (((@Zlength Z) (height_values)) = count)) (PreH18 : (CoordinateList left_values )) (PreH19 : (CoordinateList bottom_values )) (PreH20 : (CoordinateList width_values )) (PreH21 : (CoordinateList height_values )) (PreH22 : (UncoveredSuffix left_values bottom_values width_values height_values index x y )),
  (IntArray.full height count height_values )
  **  (IntArray.full width count width_values )
  **  (IntArray.full bottom count bottom_values )
  **  (IntArray.full left count left_values )
  **  ((( &( "covered" ) )) # Int  |->_)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "bottom" ) )) # Ptr  |-> bottom)
  **  ((( &( "width" ) )) # Ptr  |-> width)
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "index" ) )) # Int  |-> (index - 1 ))
|--
  “ (0 <= (Znth (index - 1 ) height_values 0)) ”
.

Definition top_carpet_partial_solve_wit_5_pure_split_goal_8 :=
forall (left_values: (@list Z)) (bottom_values: (@list Z)) (width_values: (@list Z)) (height_values: (@list Z)) (count: Z) (left: Z) (bottom: Z) (width: Z) (height: Z) (x: Z) (y: Z) (index: Z)  (PreH1 : ((index - 1 ) <= INT_MAX)) (PreH2 : (y <= INT_MAX)) (PreH3 : (x <= INT_MAX)) (PreH4 : (count <= INT_MAX)) (PreH5 : ((index - 1 ) >= INT_MIN)) (PreH6 : (y >= INT_MIN)) (PreH7 : (x >= INT_MIN)) (PreH8 : (count >= INT_MIN)) (PreH9 : (index > 0)) (PreH10 : (0 <= count)) (PreH11 : (count <= 10000)) (PreH12 : (0 <= index)) (PreH13 : (index <= count)) (PreH14 : (((@Zlength Z) (left_values)) = count)) (PreH15 : (((@Zlength Z) (bottom_values)) = count)) (PreH16 : (((@Zlength Z) (width_values)) = count)) (PreH17 : (((@Zlength Z) (height_values)) = count)) (PreH18 : (CoordinateList left_values )) (PreH19 : (CoordinateList bottom_values )) (PreH20 : (CoordinateList width_values )) (PreH21 : (CoordinateList height_values )) (PreH22 : (UncoveredSuffix left_values bottom_values width_values height_values index x y )),
  (IntArray.full height count height_values )
  **  (IntArray.full width count width_values )
  **  (IntArray.full bottom count bottom_values )
  **  (IntArray.full left count left_values )
  **  ((( &( "covered" ) )) # Int  |->_)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "bottom" ) )) # Ptr  |-> bottom)
  **  ((( &( "width" ) )) # Ptr  |-> width)
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "index" ) )) # Int  |-> (index - 1 ))
|--
  “ ((Znth (index - 1 ) height_values 0) <= 100000) ”
.

Definition top_carpet_partial_solve_wit_5_aux :=
forall (left_values: (@list Z)) (bottom_values: (@list Z)) (width_values: (@list Z)) (height_values: (@list Z)) (count: Z) (left: Z) (bottom: Z) (width: Z) (height: Z) (x: Z) (y: Z) (index: Z)  (PreH1 : (index > 0)) (PreH2 : (0 <= count)) (PreH3 : (count <= 10000)) (PreH4 : (0 <= index)) (PreH5 : (index <= count)) (PreH6 : (((@Zlength Z) (left_values)) = count)) (PreH7 : (((@Zlength Z) (bottom_values)) = count)) (PreH8 : (((@Zlength Z) (width_values)) = count)) (PreH9 : (((@Zlength Z) (height_values)) = count)) (PreH10 : (CoordinateList left_values )) (PreH11 : (CoordinateList bottom_values )) (PreH12 : (CoordinateList width_values )) (PreH13 : (CoordinateList height_values )) (PreH14 : (UncoveredSuffix left_values bottom_values width_values height_values index x y )),
  (IntArray.full height count height_values )
  **  (IntArray.full width count width_values )
  **  (IntArray.full bottom count bottom_values )
  **  (IntArray.full left count left_values )
|--
  “ (0 <= (Znth (index - 1 ) left_values 0)) ”
  &&  “ ((Znth (index - 1 ) left_values 0) <= 100000) ”
  &&  “ (0 <= (Znth (index - 1 ) bottom_values 0)) ”
  &&  “ ((Znth (index - 1 ) bottom_values 0) <= 100000) ”
  &&  “ (0 <= (Znth (index - 1 ) width_values 0)) ”
  &&  “ ((Znth (index - 1 ) width_values 0) <= 100000) ”
  &&  “ (0 <= (Znth (index - 1 ) height_values 0)) ”
  &&  “ ((Znth (index - 1 ) height_values 0) <= 100000) ”
  &&  “ (index > 0) ”
  &&  “ (0 <= count) ”
  &&  “ (count <= 10000) ”
  &&  “ (0 <= index) ”
  &&  “ (index <= count) ”
  &&  “ (((@Zlength Z) (left_values)) = count) ”
  &&  “ (((@Zlength Z) (bottom_values)) = count) ”
  &&  “ (((@Zlength Z) (width_values)) = count) ”
  &&  “ (((@Zlength Z) (height_values)) = count) ”
  &&  “ (CoordinateList left_values ) ”
  &&  “ (CoordinateList bottom_values ) ”
  &&  “ (CoordinateList width_values ) ”
  &&  “ (CoordinateList height_values ) ”
  &&  “ (UncoveredSuffix left_values bottom_values width_values height_values index x y ) ”
  &&  (IntArray.full height count height_values )
  **  (IntArray.full width count width_values )
  **  (IntArray.full bottom count bottom_values )
  **  (IntArray.full left count left_values )
.

Definition top_carpet_partial_solve_wit_5 := top_carpet_partial_solve_wit_5_pure -> top_carpet_partial_solve_wit_5_aux.

Module Type VC_Correct.


Axiom proof_of_rectangle_covers_safety_wit_1 : rectangle_covers_safety_wit_1.
Axiom proof_of_rectangle_covers_safety_wit_2 : rectangle_covers_safety_wit_2.
Axiom proof_of_rectangle_covers_safety_wit_3 : rectangle_covers_safety_wit_3.
Axiom proof_of_rectangle_covers_safety_wit_4 : rectangle_covers_safety_wit_4.
Axiom proof_of_rectangle_covers_safety_wit_5 : rectangle_covers_safety_wit_5.
Axiom proof_of_rectangle_covers_safety_wit_6 : rectangle_covers_safety_wit_6.
Axiom proof_of_rectangle_covers_safety_wit_7 : rectangle_covers_safety_wit_7.
Axiom proof_of_rectangle_covers_return_wit_1 : rectangle_covers_return_wit_1.
Axiom proof_of_rectangle_covers_return_wit_2 : rectangle_covers_return_wit_2.
Axiom proof_of_rectangle_covers_return_wit_3 : rectangle_covers_return_wit_3.
Axiom proof_of_rectangle_covers_return_wit_4 : rectangle_covers_return_wit_4.
Axiom proof_of_rectangle_covers_return_wit_5 : rectangle_covers_return_wit_5.
Axiom proof_of_top_carpet_safety_wit_1 : top_carpet_safety_wit_1.
Axiom proof_of_top_carpet_safety_wit_2 : top_carpet_safety_wit_2.
Axiom proof_of_top_carpet_safety_wit_3 : top_carpet_safety_wit_3.
Axiom proof_of_top_carpet_safety_wit_4 : top_carpet_safety_wit_4.
Axiom proof_of_top_carpet_safety_wit_5 : top_carpet_safety_wit_5.
Axiom proof_of_top_carpet_safety_wit_6 : top_carpet_safety_wit_6.
Axiom proof_of_top_carpet_safety_wit_7 : top_carpet_safety_wit_7.
Axiom proof_of_top_carpet_safety_wit_8 : top_carpet_safety_wit_8.
Axiom proof_of_top_carpet_safety_wit_9 : top_carpet_safety_wit_9.
Axiom proof_of_top_carpet_safety_wit_10 : top_carpet_safety_wit_10.
Axiom proof_of_top_carpet_safety_wit_11 : top_carpet_safety_wit_11.
Axiom proof_of_top_carpet_entail_wit_1 : top_carpet_entail_wit_1.
Axiom proof_of_top_carpet_entail_wit_2 : top_carpet_entail_wit_2.
Axiom proof_of_top_carpet_return_wit_1 : top_carpet_return_wit_1.
Axiom proof_of_top_carpet_return_wit_2 : top_carpet_return_wit_2.
Axiom proof_of_top_carpet_partial_solve_wit_1 : top_carpet_partial_solve_wit_1.
Axiom proof_of_top_carpet_partial_solve_wit_2 : top_carpet_partial_solve_wit_2.
Axiom proof_of_top_carpet_partial_solve_wit_3 : top_carpet_partial_solve_wit_3.
Axiom proof_of_top_carpet_partial_solve_wit_4 : top_carpet_partial_solve_wit_4.
Axiom proof_of_top_carpet_partial_solve_wit_5_pure : top_carpet_partial_solve_wit_5_pure.
Axiom proof_of_top_carpet_partial_solve_wit_5 : top_carpet_partial_solve_wit_5.

End VC_Correct.
