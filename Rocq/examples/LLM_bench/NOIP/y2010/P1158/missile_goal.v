From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.NOIP.y2010.P1158 Require Import missile_c_program.
From SimpleC.EE.LLM_bench.NOIP.y2010.P1158 Require Import missile_c_program_spec.
Import missile_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2010.P1158.missile_lib.
Local Open Scope sac_scope.

(*----- Function squared_distance -----*)

Definition squared_distance_safety_wit_1 :=
forall (x: Z) (y: Z) (center_x: Z) (center_y: Z)  (PreH1 : ((-1000) <= x)) (PreH2 : (x <= 1000)) (PreH3 : ((-1000) <= y)) (PreH4 : (y <= 1000)) (PreH5 : ((-1000) <= center_x)) (PreH6 : (center_x <= 1000)) (PreH7 : ((-1000) <= center_y)) (PreH8 : (center_y <= 1000)),
  ((( &( "dx" ) )) # Int  |->_)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "center_x" ) )) # Int  |-> center_x)
  **  ((( &( "center_y" ) )) # Int  |-> center_y)
|--
  “ ((x - center_x ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (x - center_x )) ”
.

Definition squared_distance_safety_wit_2 :=
forall (x: Z) (y: Z) (center_x: Z) (center_y: Z)  (PreH1 : ((-1000) <= x)) (PreH2 : (x <= 1000)) (PreH3 : ((-1000) <= y)) (PreH4 : (y <= 1000)) (PreH5 : ((-1000) <= center_x)) (PreH6 : (center_x <= 1000)) (PreH7 : ((-1000) <= center_y)) (PreH8 : (center_y <= 1000)),
  ((( &( "dy" ) )) # Int  |->_)
  **  ((( &( "dx" ) )) # Int  |-> (x - center_x ))
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "center_x" ) )) # Int  |-> center_x)
  **  ((( &( "center_y" ) )) # Int  |-> center_y)
|--
  “ ((y - center_y ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (y - center_y )) ”
.

Definition squared_distance_safety_wit_3 :=
forall (x: Z) (y: Z) (center_x: Z) (center_y: Z)  (PreH1 : ((-1000) <= x)) (PreH2 : (x <= 1000)) (PreH3 : ((-1000) <= y)) (PreH4 : (y <= 1000)) (PreH5 : ((-1000) <= center_x)) (PreH6 : (center_x <= 1000)) (PreH7 : ((-1000) <= center_y)) (PreH8 : (center_y <= 1000)),
  ((( &( "dy" ) )) # Int  |-> (y - center_y ))
  **  ((( &( "dx" ) )) # Int  |-> (x - center_x ))
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "center_x" ) )) # Int  |-> center_x)
  **  ((( &( "center_y" ) )) # Int  |-> center_y)
|--
  “ ((((x - center_x ) * (x - center_x ) ) + ((y - center_y ) * (y - center_y ) ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((x - center_x ) * (x - center_x ) ) + ((y - center_y ) * (y - center_y ) ) )) ”
.

Definition squared_distance_safety_wit_4 :=
forall (x: Z) (y: Z) (center_x: Z) (center_y: Z)  (PreH1 : ((-1000) <= x)) (PreH2 : (x <= 1000)) (PreH3 : ((-1000) <= y)) (PreH4 : (y <= 1000)) (PreH5 : ((-1000) <= center_x)) (PreH6 : (center_x <= 1000)) (PreH7 : ((-1000) <= center_y)) (PreH8 : (center_y <= 1000)),
  ((( &( "dy" ) )) # Int  |-> (y - center_y ))
  **  ((( &( "dx" ) )) # Int  |-> (x - center_x ))
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "center_x" ) )) # Int  |-> center_x)
  **  ((( &( "center_y" ) )) # Int  |-> center_y)
|--
  “ (((y - center_y ) * (y - center_y ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((y - center_y ) * (y - center_y ) )) ”
.

Definition squared_distance_safety_wit_5 :=
forall (x: Z) (y: Z) (center_x: Z) (center_y: Z)  (PreH1 : ((-1000) <= x)) (PreH2 : (x <= 1000)) (PreH3 : ((-1000) <= y)) (PreH4 : (y <= 1000)) (PreH5 : ((-1000) <= center_x)) (PreH6 : (center_x <= 1000)) (PreH7 : ((-1000) <= center_y)) (PreH8 : (center_y <= 1000)),
  ((( &( "dy" ) )) # Int  |-> (y - center_y ))
  **  ((( &( "dx" ) )) # Int  |-> (x - center_x ))
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "center_x" ) )) # Int  |-> center_x)
  **  ((( &( "center_y" ) )) # Int  |-> center_y)
|--
  “ (((x - center_x ) * (x - center_x ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((x - center_x ) * (x - center_x ) )) ”
.

Definition squared_distance_return_wit_1 :=
(
forall (x: Z) (y: Z) (center_x: Z) (center_y: Z)  (PreH1 : ((-1000) <= x)) (PreH2 : (x <= 1000)) (PreH3 : ((-1000) <= y)) (PreH4 : (y <= 1000)) (PreH5 : ((-1000) <= center_x)) (PreH6 : (center_x <= 1000)) (PreH7 : ((-1000) <= center_y)) (PreH8 : (center_y <= 1000)),
  TT && emp 
|--
  “ ((((x - center_x ) * (x - center_x ) ) + ((y - center_y ) * (y - center_y ) ) ) = (SquaredDistance (x) (y) (center_x) (center_y))) ”
  &&  “ (0 <= (((x - center_x ) * (x - center_x ) ) + ((y - center_y ) * (y - center_y ) ) )) ”
  &&  “ ((((x - center_x ) * (x - center_x ) ) + ((y - center_y ) * (y - center_y ) ) ) <= 8000000) ”
  &&  emp
) \/
(
forall (x: Z) (y: Z) (center_x: Z) (center_y: Z)  (PreH1 : ((-1000) <= x)) (PreH2 : (x <= 1000)) (PreH3 : ((-1000) <= y)) (PreH4 : (y <= 1000)) (PreH5 : ((-1000) <= center_x)) (PreH6 : (center_x <= 1000)) (PreH7 : ((-1000) <= center_y)) (PreH8 : (center_y <= 1000)),
  TT && emp 
|--
  “ (0 <= (((x - center_x ) * (x - center_x ) ) + ((y - center_y ) * (y - center_y ) ) )) ”
  &&  “ ((((x - center_x ) * (x - center_x ) ) + ((y - center_y ) * (y - center_y ) ) ) = (SquaredDistance (x) (y) (center_x) (center_y))) ”
  &&  emp
).

Definition squared_distance_return_wit_1_split_goal_1 :=
forall (x: Z) (y: Z) (center_x: Z) (center_y: Z)  (PreH1 : ((-1000) <= x)) (PreH2 : (x <= 1000)) (PreH3 : ((-1000) <= y)) (PreH4 : (y <= 1000)) (PreH5 : ((-1000) <= center_x)) (PreH6 : (center_x <= 1000)) (PreH7 : ((-1000) <= center_y)) (PreH8 : (center_y <= 1000)),
  (0 <= (((x - center_x ) * (x - center_x ) ) + ((y - center_y ) * (y - center_y ) ) ))
.

Definition squared_distance_return_wit_1_split_goal_2 :=
forall (x: Z) (y: Z) (center_x: Z) (center_y: Z)  (PreH1 : ((-1000) <= x)) (PreH2 : (x <= 1000)) (PreH3 : ((-1000) <= y)) (PreH4 : (y <= 1000)) (PreH5 : ((-1000) <= center_x)) (PreH6 : (center_x <= 1000)) (PreH7 : ((-1000) <= center_y)) (PreH8 : (center_y <= 1000)),
  ((((x - center_x ) * (x - center_x ) ) + ((y - center_y ) * (y - center_y ) ) ) = (SquaredDistance (x) (y) (center_x) (center_y)))
.

(*----- Function missile_interception -----*)

Definition missile_interception_safety_wit_1 :=
forall (xs: (@list Z)) (ys: (@list Z)) (x: Z) (y: Z) (n: Z) (x1: Z) (y1: Z) (x2: Z) (y2: Z) (bound: Z) (bucket: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (0 <= bound)) (PreH4 : (bound <= 8000000)) (PreH5 : ((-1000) <= x1)) (PreH6 : (x1 <= 1000)) (PreH7 : ((-1000) <= y1)) (PreH8 : (y1 <= 1000)) (PreH9 : ((-1000) <= x2)) (PreH10 : (x2 <= 1000)) (PreH11 : ((-1000) <= y2)) (PreH12 : (y2 <= 1000)) (PreH13 : (MissileInput xs ys x1 y1 x2 y2 n bound )),
  ((( &( "radius" ) )) # Int  |->_)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "x1" ) )) # Int  |-> x1)
  **  ((( &( "y1" ) )) # Int  |-> y1)
  **  ((( &( "x2" ) )) # Int  |-> x2)
  **  ((( &( "y2" ) )) # Int  |-> y2)
  **  ((( &( "bound" ) )) # Int  |-> bound)
  **  ((( &( "bucket" ) )) # Ptr  |-> bucket)
  **  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.undef_full bucket (bound + 1 ) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition missile_interception_safety_wit_2 :=
forall (xs: (@list Z)) (ys: (@list Z)) (x: Z) (y: Z) (n: Z) (x1: Z) (y1: Z) (x2: Z) (y2: Z) (bound: Z) (bucket: Z) (zeroes: (@list Z)) (radius: Z)  (PreH1 : (radius <= bound)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= bound)) (PreH5 : (bound <= 8000000)) (PreH6 : ((-1000) <= x1)) (PreH7 : (x1 <= 1000)) (PreH8 : ((-1000) <= y1)) (PreH9 : (y1 <= 1000)) (PreH10 : ((-1000) <= x2)) (PreH11 : (x2 <= 1000)) (PreH12 : ((-1000) <= y2)) (PreH13 : (y2 <= 1000)) (PreH14 : (0 <= radius)) (PreH15 : (radius <= (bound + 1 ))) (PreH16 : (MissileInput xs ys x1 y1 x2 y2 n bound )) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < radius)) -> (((@Znth Z) (k) (zeroes) (0)) = 0))),
  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "x1" ) )) # Int  |-> x1)
  **  ((( &( "y1" ) )) # Int  |-> y1)
  **  ((( &( "x2" ) )) # Int  |-> x2)
  **  ((( &( "y2" ) )) # Int  |-> y2)
  **  ((( &( "bound" ) )) # Int  |-> bound)
  **  ((( &( "bucket" ) )) # Ptr  |-> bucket)
  **  ((( &( "radius" ) )) # Int  |-> radius)
  **  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.seg bucket 0 radius zeroes )
  **  (IntArray.undef_seg bucket radius (bound + 1 ) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition missile_interception_safety_wit_3 :=
forall (xs: (@list Z)) (ys: (@list Z)) (x: Z) (y: Z) (n: Z) (x1: Z) (y1: Z) (x2: Z) (y2: Z) (bound: Z) (bucket: Z) (zeroes: (@list Z)) (radius: Z)  (PreH1 : (radius <= bound)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= bound)) (PreH5 : (bound <= 8000000)) (PreH6 : ((-1000) <= x1)) (PreH7 : (x1 <= 1000)) (PreH8 : ((-1000) <= y1)) (PreH9 : (y1 <= 1000)) (PreH10 : ((-1000) <= x2)) (PreH11 : (x2 <= 1000)) (PreH12 : ((-1000) <= y2)) (PreH13 : (y2 <= 1000)) (PreH14 : (0 <= radius)) (PreH15 : (radius <= (bound + 1 ))) (PreH16 : (MissileInput xs ys x1 y1 x2 y2 n bound )) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < radius)) -> (((@Znth Z) (k) (zeroes) (0)) = 0))),
  (IntArray.seg bucket 0 (radius + 1 ) ((@app Z) (zeroes) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg bucket (radius + 1 ) (bound + 1 ) )
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "x1" ) )) # Int  |-> x1)
  **  ((( &( "y1" ) )) # Int  |-> y1)
  **  ((( &( "x2" ) )) # Int  |-> x2)
  **  ((( &( "y2" ) )) # Int  |-> y2)
  **  ((( &( "bound" ) )) # Int  |-> bound)
  **  ((( &( "bucket" ) )) # Ptr  |-> bucket)
  **  ((( &( "radius" ) )) # Int  |-> radius)
  **  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
|--
  “ ((radius + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (radius + 1 )) ”
.

Definition missile_interception_safety_wit_4 :=
forall (xs: (@list Z)) (ys: (@list Z)) (x: Z) (y: Z) (n: Z) (x1: Z) (y1: Z) (x2: Z) (y2: Z) (bound: Z) (bucket: Z) (zeroes: (@list Z)) (radius: Z)  (PreH1 : (radius <= bound)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= bound)) (PreH5 : (bound <= 8000000)) (PreH6 : ((-1000) <= x1)) (PreH7 : (x1 <= 1000)) (PreH8 : ((-1000) <= y1)) (PreH9 : (y1 <= 1000)) (PreH10 : ((-1000) <= x2)) (PreH11 : (x2 <= 1000)) (PreH12 : ((-1000) <= y2)) (PreH13 : (y2 <= 1000)) (PreH14 : (0 <= radius)) (PreH15 : (radius <= (bound + 1 ))) (PreH16 : (MissileInput xs ys x1 y1 x2 y2 n bound )) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < radius)) -> (((@Znth Z) (k) (zeroes) (0)) = 0))),
  (IntArray.seg bucket 0 (radius + 1 ) ((@app Z) (zeroes) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg bucket (radius + 1 ) (bound + 1 ) )
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "x1" ) )) # Int  |-> x1)
  **  ((( &( "y1" ) )) # Int  |-> y1)
  **  ((( &( "x2" ) )) # Int  |-> x2)
  **  ((( &( "y2" ) )) # Int  |-> y2)
  **  ((( &( "bound" ) )) # Int  |-> bound)
  **  ((( &( "bucket" ) )) # Ptr  |-> bucket)
  **  ((( &( "radius" ) )) # Int  |-> radius)
  **  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition missile_interception_safety_wit_5 :=
forall (xs: (@list Z)) (ys: (@list Z)) (x: Z) (y: Z) (n: Z) (x1: Z) (y1: Z) (x2: Z) (y2: Z) (bound: Z) (bucket: Z) (zeroes: (@list Z)) (radius: Z)  (PreH1 : (radius > bound)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= bound)) (PreH5 : (bound <= 8000000)) (PreH6 : ((-1000) <= x1)) (PreH7 : (x1 <= 1000)) (PreH8 : ((-1000) <= y1)) (PreH9 : (y1 <= 1000)) (PreH10 : ((-1000) <= x2)) (PreH11 : (x2 <= 1000)) (PreH12 : ((-1000) <= y2)) (PreH13 : (y2 <= 1000)) (PreH14 : (0 <= radius)) (PreH15 : (radius <= (bound + 1 ))) (PreH16 : (MissileInput xs ys x1 y1 x2 y2 n bound )) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < radius)) -> (((@Znth Z) (k) (zeroes) (0)) = 0))),
  ((( &( "point" ) )) # Int  |->_)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "x1" ) )) # Int  |-> x1)
  **  ((( &( "y1" ) )) # Int  |-> y1)
  **  ((( &( "x2" ) )) # Int  |-> x2)
  **  ((( &( "y2" ) )) # Int  |-> y2)
  **  ((( &( "bound" ) )) # Int  |-> bound)
  **  ((( &( "bucket" ) )) # Ptr  |-> bucket)
  **  ((( &( "radius" ) )) # Int  |-> radius)
  **  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.seg bucket 0 radius zeroes )
  **  (IntArray.undef_seg bucket radius (bound + 1 ) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition missile_interception_safety_wit_6 :=
forall (xs: (@list Z)) (ys: (@list Z)) (x: Z) (y: Z) (n: Z) (x1: Z) (y1: Z) (x2: Z) (y2: Z) (bound: Z) (bucket: Z) (buckets: (@list Z)) (point: Z) (radius: Z) (first: Z) (second: Z)  (PreH1 : (second > (Znth first buckets 0))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= bound)) (PreH5 : (bound <= 8000000)) (PreH6 : ((-1000) <= x1)) (PreH7 : (x1 <= 1000)) (PreH8 : ((-1000) <= y1)) (PreH9 : (y1 <= 1000)) (PreH10 : ((-1000) <= x2)) (PreH11 : (x2 <= 1000)) (PreH12 : ((-1000) <= y2)) (PreH13 : (y2 <= 1000)) (PreH14 : (0 <= point)) (PreH15 : (point < n)) (PreH16 : (radius = (bound + 1 ))) (PreH17 : (first = (SquaredDistance (((@Znth Z) (point) (xs) (0))) (((@Znth Z) (point) (ys) (0))) (x1) (y1)))) (PreH18 : (second = (SquaredDistance (((@Znth Z) (point) (xs) (0))) (((@Znth Z) (point) (ys) (0))) (x2) (y2)))) (PreH19 : (0 <= first)) (PreH20 : (first <= bound)) (PreH21 : (0 <= second)) (PreH22 : (second <= bound)) (PreH23 : (MissileInput xs ys x1 y1 x2 y2 n bound )) (PreH24 : forall (k : Z), (((0 <= k) /\ (k <= bound)) -> ((0 <= ((@Znth Z) (k) (buckets) (0))) /\ (((@Znth Z) (k) (buckets) (0)) <= bound)))) (PreH25 : (MissileBuckets xs ys x1 y1 x2 y2 point bound buckets )),
  (IntArray.full bucket (bound + 1 ) ((@replace_Znth Z) (first) (second) (buckets)) )
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "x1" ) )) # Int  |-> x1)
  **  ((( &( "y1" ) )) # Int  |-> y1)
  **  ((( &( "x2" ) )) # Int  |-> x2)
  **  ((( &( "y2" ) )) # Int  |-> y2)
  **  ((( &( "bound" ) )) # Int  |-> bound)
  **  ((( &( "bucket" ) )) # Ptr  |-> bucket)
  **  ((( &( "point" ) )) # Int  |-> point)
  **  ((( &( "radius" ) )) # Int  |-> radius)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "second" ) )) # Int  |-> second)
  **  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
|--
  “ ((point + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (point + 1 )) ”
.

Definition missile_interception_safety_wit_7 :=
forall (xs: (@list Z)) (ys: (@list Z)) (x: Z) (y: Z) (n: Z) (x1: Z) (y1: Z) (x2: Z) (y2: Z) (bound: Z) (bucket: Z) (buckets: (@list Z)) (point: Z) (radius: Z) (first: Z) (second: Z)  (PreH1 : (second > (Znth first buckets 0))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= bound)) (PreH5 : (bound <= 8000000)) (PreH6 : ((-1000) <= x1)) (PreH7 : (x1 <= 1000)) (PreH8 : ((-1000) <= y1)) (PreH9 : (y1 <= 1000)) (PreH10 : ((-1000) <= x2)) (PreH11 : (x2 <= 1000)) (PreH12 : ((-1000) <= y2)) (PreH13 : (y2 <= 1000)) (PreH14 : (0 <= point)) (PreH15 : (point < n)) (PreH16 : (radius = (bound + 1 ))) (PreH17 : (first = (SquaredDistance (((@Znth Z) (point) (xs) (0))) (((@Znth Z) (point) (ys) (0))) (x1) (y1)))) (PreH18 : (second = (SquaredDistance (((@Znth Z) (point) (xs) (0))) (((@Znth Z) (point) (ys) (0))) (x2) (y2)))) (PreH19 : (0 <= first)) (PreH20 : (first <= bound)) (PreH21 : (0 <= second)) (PreH22 : (second <= bound)) (PreH23 : (MissileInput xs ys x1 y1 x2 y2 n bound )) (PreH24 : forall (k : Z), (((0 <= k) /\ (k <= bound)) -> ((0 <= ((@Znth Z) (k) (buckets) (0))) /\ (((@Znth Z) (k) (buckets) (0)) <= bound)))) (PreH25 : (MissileBuckets xs ys x1 y1 x2 y2 point bound buckets )),
  (IntArray.full bucket (bound + 1 ) ((@replace_Znth Z) (first) (second) (buckets)) )
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "x1" ) )) # Int  |-> x1)
  **  ((( &( "y1" ) )) # Int  |-> y1)
  **  ((( &( "x2" ) )) # Int  |-> x2)
  **  ((( &( "y2" ) )) # Int  |-> y2)
  **  ((( &( "bound" ) )) # Int  |-> bound)
  **  ((( &( "bucket" ) )) # Ptr  |-> bucket)
  **  ((( &( "point" ) )) # Int  |-> point)
  **  ((( &( "radius" ) )) # Int  |-> radius)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "second" ) )) # Int  |-> second)
  **  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition missile_interception_safety_wit_8 :=
forall (xs: (@list Z)) (ys: (@list Z)) (x: Z) (y: Z) (n: Z) (x1: Z) (y1: Z) (x2: Z) (y2: Z) (bound: Z) (bucket: Z) (buckets: (@list Z)) (point: Z) (radius: Z) (first: Z) (second: Z)  (PreH1 : (second <= (Znth first buckets 0))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= bound)) (PreH5 : (bound <= 8000000)) (PreH6 : ((-1000) <= x1)) (PreH7 : (x1 <= 1000)) (PreH8 : ((-1000) <= y1)) (PreH9 : (y1 <= 1000)) (PreH10 : ((-1000) <= x2)) (PreH11 : (x2 <= 1000)) (PreH12 : ((-1000) <= y2)) (PreH13 : (y2 <= 1000)) (PreH14 : (0 <= point)) (PreH15 : (point < n)) (PreH16 : (radius = (bound + 1 ))) (PreH17 : (first = (SquaredDistance (((@Znth Z) (point) (xs) (0))) (((@Znth Z) (point) (ys) (0))) (x1) (y1)))) (PreH18 : (second = (SquaredDistance (((@Znth Z) (point) (xs) (0))) (((@Znth Z) (point) (ys) (0))) (x2) (y2)))) (PreH19 : (0 <= first)) (PreH20 : (first <= bound)) (PreH21 : (0 <= second)) (PreH22 : (second <= bound)) (PreH23 : (MissileInput xs ys x1 y1 x2 y2 n bound )) (PreH24 : forall (k : Z), (((0 <= k) /\ (k <= bound)) -> ((0 <= ((@Znth Z) (k) (buckets) (0))) /\ (((@Znth Z) (k) (buckets) (0)) <= bound)))) (PreH25 : (MissileBuckets xs ys x1 y1 x2 y2 point bound buckets )),
  (IntArray.full bucket (bound + 1 ) buckets )
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "x1" ) )) # Int  |-> x1)
  **  ((( &( "y1" ) )) # Int  |-> y1)
  **  ((( &( "x2" ) )) # Int  |-> x2)
  **  ((( &( "y2" ) )) # Int  |-> y2)
  **  ((( &( "bound" ) )) # Int  |-> bound)
  **  ((( &( "bucket" ) )) # Ptr  |-> bucket)
  **  ((( &( "point" ) )) # Int  |-> point)
  **  ((( &( "radius" ) )) # Int  |-> radius)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "second" ) )) # Int  |-> second)
  **  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
|--
  “ ((point + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (point + 1 )) ”
.

Definition missile_interception_safety_wit_9 :=
forall (xs: (@list Z)) (ys: (@list Z)) (x: Z) (y: Z) (n: Z) (x1: Z) (y1: Z) (x2: Z) (y2: Z) (bound: Z) (bucket: Z) (buckets: (@list Z)) (point: Z) (radius: Z) (first: Z) (second: Z)  (PreH1 : (second <= (Znth first buckets 0))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= bound)) (PreH5 : (bound <= 8000000)) (PreH6 : ((-1000) <= x1)) (PreH7 : (x1 <= 1000)) (PreH8 : ((-1000) <= y1)) (PreH9 : (y1 <= 1000)) (PreH10 : ((-1000) <= x2)) (PreH11 : (x2 <= 1000)) (PreH12 : ((-1000) <= y2)) (PreH13 : (y2 <= 1000)) (PreH14 : (0 <= point)) (PreH15 : (point < n)) (PreH16 : (radius = (bound + 1 ))) (PreH17 : (first = (SquaredDistance (((@Znth Z) (point) (xs) (0))) (((@Znth Z) (point) (ys) (0))) (x1) (y1)))) (PreH18 : (second = (SquaredDistance (((@Znth Z) (point) (xs) (0))) (((@Znth Z) (point) (ys) (0))) (x2) (y2)))) (PreH19 : (0 <= first)) (PreH20 : (first <= bound)) (PreH21 : (0 <= second)) (PreH22 : (second <= bound)) (PreH23 : (MissileInput xs ys x1 y1 x2 y2 n bound )) (PreH24 : forall (k : Z), (((0 <= k) /\ (k <= bound)) -> ((0 <= ((@Znth Z) (k) (buckets) (0))) /\ (((@Znth Z) (k) (buckets) (0)) <= bound)))) (PreH25 : (MissileBuckets xs ys x1 y1 x2 y2 point bound buckets )),
  (IntArray.full bucket (bound + 1 ) buckets )
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "x1" ) )) # Int  |-> x1)
  **  ((( &( "y1" ) )) # Int  |-> y1)
  **  ((( &( "x2" ) )) # Int  |-> x2)
  **  ((( &( "y2" ) )) # Int  |-> y2)
  **  ((( &( "bound" ) )) # Int  |-> bound)
  **  ((( &( "bucket" ) )) # Ptr  |-> bucket)
  **  ((( &( "point" ) )) # Int  |-> point)
  **  ((( &( "radius" ) )) # Int  |-> radius)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "second" ) )) # Int  |-> second)
  **  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition missile_interception_safety_wit_10 :=
forall (xs: (@list Z)) (ys: (@list Z)) (x: Z) (y: Z) (n: Z) (x1: Z) (y1: Z) (x2: Z) (y2: Z) (bound: Z) (bucket: Z) (buckets: (@list Z)) (point: Z) (radius: Z)  (PreH1 : (point >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= bound)) (PreH5 : (bound <= 8000000)) (PreH6 : ((-1000) <= x1)) (PreH7 : (x1 <= 1000)) (PreH8 : ((-1000) <= y1)) (PreH9 : (y1 <= 1000)) (PreH10 : ((-1000) <= x2)) (PreH11 : (x2 <= 1000)) (PreH12 : ((-1000) <= y2)) (PreH13 : (y2 <= 1000)) (PreH14 : (0 <= point)) (PreH15 : (point <= n)) (PreH16 : (radius = (bound + 1 ))) (PreH17 : (MissileInput xs ys x1 y1 x2 y2 n bound )) (PreH18 : forall (k : Z), (((0 <= k) /\ (k <= bound)) -> ((0 <= ((@Znth Z) (k) (buckets) (0))) /\ (((@Znth Z) (k) (buckets) (0)) <= bound)))) (PreH19 : (MissileBuckets xs ys x1 y1 x2 y2 point bound buckets )),
  ((( &( "needed" ) )) # Int  |->_)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "x1" ) )) # Int  |-> x1)
  **  ((( &( "y1" ) )) # Int  |-> y1)
  **  ((( &( "x2" ) )) # Int  |-> x2)
  **  ((( &( "y2" ) )) # Int  |-> y2)
  **  ((( &( "bound" ) )) # Int  |-> bound)
  **  ((( &( "bucket" ) )) # Ptr  |-> bucket)
  **  ((( &( "point" ) )) # Int  |-> point)
  **  ((( &( "radius" ) )) # Int  |-> radius)
  **  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.full bucket (bound + 1 ) buckets )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition missile_interception_safety_wit_11 :=
forall (xs: (@list Z)) (ys: (@list Z)) (x: Z) (y: Z) (n: Z) (x1: Z) (y1: Z) (x2: Z) (y2: Z) (bound: Z) (bucket: Z) (buckets: (@list Z)) (radius: Z) (point: Z) (needed: Z) (answer: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (0 <= bound)) (PreH4 : (bound <= 8000000)) (PreH5 : ((-1) <= radius)) (PreH6 : (radius <= bound)) (PreH7 : (point = n)) (PreH8 : (0 <= needed)) (PreH9 : (needed <= bound)) (PreH10 : (0 <= answer)) (PreH11 : (answer <= bound)) (PreH12 : (MissileInput xs ys x1 y1 x2 y2 n bound )) (PreH13 : forall (k : Z), (((0 <= k) /\ (k <= bound)) -> ((0 <= ((@Znth Z) (k) (buckets) (0))) /\ (((@Znth Z) (k) (buckets) (0)) <= bound)))) (PreH14 : (MissileBuckets xs ys x1 y1 x2 y2 n bound buckets )) (PreH15 : (MissileRemainingRadius xs ys x1 y1 x2 y2 radius needed )) (PreH16 : (MissilePartialOptimum xs ys x1 y1 x2 y2 (radius + 1 ) bound answer )),
  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "x1" ) )) # Int  |-> x1)
  **  ((( &( "y1" ) )) # Int  |-> y1)
  **  ((( &( "x2" ) )) # Int  |-> x2)
  **  ((( &( "y2" ) )) # Int  |-> y2)
  **  ((( &( "bound" ) )) # Int  |-> bound)
  **  ((( &( "bucket" ) )) # Ptr  |-> bucket)
  **  ((( &( "radius" ) )) # Int  |-> radius)
  **  ((( &( "point" ) )) # Int  |-> point)
  **  ((( &( "needed" ) )) # Int  |-> needed)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.full bucket (bound + 1 ) buckets )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition missile_interception_safety_wit_12 :=
forall (xs: (@list Z)) (ys: (@list Z)) (x: Z) (y: Z) (n: Z) (x1: Z) (y1: Z) (x2: Z) (y2: Z) (bound: Z) (bucket: Z) (buckets: (@list Z)) (radius: Z) (point: Z) (needed: Z) (answer: Z)  (PreH1 : (radius >= 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= bound)) (PreH5 : (bound <= 8000000)) (PreH6 : ((-1) <= radius)) (PreH7 : (radius <= bound)) (PreH8 : (point = n)) (PreH9 : (0 <= needed)) (PreH10 : (needed <= bound)) (PreH11 : (0 <= answer)) (PreH12 : (answer <= bound)) (PreH13 : (MissileInput xs ys x1 y1 x2 y2 n bound )) (PreH14 : forall (k : Z), (((0 <= k) /\ (k <= bound)) -> ((0 <= ((@Znth Z) (k) (buckets) (0))) /\ (((@Znth Z) (k) (buckets) (0)) <= bound)))) (PreH15 : (MissileBuckets xs ys x1 y1 x2 y2 n bound buckets )) (PreH16 : (MissileRemainingRadius xs ys x1 y1 x2 y2 radius needed )) (PreH17 : (MissilePartialOptimum xs ys x1 y1 x2 y2 (radius + 1 ) bound answer )),
  ((( &( "cost" ) )) # Int  |->_)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "x1" ) )) # Int  |-> x1)
  **  ((( &( "y1" ) )) # Int  |-> y1)
  **  ((( &( "x2" ) )) # Int  |-> x2)
  **  ((( &( "y2" ) )) # Int  |-> y2)
  **  ((( &( "bound" ) )) # Int  |-> bound)
  **  ((( &( "bucket" ) )) # Ptr  |-> bucket)
  **  ((( &( "radius" ) )) # Int  |-> radius)
  **  ((( &( "point" ) )) # Int  |-> point)
  **  ((( &( "needed" ) )) # Int  |-> needed)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.full bucket (bound + 1 ) buckets )
|--
  “ ((radius + needed ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (radius + needed )) ”
.

Definition missile_interception_safety_wit_13 :=
forall (xs: (@list Z)) (ys: (@list Z)) (x: Z) (y: Z) (n: Z) (x1: Z) (y1: Z) (x2: Z) (y2: Z) (bound: Z) (bucket: Z) (buckets: (@list Z)) (radius: Z) (point: Z) (needed: Z) (answer: Z)  (PreH1 : ((Znth radius buckets 0) > needed)) (PreH2 : ((radius + needed ) < answer)) (PreH3 : (radius >= 0)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (0 <= bound)) (PreH7 : (bound <= 8000000)) (PreH8 : ((-1) <= radius)) (PreH9 : (radius <= bound)) (PreH10 : (point = n)) (PreH11 : (0 <= needed)) (PreH12 : (needed <= bound)) (PreH13 : (0 <= answer)) (PreH14 : (answer <= bound)) (PreH15 : (MissileInput xs ys x1 y1 x2 y2 n bound )) (PreH16 : forall (k : Z), (((0 <= k) /\ (k <= bound)) -> ((0 <= ((@Znth Z) (k) (buckets) (0))) /\ (((@Znth Z) (k) (buckets) (0)) <= bound)))) (PreH17 : (MissileBuckets xs ys x1 y1 x2 y2 n bound buckets )) (PreH18 : (MissileRemainingRadius xs ys x1 y1 x2 y2 radius needed )) (PreH19 : (MissilePartialOptimum xs ys x1 y1 x2 y2 (radius + 1 ) bound answer )),
  (IntArray.full bucket (bound + 1 ) buckets )
  **  ((( &( "cost" ) )) # Int  |-> (radius + needed ))
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "x1" ) )) # Int  |-> x1)
  **  ((( &( "y1" ) )) # Int  |-> y1)
  **  ((( &( "x2" ) )) # Int  |-> x2)
  **  ((( &( "y2" ) )) # Int  |-> y2)
  **  ((( &( "bound" ) )) # Int  |-> bound)
  **  ((( &( "bucket" ) )) # Ptr  |-> bucket)
  **  ((( &( "radius" ) )) # Int  |-> radius)
  **  ((( &( "point" ) )) # Int  |-> point)
  **  ((( &( "needed" ) )) # Int  |-> (Znth radius buckets 0))
  **  ((( &( "answer" ) )) # Int  |-> (radius + needed ))
  **  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
|--
  “ ((radius - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (radius - 1 )) ”
.

Definition missile_interception_safety_wit_14 :=
forall (xs: (@list Z)) (ys: (@list Z)) (x: Z) (y: Z) (n: Z) (x1: Z) (y1: Z) (x2: Z) (y2: Z) (bound: Z) (bucket: Z) (buckets: (@list Z)) (radius: Z) (point: Z) (needed: Z) (answer: Z)  (PreH1 : ((Znth radius buckets 0) > needed)) (PreH2 : ((radius + needed ) < answer)) (PreH3 : (radius >= 0)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (0 <= bound)) (PreH7 : (bound <= 8000000)) (PreH8 : ((-1) <= radius)) (PreH9 : (radius <= bound)) (PreH10 : (point = n)) (PreH11 : (0 <= needed)) (PreH12 : (needed <= bound)) (PreH13 : (0 <= answer)) (PreH14 : (answer <= bound)) (PreH15 : (MissileInput xs ys x1 y1 x2 y2 n bound )) (PreH16 : forall (k : Z), (((0 <= k) /\ (k <= bound)) -> ((0 <= ((@Znth Z) (k) (buckets) (0))) /\ (((@Znth Z) (k) (buckets) (0)) <= bound)))) (PreH17 : (MissileBuckets xs ys x1 y1 x2 y2 n bound buckets )) (PreH18 : (MissileRemainingRadius xs ys x1 y1 x2 y2 radius needed )) (PreH19 : (MissilePartialOptimum xs ys x1 y1 x2 y2 (radius + 1 ) bound answer )),
  (IntArray.full bucket (bound + 1 ) buckets )
  **  ((( &( "cost" ) )) # Int  |-> (radius + needed ))
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "x1" ) )) # Int  |-> x1)
  **  ((( &( "y1" ) )) # Int  |-> y1)
  **  ((( &( "x2" ) )) # Int  |-> x2)
  **  ((( &( "y2" ) )) # Int  |-> y2)
  **  ((( &( "bound" ) )) # Int  |-> bound)
  **  ((( &( "bucket" ) )) # Ptr  |-> bucket)
  **  ((( &( "radius" ) )) # Int  |-> radius)
  **  ((( &( "point" ) )) # Int  |-> point)
  **  ((( &( "needed" ) )) # Int  |-> (Znth radius buckets 0))
  **  ((( &( "answer" ) )) # Int  |-> (radius + needed ))
  **  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition missile_interception_safety_wit_15 :=
forall (xs: (@list Z)) (ys: (@list Z)) (x: Z) (y: Z) (n: Z) (x1: Z) (y1: Z) (x2: Z) (y2: Z) (bound: Z) (bucket: Z) (buckets: (@list Z)) (radius: Z) (point: Z) (needed: Z) (answer: Z)  (PreH1 : ((Znth radius buckets 0) > needed)) (PreH2 : ((radius + needed ) >= answer)) (PreH3 : (radius >= 0)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (0 <= bound)) (PreH7 : (bound <= 8000000)) (PreH8 : ((-1) <= radius)) (PreH9 : (radius <= bound)) (PreH10 : (point = n)) (PreH11 : (0 <= needed)) (PreH12 : (needed <= bound)) (PreH13 : (0 <= answer)) (PreH14 : (answer <= bound)) (PreH15 : (MissileInput xs ys x1 y1 x2 y2 n bound )) (PreH16 : forall (k : Z), (((0 <= k) /\ (k <= bound)) -> ((0 <= ((@Znth Z) (k) (buckets) (0))) /\ (((@Znth Z) (k) (buckets) (0)) <= bound)))) (PreH17 : (MissileBuckets xs ys x1 y1 x2 y2 n bound buckets )) (PreH18 : (MissileRemainingRadius xs ys x1 y1 x2 y2 radius needed )) (PreH19 : (MissilePartialOptimum xs ys x1 y1 x2 y2 (radius + 1 ) bound answer )),
  (IntArray.full bucket (bound + 1 ) buckets )
  **  ((( &( "cost" ) )) # Int  |-> (radius + needed ))
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "x1" ) )) # Int  |-> x1)
  **  ((( &( "y1" ) )) # Int  |-> y1)
  **  ((( &( "x2" ) )) # Int  |-> x2)
  **  ((( &( "y2" ) )) # Int  |-> y2)
  **  ((( &( "bound" ) )) # Int  |-> bound)
  **  ((( &( "bucket" ) )) # Ptr  |-> bucket)
  **  ((( &( "radius" ) )) # Int  |-> radius)
  **  ((( &( "point" ) )) # Int  |-> point)
  **  ((( &( "needed" ) )) # Int  |-> (Znth radius buckets 0))
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
|--
  “ ((radius - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (radius - 1 )) ”
.

Definition missile_interception_safety_wit_16 :=
forall (xs: (@list Z)) (ys: (@list Z)) (x: Z) (y: Z) (n: Z) (x1: Z) (y1: Z) (x2: Z) (y2: Z) (bound: Z) (bucket: Z) (buckets: (@list Z)) (radius: Z) (point: Z) (needed: Z) (answer: Z)  (PreH1 : ((Znth radius buckets 0) > needed)) (PreH2 : ((radius + needed ) >= answer)) (PreH3 : (radius >= 0)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (0 <= bound)) (PreH7 : (bound <= 8000000)) (PreH8 : ((-1) <= radius)) (PreH9 : (radius <= bound)) (PreH10 : (point = n)) (PreH11 : (0 <= needed)) (PreH12 : (needed <= bound)) (PreH13 : (0 <= answer)) (PreH14 : (answer <= bound)) (PreH15 : (MissileInput xs ys x1 y1 x2 y2 n bound )) (PreH16 : forall (k : Z), (((0 <= k) /\ (k <= bound)) -> ((0 <= ((@Znth Z) (k) (buckets) (0))) /\ (((@Znth Z) (k) (buckets) (0)) <= bound)))) (PreH17 : (MissileBuckets xs ys x1 y1 x2 y2 n bound buckets )) (PreH18 : (MissileRemainingRadius xs ys x1 y1 x2 y2 radius needed )) (PreH19 : (MissilePartialOptimum xs ys x1 y1 x2 y2 (radius + 1 ) bound answer )),
  (IntArray.full bucket (bound + 1 ) buckets )
  **  ((( &( "cost" ) )) # Int  |-> (radius + needed ))
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "x1" ) )) # Int  |-> x1)
  **  ((( &( "y1" ) )) # Int  |-> y1)
  **  ((( &( "x2" ) )) # Int  |-> x2)
  **  ((( &( "y2" ) )) # Int  |-> y2)
  **  ((( &( "bound" ) )) # Int  |-> bound)
  **  ((( &( "bucket" ) )) # Ptr  |-> bucket)
  **  ((( &( "radius" ) )) # Int  |-> radius)
  **  ((( &( "point" ) )) # Int  |-> point)
  **  ((( &( "needed" ) )) # Int  |-> (Znth radius buckets 0))
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition missile_interception_safety_wit_17 :=
forall (xs: (@list Z)) (ys: (@list Z)) (x: Z) (y: Z) (n: Z) (x1: Z) (y1: Z) (x2: Z) (y2: Z) (bound: Z) (bucket: Z) (buckets: (@list Z)) (radius: Z) (point: Z) (needed: Z) (answer: Z)  (PreH1 : ((Znth radius buckets 0) <= needed)) (PreH2 : ((radius + needed ) < answer)) (PreH3 : (radius >= 0)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (0 <= bound)) (PreH7 : (bound <= 8000000)) (PreH8 : ((-1) <= radius)) (PreH9 : (radius <= bound)) (PreH10 : (point = n)) (PreH11 : (0 <= needed)) (PreH12 : (needed <= bound)) (PreH13 : (0 <= answer)) (PreH14 : (answer <= bound)) (PreH15 : (MissileInput xs ys x1 y1 x2 y2 n bound )) (PreH16 : forall (k : Z), (((0 <= k) /\ (k <= bound)) -> ((0 <= ((@Znth Z) (k) (buckets) (0))) /\ (((@Znth Z) (k) (buckets) (0)) <= bound)))) (PreH17 : (MissileBuckets xs ys x1 y1 x2 y2 n bound buckets )) (PreH18 : (MissileRemainingRadius xs ys x1 y1 x2 y2 radius needed )) (PreH19 : (MissilePartialOptimum xs ys x1 y1 x2 y2 (radius + 1 ) bound answer )),
  (IntArray.full bucket (bound + 1 ) buckets )
  **  ((( &( "cost" ) )) # Int  |-> (radius + needed ))
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "x1" ) )) # Int  |-> x1)
  **  ((( &( "y1" ) )) # Int  |-> y1)
  **  ((( &( "x2" ) )) # Int  |-> x2)
  **  ((( &( "y2" ) )) # Int  |-> y2)
  **  ((( &( "bound" ) )) # Int  |-> bound)
  **  ((( &( "bucket" ) )) # Ptr  |-> bucket)
  **  ((( &( "radius" ) )) # Int  |-> radius)
  **  ((( &( "point" ) )) # Int  |-> point)
  **  ((( &( "needed" ) )) # Int  |-> needed)
  **  ((( &( "answer" ) )) # Int  |-> (radius + needed ))
  **  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
|--
  “ ((radius - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (radius - 1 )) ”
.

Definition missile_interception_safety_wit_18 :=
forall (xs: (@list Z)) (ys: (@list Z)) (x: Z) (y: Z) (n: Z) (x1: Z) (y1: Z) (x2: Z) (y2: Z) (bound: Z) (bucket: Z) (buckets: (@list Z)) (radius: Z) (point: Z) (needed: Z) (answer: Z)  (PreH1 : ((Znth radius buckets 0) <= needed)) (PreH2 : ((radius + needed ) < answer)) (PreH3 : (radius >= 0)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (0 <= bound)) (PreH7 : (bound <= 8000000)) (PreH8 : ((-1) <= radius)) (PreH9 : (radius <= bound)) (PreH10 : (point = n)) (PreH11 : (0 <= needed)) (PreH12 : (needed <= bound)) (PreH13 : (0 <= answer)) (PreH14 : (answer <= bound)) (PreH15 : (MissileInput xs ys x1 y1 x2 y2 n bound )) (PreH16 : forall (k : Z), (((0 <= k) /\ (k <= bound)) -> ((0 <= ((@Znth Z) (k) (buckets) (0))) /\ (((@Znth Z) (k) (buckets) (0)) <= bound)))) (PreH17 : (MissileBuckets xs ys x1 y1 x2 y2 n bound buckets )) (PreH18 : (MissileRemainingRadius xs ys x1 y1 x2 y2 radius needed )) (PreH19 : (MissilePartialOptimum xs ys x1 y1 x2 y2 (radius + 1 ) bound answer )),
  (IntArray.full bucket (bound + 1 ) buckets )
  **  ((( &( "cost" ) )) # Int  |-> (radius + needed ))
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "x1" ) )) # Int  |-> x1)
  **  ((( &( "y1" ) )) # Int  |-> y1)
  **  ((( &( "x2" ) )) # Int  |-> x2)
  **  ((( &( "y2" ) )) # Int  |-> y2)
  **  ((( &( "bound" ) )) # Int  |-> bound)
  **  ((( &( "bucket" ) )) # Ptr  |-> bucket)
  **  ((( &( "radius" ) )) # Int  |-> radius)
  **  ((( &( "point" ) )) # Int  |-> point)
  **  ((( &( "needed" ) )) # Int  |-> needed)
  **  ((( &( "answer" ) )) # Int  |-> (radius + needed ))
  **  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition missile_interception_safety_wit_19 :=
forall (xs: (@list Z)) (ys: (@list Z)) (x: Z) (y: Z) (n: Z) (x1: Z) (y1: Z) (x2: Z) (y2: Z) (bound: Z) (bucket: Z) (buckets: (@list Z)) (radius: Z) (point: Z) (needed: Z) (answer: Z)  (PreH1 : ((Znth radius buckets 0) <= needed)) (PreH2 : ((radius + needed ) >= answer)) (PreH3 : (radius >= 0)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (0 <= bound)) (PreH7 : (bound <= 8000000)) (PreH8 : ((-1) <= radius)) (PreH9 : (radius <= bound)) (PreH10 : (point = n)) (PreH11 : (0 <= needed)) (PreH12 : (needed <= bound)) (PreH13 : (0 <= answer)) (PreH14 : (answer <= bound)) (PreH15 : (MissileInput xs ys x1 y1 x2 y2 n bound )) (PreH16 : forall (k : Z), (((0 <= k) /\ (k <= bound)) -> ((0 <= ((@Znth Z) (k) (buckets) (0))) /\ (((@Znth Z) (k) (buckets) (0)) <= bound)))) (PreH17 : (MissileBuckets xs ys x1 y1 x2 y2 n bound buckets )) (PreH18 : (MissileRemainingRadius xs ys x1 y1 x2 y2 radius needed )) (PreH19 : (MissilePartialOptimum xs ys x1 y1 x2 y2 (radius + 1 ) bound answer )),
  (IntArray.full bucket (bound + 1 ) buckets )
  **  ((( &( "cost" ) )) # Int  |-> (radius + needed ))
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "x1" ) )) # Int  |-> x1)
  **  ((( &( "y1" ) )) # Int  |-> y1)
  **  ((( &( "x2" ) )) # Int  |-> x2)
  **  ((( &( "y2" ) )) # Int  |-> y2)
  **  ((( &( "bound" ) )) # Int  |-> bound)
  **  ((( &( "bucket" ) )) # Ptr  |-> bucket)
  **  ((( &( "radius" ) )) # Int  |-> radius)
  **  ((( &( "point" ) )) # Int  |-> point)
  **  ((( &( "needed" ) )) # Int  |-> needed)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
|--
  “ ((radius - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (radius - 1 )) ”
.

Definition missile_interception_safety_wit_20 :=
forall (xs: (@list Z)) (ys: (@list Z)) (x: Z) (y: Z) (n: Z) (x1: Z) (y1: Z) (x2: Z) (y2: Z) (bound: Z) (bucket: Z) (buckets: (@list Z)) (radius: Z) (point: Z) (needed: Z) (answer: Z)  (PreH1 : ((Znth radius buckets 0) <= needed)) (PreH2 : ((radius + needed ) >= answer)) (PreH3 : (radius >= 0)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (0 <= bound)) (PreH7 : (bound <= 8000000)) (PreH8 : ((-1) <= radius)) (PreH9 : (radius <= bound)) (PreH10 : (point = n)) (PreH11 : (0 <= needed)) (PreH12 : (needed <= bound)) (PreH13 : (0 <= answer)) (PreH14 : (answer <= bound)) (PreH15 : (MissileInput xs ys x1 y1 x2 y2 n bound )) (PreH16 : forall (k : Z), (((0 <= k) /\ (k <= bound)) -> ((0 <= ((@Znth Z) (k) (buckets) (0))) /\ (((@Znth Z) (k) (buckets) (0)) <= bound)))) (PreH17 : (MissileBuckets xs ys x1 y1 x2 y2 n bound buckets )) (PreH18 : (MissileRemainingRadius xs ys x1 y1 x2 y2 radius needed )) (PreH19 : (MissilePartialOptimum xs ys x1 y1 x2 y2 (radius + 1 ) bound answer )),
  (IntArray.full bucket (bound + 1 ) buckets )
  **  ((( &( "cost" ) )) # Int  |-> (radius + needed ))
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "x1" ) )) # Int  |-> x1)
  **  ((( &( "y1" ) )) # Int  |-> y1)
  **  ((( &( "x2" ) )) # Int  |-> x2)
  **  ((( &( "y2" ) )) # Int  |-> y2)
  **  ((( &( "bound" ) )) # Int  |-> bound)
  **  ((( &( "bucket" ) )) # Ptr  |-> bucket)
  **  ((( &( "radius" ) )) # Int  |-> radius)
  **  ((( &( "point" ) )) # Int  |-> point)
  **  ((( &( "needed" ) )) # Int  |-> needed)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition missile_interception_entail_wit_1 :=
(
forall (xs: (@list Z)) (ys: (@list Z)) (x: Z) (y: Z) (n: Z) (x1: Z) (y1: Z) (x2: Z) (y2: Z) (bound: Z) (bucket: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (0 <= bound)) (PreH4 : (bound <= 8000000)) (PreH5 : ((-1000) <= x1)) (PreH6 : (x1 <= 1000)) (PreH7 : ((-1000) <= y1)) (PreH8 : (y1 <= 1000)) (PreH9 : ((-1000) <= x2)) (PreH10 : (x2 <= 1000)) (PreH11 : ((-1000) <= y2)) (PreH12 : (y2 <= 1000)) (PreH13 : (MissileInput xs ys x1 y1 x2 y2 n bound )),
  ((( &( "radius" ) )) # Int  |-> 0)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "x1" ) )) # Int  |-> x1)
  **  ((( &( "y1" ) )) # Int  |-> y1)
  **  ((( &( "x2" ) )) # Int  |-> x2)
  **  ((( &( "y2" ) )) # Int  |-> y2)
  **  ((( &( "bound" ) )) # Int  |-> bound)
  **  ((( &( "bucket" ) )) # Ptr  |-> bucket)
  **  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.undef_full bucket (bound + 1 ) )
|--
  EX (zeroes: (@list Z))  (radius: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= bound) ”
  &&  “ (bound <= 8000000) ”
  &&  “ ((-1000) <= x1) ”
  &&  “ (x1 <= 1000) ”
  &&  “ ((-1000) <= y1) ”
  &&  “ (y1 <= 1000) ”
  &&  “ ((-1000) <= x2) ”
  &&  “ (x2 <= 1000) ”
  &&  “ ((-1000) <= y2) ”
  &&  “ (y2 <= 1000) ”
  &&  “ (0 <= radius) ”
  &&  “ (radius <= (bound + 1 )) ”
  &&  “ (MissileInput xs ys x1 y1 x2 y2 n bound ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < radius)) -> (((@Znth Z) (k) (zeroes) (0)) = 0)) ”
  &&  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "x1" ) )) # Int  |-> x1)
  **  ((( &( "y1" ) )) # Int  |-> y1)
  **  ((( &( "x2" ) )) # Int  |-> x2)
  **  ((( &( "y2" ) )) # Int  |-> y2)
  **  ((( &( "bound" ) )) # Int  |-> bound)
  **  ((( &( "bucket" ) )) # Ptr  |-> bucket)
  **  ((( &( "radius" ) )) # Int  |-> radius)
  **  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.seg bucket 0 radius zeroes )
  **  (IntArray.undef_seg bucket radius (bound + 1 ) )
) \/
(
forall (xs: (@list Z)) (ys: (@list Z)) (n: Z) (x1: Z) (y1: Z) (x2: Z) (y2: Z) (bound: Z)  (PreH1 : (((@Zlength Z) (ys)) = n)) (PreH2 : (((@Zlength Z) (xs)) = n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= bound)) (PreH6 : (bound <= 8000000)) (PreH7 : ((-1000) <= x1)) (PreH8 : (x1 <= 1000)) (PreH9 : ((-1000) <= y1)) (PreH10 : (y1 <= 1000)) (PreH11 : ((-1000) <= x2)) (PreH12 : (x2 <= 1000)) (PreH13 : ((-1000) <= y2)) (PreH14 : (y2 <= 1000)) (PreH15 : (MissileInput xs ys x1 y1 x2 y2 n bound )),
  TT && emp 
|--
  “ forall (k : Z), (((0 <= k) /\ (k < 0)) -> (((@Znth Z) (k) ((@nil Z)) (0)) = 0)) ”
  &&  emp
).

Definition missile_interception_entail_wit_1_split_goal_1 :=
forall (xs: (@list Z)) (ys: (@list Z)) (n: Z) (x1: Z) (y1: Z) (x2: Z) (y2: Z) (bound: Z)  (PreH1 : (((@Zlength Z) (ys)) = n)) (PreH2 : (((@Zlength Z) (xs)) = n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= bound)) (PreH6 : (bound <= 8000000)) (PreH7 : ((-1000) <= x1)) (PreH8 : (x1 <= 1000)) (PreH9 : ((-1000) <= y1)) (PreH10 : (y1 <= 1000)) (PreH11 : ((-1000) <= x2)) (PreH12 : (x2 <= 1000)) (PreH13 : ((-1000) <= y2)) (PreH14 : (y2 <= 1000)) (PreH15 : (MissileInput xs ys x1 y1 x2 y2 n bound )),
  forall (k : Z), (((0 <= k) /\ (k < 0)) -> (((@Znth Z) (k) ((@nil Z)) (0)) = 0))
.

Definition missile_interception_entail_wit_2 :=
(
forall (xs: (@list Z)) (ys: (@list Z)) (x: Z) (y: Z) (n: Z) (x1: Z) (y1: Z) (x2: Z) (y2: Z) (bound: Z) (bucket: Z) (zeroes: (@list Z)) (radius: Z)  (PreH1 : (radius <= bound)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= bound)) (PreH5 : (bound <= 8000000)) (PreH6 : ((-1000) <= x1)) (PreH7 : (x1 <= 1000)) (PreH8 : ((-1000) <= y1)) (PreH9 : (y1 <= 1000)) (PreH10 : ((-1000) <= x2)) (PreH11 : (x2 <= 1000)) (PreH12 : ((-1000) <= y2)) (PreH13 : (y2 <= 1000)) (PreH14 : (0 <= radius)) (PreH15 : (radius <= (bound + 1 ))) (PreH16 : (MissileInput xs ys x1 y1 x2 y2 n bound )) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < radius)) -> (((@Znth Z) (k) (zeroes) (0)) = 0))),
  (IntArray.seg bucket 0 (radius + 1 ) ((@app Z) (zeroes) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg bucket (radius + 1 ) (bound + 1 ) )
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "x1" ) )) # Int  |-> x1)
  **  ((( &( "y1" ) )) # Int  |-> y1)
  **  ((( &( "x2" ) )) # Int  |-> x2)
  **  ((( &( "y2" ) )) # Int  |-> y2)
  **  ((( &( "bound" ) )) # Int  |-> bound)
  **  ((( &( "bucket" ) )) # Ptr  |-> bucket)
  **  ((( &( "radius" ) )) # Int  |-> (radius + 1 ))
  **  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
|--
  EX (zeroes_2: (@list Z))  (radius_2: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= bound) ”
  &&  “ (bound <= 8000000) ”
  &&  “ ((-1000) <= x1) ”
  &&  “ (x1 <= 1000) ”
  &&  “ ((-1000) <= y1) ”
  &&  “ (y1 <= 1000) ”
  &&  “ ((-1000) <= x2) ”
  &&  “ (x2 <= 1000) ”
  &&  “ ((-1000) <= y2) ”
  &&  “ (y2 <= 1000) ”
  &&  “ (0 <= radius_2) ”
  &&  “ (radius_2 <= (bound + 1 )) ”
  &&  “ (MissileInput xs ys x1 y1 x2 y2 n bound ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < radius_2)) -> (((@Znth Z) (k) (zeroes_2) (0)) = 0)) ”
  &&  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "x1" ) )) # Int  |-> x1)
  **  ((( &( "y1" ) )) # Int  |-> y1)
  **  ((( &( "x2" ) )) # Int  |-> x2)
  **  ((( &( "y2" ) )) # Int  |-> y2)
  **  ((( &( "bound" ) )) # Int  |-> bound)
  **  ((( &( "bucket" ) )) # Ptr  |-> bucket)
  **  ((( &( "radius" ) )) # Int  |-> radius_2)
  **  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.seg bucket 0 radius_2 zeroes_2 )
  **  (IntArray.undef_seg bucket radius_2 (bound + 1 ) )
) \/
(
forall (xs: (@list Z)) (ys: (@list Z)) (n: Z) (x1: Z) (y1: Z) (x2: Z) (y2: Z) (bound: Z) (zeroes: (@list Z)) (radius: Z)  (PreH1 : (((@Zlength Z) (((@app Z) (zeroes) (((@cons Z) (0) ((@nil Z))))))) = ((radius + 1 ) - 0 ))) (PreH2 : (((@Zlength Z) (ys)) = n)) (PreH3 : (((@Zlength Z) (xs)) = n)) (PreH4 : (radius <= bound)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (0 <= bound)) (PreH8 : (bound <= 8000000)) (PreH9 : ((-1000) <= x1)) (PreH10 : (x1 <= 1000)) (PreH11 : ((-1000) <= y1)) (PreH12 : (y1 <= 1000)) (PreH13 : ((-1000) <= x2)) (PreH14 : (x2 <= 1000)) (PreH15 : ((-1000) <= y2)) (PreH16 : (y2 <= 1000)) (PreH17 : (0 <= radius)) (PreH18 : (radius <= (bound + 1 ))) (PreH19 : (MissileInput xs ys x1 y1 x2 y2 n bound )) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < radius)) -> (((@Znth Z) (k) (zeroes) (0)) = 0))),
  TT && emp 
|--
  “ forall (k : Z), (((0 <= k) /\ (k < (radius + 1 ))) -> (((@Znth Z) (k) (((@app Z) (zeroes) (((@cons Z) (0) ((@nil Z)))))) (0)) = 0)) ”
  &&  emp
).

Definition missile_interception_entail_wit_2_split_goal_1 :=
forall (xs: (@list Z)) (ys: (@list Z)) (n: Z) (x1: Z) (y1: Z) (x2: Z) (y2: Z) (bound: Z) (zeroes: (@list Z)) (radius: Z)  (PreH1 : (((@Zlength Z) (((@app Z) (zeroes) (((@cons Z) (0) ((@nil Z))))))) = ((radius + 1 ) - 0 ))) (PreH2 : (((@Zlength Z) (ys)) = n)) (PreH3 : (((@Zlength Z) (xs)) = n)) (PreH4 : (radius <= bound)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (0 <= bound)) (PreH8 : (bound <= 8000000)) (PreH9 : ((-1000) <= x1)) (PreH10 : (x1 <= 1000)) (PreH11 : ((-1000) <= y1)) (PreH12 : (y1 <= 1000)) (PreH13 : ((-1000) <= x2)) (PreH14 : (x2 <= 1000)) (PreH15 : ((-1000) <= y2)) (PreH16 : (y2 <= 1000)) (PreH17 : (0 <= radius)) (PreH18 : (radius <= (bound + 1 ))) (PreH19 : (MissileInput xs ys x1 y1 x2 y2 n bound )) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < radius)) -> (((@Znth Z) (k) (zeroes) (0)) = 0))),
  forall (k : Z), (((0 <= k) /\ (k < (radius + 1 ))) -> (((@Znth Z) (k) (((@app Z) (zeroes) (((@cons Z) (0) ((@nil Z)))))) (0)) = 0))
.

Definition missile_interception_entail_wit_3 :=
(
forall (xs: (@list Z)) (ys: (@list Z)) (x: Z) (y: Z) (n: Z) (x1: Z) (y1: Z) (x2: Z) (y2: Z) (bound: Z) (bucket: Z) (zeroes: (@list Z)) (radius: Z)  (PreH1 : (radius > bound)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= bound)) (PreH5 : (bound <= 8000000)) (PreH6 : ((-1000) <= x1)) (PreH7 : (x1 <= 1000)) (PreH8 : ((-1000) <= y1)) (PreH9 : (y1 <= 1000)) (PreH10 : ((-1000) <= x2)) (PreH11 : (x2 <= 1000)) (PreH12 : ((-1000) <= y2)) (PreH13 : (y2 <= 1000)) (PreH14 : (0 <= radius)) (PreH15 : (radius <= (bound + 1 ))) (PreH16 : (MissileInput xs ys x1 y1 x2 y2 n bound )) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < radius)) -> (((@Znth Z) (k) (zeroes) (0)) = 0))),
  ((( &( "point" ) )) # Int  |-> 0)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "x1" ) )) # Int  |-> x1)
  **  ((( &( "y1" ) )) # Int  |-> y1)
  **  ((( &( "x2" ) )) # Int  |-> x2)
  **  ((( &( "y2" ) )) # Int  |-> y2)
  **  ((( &( "bound" ) )) # Int  |-> bound)
  **  ((( &( "bucket" ) )) # Ptr  |-> bucket)
  **  ((( &( "radius" ) )) # Int  |-> radius)
  **  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.seg bucket 0 radius zeroes )
  **  (IntArray.undef_seg bucket radius (bound + 1 ) )
|--
  EX (buckets: (@list Z))  (point: Z)  (radius_2: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= bound) ”
  &&  “ (bound <= 8000000) ”
  &&  “ ((-1000) <= x1) ”
  &&  “ (x1 <= 1000) ”
  &&  “ ((-1000) <= y1) ”
  &&  “ (y1 <= 1000) ”
  &&  “ ((-1000) <= x2) ”
  &&  “ (x2 <= 1000) ”
  &&  “ ((-1000) <= y2) ”
  &&  “ (y2 <= 1000) ”
  &&  “ (0 <= point) ”
  &&  “ (point <= n) ”
  &&  “ (radius_2 = (bound + 1 )) ”
  &&  “ (MissileInput xs ys x1 y1 x2 y2 n bound ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k <= bound)) -> ((0 <= ((@Znth Z) (k) (buckets) (0))) /\ (((@Znth Z) (k) (buckets) (0)) <= bound))) ”
  &&  “ (MissileBuckets xs ys x1 y1 x2 y2 point bound buckets ) ”
  &&  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "x1" ) )) # Int  |-> x1)
  **  ((( &( "y1" ) )) # Int  |-> y1)
  **  ((( &( "x2" ) )) # Int  |-> x2)
  **  ((( &( "y2" ) )) # Int  |-> y2)
  **  ((( &( "bound" ) )) # Int  |-> bound)
  **  ((( &( "bucket" ) )) # Ptr  |-> bucket)
  **  ((( &( "point" ) )) # Int  |-> point)
  **  ((( &( "radius" ) )) # Int  |-> radius_2)
  **  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.full bucket (bound + 1 ) buckets )
) \/
(
forall (xs: (@list Z)) (ys: (@list Z)) (n: Z) (x1: Z) (y1: Z) (x2: Z) (y2: Z) (bound: Z) (zeroes: (@list Z)) (radius: Z)  (PreH1 : (((@Zlength Z) (zeroes)) = (radius - 0 ))) (PreH2 : (((@Zlength Z) (ys)) = n)) (PreH3 : (((@Zlength Z) (xs)) = n)) (PreH4 : (radius > bound)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (0 <= bound)) (PreH8 : (bound <= 8000000)) (PreH9 : ((-1000) <= x1)) (PreH10 : (x1 <= 1000)) (PreH11 : ((-1000) <= y1)) (PreH12 : (y1 <= 1000)) (PreH13 : ((-1000) <= x2)) (PreH14 : (x2 <= 1000)) (PreH15 : ((-1000) <= y2)) (PreH16 : (y2 <= 1000)) (PreH17 : (0 <= radius)) (PreH18 : (radius <= (bound + 1 ))) (PreH19 : (MissileInput xs ys x1 y1 x2 y2 n bound )) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < radius)) -> (((@Znth Z) (k) (zeroes) (0)) = 0))),
  TT && emp 
|--
  “ (MissileBuckets xs ys x1 y1 x2 y2 0 bound zeroes ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k <= bound)) -> ((0 <= ((@Znth Z) (k) (zeroes) (0))) /\ (((@Znth Z) (k) (zeroes) (0)) <= bound))) ”
  &&  emp
).

Definition missile_interception_entail_wit_3_split_goal_1 :=
forall (xs: (@list Z)) (ys: (@list Z)) (n: Z) (x1: Z) (y1: Z) (x2: Z) (y2: Z) (bound: Z) (zeroes: (@list Z)) (radius: Z)  (PreH1 : (((@Zlength Z) (zeroes)) = (radius - 0 ))) (PreH2 : (((@Zlength Z) (ys)) = n)) (PreH3 : (((@Zlength Z) (xs)) = n)) (PreH4 : (radius > bound)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (0 <= bound)) (PreH8 : (bound <= 8000000)) (PreH9 : ((-1000) <= x1)) (PreH10 : (x1 <= 1000)) (PreH11 : ((-1000) <= y1)) (PreH12 : (y1 <= 1000)) (PreH13 : ((-1000) <= x2)) (PreH14 : (x2 <= 1000)) (PreH15 : ((-1000) <= y2)) (PreH16 : (y2 <= 1000)) (PreH17 : (0 <= radius)) (PreH18 : (radius <= (bound + 1 ))) (PreH19 : (MissileInput xs ys x1 y1 x2 y2 n bound )) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < radius)) -> (((@Znth Z) (k) (zeroes) (0)) = 0))),
  (MissileBuckets xs ys x1 y1 x2 y2 0 bound zeroes )
.

Definition missile_interception_entail_wit_3_split_goal_2 :=
forall (xs: (@list Z)) (ys: (@list Z)) (n: Z) (x1: Z) (y1: Z) (x2: Z) (y2: Z) (bound: Z) (zeroes: (@list Z)) (radius: Z)  (PreH1 : (((@Zlength Z) (zeroes)) = (radius - 0 ))) (PreH2 : (((@Zlength Z) (ys)) = n)) (PreH3 : (((@Zlength Z) (xs)) = n)) (PreH4 : (radius > bound)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (0 <= bound)) (PreH8 : (bound <= 8000000)) (PreH9 : ((-1000) <= x1)) (PreH10 : (x1 <= 1000)) (PreH11 : ((-1000) <= y1)) (PreH12 : (y1 <= 1000)) (PreH13 : ((-1000) <= x2)) (PreH14 : (x2 <= 1000)) (PreH15 : ((-1000) <= y2)) (PreH16 : (y2 <= 1000)) (PreH17 : (0 <= radius)) (PreH18 : (radius <= (bound + 1 ))) (PreH19 : (MissileInput xs ys x1 y1 x2 y2 n bound )) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < radius)) -> (((@Znth Z) (k) (zeroes) (0)) = 0))),
  forall (k : Z), (((0 <= k) /\ (k <= bound)) -> ((0 <= ((@Znth Z) (k) (zeroes) (0))) /\ (((@Znth Z) (k) (zeroes) (0)) <= bound)))
.

Definition missile_interception_entail_wit_4 :=
(
forall (xs: (@list Z)) (ys: (@list Z)) (x: Z) (y: Z) (n: Z) (x1: Z) (y1: Z) (x2: Z) (y2: Z) (bound: Z) (bucket: Z) (buckets: (@list Z)) (point: Z) (radius: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (SquaredDistance ((Znth point xs 0)) ((Znth point ys 0)) (x2) (y2)))) (PreH2 : (0 <= retval_2)) (PreH3 : (retval_2 <= 8000000)) (PreH4 : (retval = (SquaredDistance ((Znth point xs 0)) ((Znth point ys 0)) (x1) (y1)))) (PreH5 : (0 <= retval)) (PreH6 : (retval <= 8000000)) (PreH7 : (point < n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 100000)) (PreH10 : (0 <= bound)) (PreH11 : (bound <= 8000000)) (PreH12 : ((-1000) <= x1)) (PreH13 : (x1 <= 1000)) (PreH14 : ((-1000) <= y1)) (PreH15 : (y1 <= 1000)) (PreH16 : ((-1000) <= x2)) (PreH17 : (x2 <= 1000)) (PreH18 : ((-1000) <= y2)) (PreH19 : (y2 <= 1000)) (PreH20 : (0 <= point)) (PreH21 : (point <= n)) (PreH22 : (radius = (bound + 1 ))) (PreH23 : (MissileInput xs ys x1 y1 x2 y2 n bound )) (PreH24 : forall (k : Z), (((0 <= k) /\ (k <= bound)) -> ((0 <= ((@Znth Z) (k) (buckets) (0))) /\ (((@Znth Z) (k) (buckets) (0)) <= bound)))) (PreH25 : (MissileBuckets xs ys x1 y1 x2 y2 point bound buckets )),
  (IntArray.full y n ys )
  **  (IntArray.full x n xs )
  **  ((( &( "second" ) )) # Int  |-> retval_2)
  **  ((( &( "first" ) )) # Int  |-> retval)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "x1" ) )) # Int  |-> x1)
  **  ((( &( "y1" ) )) # Int  |-> y1)
  **  ((( &( "x2" ) )) # Int  |-> x2)
  **  ((( &( "y2" ) )) # Int  |-> y2)
  **  ((( &( "bound" ) )) # Int  |-> bound)
  **  ((( &( "bucket" ) )) # Ptr  |-> bucket)
  **  ((( &( "point" ) )) # Int  |-> point)
  **  ((( &( "radius" ) )) # Int  |-> radius)
  **  (IntArray.full bucket (bound + 1 ) buckets )
|--
  EX (buckets_2: (@list Z))  (point_2: Z)  (radius_2: Z)  (first: Z)  (second: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= bound) ”
  &&  “ (bound <= 8000000) ”
  &&  “ ((-1000) <= x1) ”
  &&  “ (x1 <= 1000) ”
  &&  “ ((-1000) <= y1) ”
  &&  “ (y1 <= 1000) ”
  &&  “ ((-1000) <= x2) ”
  &&  “ (x2 <= 1000) ”
  &&  “ ((-1000) <= y2) ”
  &&  “ (y2 <= 1000) ”
  &&  “ (0 <= point_2) ”
  &&  “ (point_2 < n) ”
  &&  “ (radius_2 = (bound + 1 )) ”
  &&  “ (first = (SquaredDistance (((@Znth Z) (point_2) (xs) (0))) (((@Znth Z) (point_2) (ys) (0))) (x1) (y1))) ”
  &&  “ (second = (SquaredDistance (((@Znth Z) (point_2) (xs) (0))) (((@Znth Z) (point_2) (ys) (0))) (x2) (y2))) ”
  &&  “ (0 <= first) ”
  &&  “ (first <= bound) ”
  &&  “ (0 <= second) ”
  &&  “ (second <= bound) ”
  &&  “ (MissileInput xs ys x1 y1 x2 y2 n bound ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k <= bound)) -> ((0 <= ((@Znth Z) (k) (buckets_2) (0))) /\ (((@Znth Z) (k) (buckets_2) (0)) <= bound))) ”
  &&  “ (MissileBuckets xs ys x1 y1 x2 y2 point_2 bound buckets_2 ) ”
  &&  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "x1" ) )) # Int  |-> x1)
  **  ((( &( "y1" ) )) # Int  |-> y1)
  **  ((( &( "x2" ) )) # Int  |-> x2)
  **  ((( &( "y2" ) )) # Int  |-> y2)
  **  ((( &( "bound" ) )) # Int  |-> bound)
  **  ((( &( "bucket" ) )) # Ptr  |-> bucket)
  **  ((( &( "point" ) )) # Int  |-> point_2)
  **  ((( &( "radius" ) )) # Int  |-> radius_2)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "second" ) )) # Int  |-> second)
  **  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.full bucket (bound + 1 ) buckets_2 )
) \/
(
forall (xs: (@list Z)) (ys: (@list Z)) (n: Z) (x1: Z) (y1: Z) (x2: Z) (y2: Z) (bound: Z) (buckets: (@list Z)) (point: Z) (radius: Z) (retval: Z) (retval_2: Z)  (PreH1 : (((@Zlength Z) (buckets)) = (bound + 1 ))) (PreH2 : (((@Zlength Z) (xs)) = n)) (PreH3 : (((@Zlength Z) (ys)) = n)) (PreH4 : (retval_2 = (SquaredDistance ((Znth point xs 0)) ((Znth point ys 0)) (x2) (y2)))) (PreH5 : (0 <= retval_2)) (PreH6 : (retval_2 <= 8000000)) (PreH7 : (retval = (SquaredDistance ((Znth point xs 0)) ((Znth point ys 0)) (x1) (y1)))) (PreH8 : (0 <= retval)) (PreH9 : (retval <= 8000000)) (PreH10 : (point < n)) (PreH11 : (1 <= n)) (PreH12 : (n <= 100000)) (PreH13 : (0 <= bound)) (PreH14 : (bound <= 8000000)) (PreH15 : ((-1000) <= x1)) (PreH16 : (x1 <= 1000)) (PreH17 : ((-1000) <= y1)) (PreH18 : (y1 <= 1000)) (PreH19 : ((-1000) <= x2)) (PreH20 : (x2 <= 1000)) (PreH21 : ((-1000) <= y2)) (PreH22 : (y2 <= 1000)) (PreH23 : (0 <= point)) (PreH24 : (point <= n)) (PreH25 : (radius = (bound + 1 ))) (PreH26 : (MissileInput xs ys x1 y1 x2 y2 n bound )) (PreH27 : forall (k : Z), (((0 <= k) /\ (k <= bound)) -> ((0 <= ((@Znth Z) (k) (buckets) (0))) /\ (((@Znth Z) (k) (buckets) (0)) <= bound)))) (PreH28 : (MissileBuckets xs ys x1 y1 x2 y2 point bound buckets )),
  TT && emp 
|--
  “ ((SquaredDistance (((@Znth Z) (point) (xs) (0))) (((@Znth Z) (point) (ys) (0))) (x2) (y2)) <= bound) ”
  &&  “ (0 <= (SquaredDistance (((@Znth Z) (point) (xs) (0))) (((@Znth Z) (point) (ys) (0))) (x2) (y2))) ”
  &&  “ ((SquaredDistance (((@Znth Z) (point) (xs) (0))) (((@Znth Z) (point) (ys) (0))) (x1) (y1)) <= bound) ”
  &&  “ (0 <= (SquaredDistance (((@Znth Z) (point) (xs) (0))) (((@Znth Z) (point) (ys) (0))) (x1) (y1))) ”
  &&  “ (retval_2 = (SquaredDistance (((@Znth Z) (point) (xs) (0))) (((@Znth Z) (point) (ys) (0))) (x2) (y2))) ”
  &&  “ (retval = (SquaredDistance (((@Znth Z) (point) (xs) (0))) (((@Znth Z) (point) (ys) (0))) (x1) (y1))) ”
  &&  “ (retval = (SquaredDistance (((@Znth Z) (point) (xs) (0))) (((@Znth Z) (point) (ys) (0))) (x1) (y1))) ”
  &&  “ (retval_2 = (SquaredDistance (((@Znth Z) (point) (xs) (0))) (((@Znth Z) (point) (ys) (0))) (x2) (y2))) ”
  &&  “ (retval_2 = (SquaredDistance (((@Znth Z) (point) (xs) (0))) (((@Znth Z) (point) (ys) (0))) (x2) (y2))) ”
  &&  “ (retval = (SquaredDistance (((@Znth Z) (point) (xs) (0))) (((@Znth Z) (point) (ys) (0))) (x1) (y1))) ”
  &&  emp
).

Definition missile_interception_entail_wit_4_split_goal_1 :=
forall (xs: (@list Z)) (ys: (@list Z)) (n: Z) (x1: Z) (y1: Z) (x2: Z) (y2: Z) (bound: Z) (buckets: (@list Z)) (point: Z) (radius: Z) (retval: Z) (retval_2: Z)  (PreH1 : (((@Zlength Z) (buckets)) = (bound + 1 ))) (PreH2 : (((@Zlength Z) (xs)) = n)) (PreH3 : (((@Zlength Z) (ys)) = n)) (PreH4 : (retval_2 = (SquaredDistance ((Znth point xs 0)) ((Znth point ys 0)) (x2) (y2)))) (PreH5 : (0 <= retval_2)) (PreH6 : (retval_2 <= 8000000)) (PreH7 : (retval = (SquaredDistance ((Znth point xs 0)) ((Znth point ys 0)) (x1) (y1)))) (PreH8 : (0 <= retval)) (PreH9 : (retval <= 8000000)) (PreH10 : (point < n)) (PreH11 : (1 <= n)) (PreH12 : (n <= 100000)) (PreH13 : (0 <= bound)) (PreH14 : (bound <= 8000000)) (PreH15 : ((-1000) <= x1)) (PreH16 : (x1 <= 1000)) (PreH17 : ((-1000) <= y1)) (PreH18 : (y1 <= 1000)) (PreH19 : ((-1000) <= x2)) (PreH20 : (x2 <= 1000)) (PreH21 : ((-1000) <= y2)) (PreH22 : (y2 <= 1000)) (PreH23 : (0 <= point)) (PreH24 : (point <= n)) (PreH25 : (radius = (bound + 1 ))) (PreH26 : (MissileInput xs ys x1 y1 x2 y2 n bound )) (PreH27 : forall (k : Z), (((0 <= k) /\ (k <= bound)) -> ((0 <= ((@Znth Z) (k) (buckets) (0))) /\ (((@Znth Z) (k) (buckets) (0)) <= bound)))) (PreH28 : (MissileBuckets xs ys x1 y1 x2 y2 point bound buckets )),
  ((SquaredDistance (((@Znth Z) (point) (xs) (0))) (((@Znth Z) (point) (ys) (0))) (x2) (y2)) <= bound)
.

Definition missile_interception_entail_wit_4_split_goal_2 :=
forall (xs: (@list Z)) (ys: (@list Z)) (n: Z) (x1: Z) (y1: Z) (x2: Z) (y2: Z) (bound: Z) (buckets: (@list Z)) (point: Z) (radius: Z) (retval: Z) (retval_2: Z)  (PreH1 : (((@Zlength Z) (buckets)) = (bound + 1 ))) (PreH2 : (((@Zlength Z) (xs)) = n)) (PreH3 : (((@Zlength Z) (ys)) = n)) (PreH4 : (retval_2 = (SquaredDistance ((Znth point xs 0)) ((Znth point ys 0)) (x2) (y2)))) (PreH5 : (0 <= retval_2)) (PreH6 : (retval_2 <= 8000000)) (PreH7 : (retval = (SquaredDistance ((Znth point xs 0)) ((Znth point ys 0)) (x1) (y1)))) (PreH8 : (0 <= retval)) (PreH9 : (retval <= 8000000)) (PreH10 : (point < n)) (PreH11 : (1 <= n)) (PreH12 : (n <= 100000)) (PreH13 : (0 <= bound)) (PreH14 : (bound <= 8000000)) (PreH15 : ((-1000) <= x1)) (PreH16 : (x1 <= 1000)) (PreH17 : ((-1000) <= y1)) (PreH18 : (y1 <= 1000)) (PreH19 : ((-1000) <= x2)) (PreH20 : (x2 <= 1000)) (PreH21 : ((-1000) <= y2)) (PreH22 : (y2 <= 1000)) (PreH23 : (0 <= point)) (PreH24 : (point <= n)) (PreH25 : (radius = (bound + 1 ))) (PreH26 : (MissileInput xs ys x1 y1 x2 y2 n bound )) (PreH27 : forall (k : Z), (((0 <= k) /\ (k <= bound)) -> ((0 <= ((@Znth Z) (k) (buckets) (0))) /\ (((@Znth Z) (k) (buckets) (0)) <= bound)))) (PreH28 : (MissileBuckets xs ys x1 y1 x2 y2 point bound buckets )),
  (0 <= (SquaredDistance (((@Znth Z) (point) (xs) (0))) (((@Znth Z) (point) (ys) (0))) (x2) (y2)))
.

Definition missile_interception_entail_wit_4_split_goal_3 :=
forall (xs: (@list Z)) (ys: (@list Z)) (n: Z) (x1: Z) (y1: Z) (x2: Z) (y2: Z) (bound: Z) (buckets: (@list Z)) (point: Z) (radius: Z) (retval: Z) (retval_2: Z)  (PreH1 : (((@Zlength Z) (buckets)) = (bound + 1 ))) (PreH2 : (((@Zlength Z) (xs)) = n)) (PreH3 : (((@Zlength Z) (ys)) = n)) (PreH4 : (retval_2 = (SquaredDistance ((Znth point xs 0)) ((Znth point ys 0)) (x2) (y2)))) (PreH5 : (0 <= retval_2)) (PreH6 : (retval_2 <= 8000000)) (PreH7 : (retval = (SquaredDistance ((Znth point xs 0)) ((Znth point ys 0)) (x1) (y1)))) (PreH8 : (0 <= retval)) (PreH9 : (retval <= 8000000)) (PreH10 : (point < n)) (PreH11 : (1 <= n)) (PreH12 : (n <= 100000)) (PreH13 : (0 <= bound)) (PreH14 : (bound <= 8000000)) (PreH15 : ((-1000) <= x1)) (PreH16 : (x1 <= 1000)) (PreH17 : ((-1000) <= y1)) (PreH18 : (y1 <= 1000)) (PreH19 : ((-1000) <= x2)) (PreH20 : (x2 <= 1000)) (PreH21 : ((-1000) <= y2)) (PreH22 : (y2 <= 1000)) (PreH23 : (0 <= point)) (PreH24 : (point <= n)) (PreH25 : (radius = (bound + 1 ))) (PreH26 : (MissileInput xs ys x1 y1 x2 y2 n bound )) (PreH27 : forall (k : Z), (((0 <= k) /\ (k <= bound)) -> ((0 <= ((@Znth Z) (k) (buckets) (0))) /\ (((@Znth Z) (k) (buckets) (0)) <= bound)))) (PreH28 : (MissileBuckets xs ys x1 y1 x2 y2 point bound buckets )),
  ((SquaredDistance (((@Znth Z) (point) (xs) (0))) (((@Znth Z) (point) (ys) (0))) (x1) (y1)) <= bound)
.

Definition missile_interception_entail_wit_4_split_goal_4 :=
forall (xs: (@list Z)) (ys: (@list Z)) (n: Z) (x1: Z) (y1: Z) (x2: Z) (y2: Z) (bound: Z) (buckets: (@list Z)) (point: Z) (radius: Z) (retval: Z) (retval_2: Z)  (PreH1 : (((@Zlength Z) (buckets)) = (bound + 1 ))) (PreH2 : (((@Zlength Z) (xs)) = n)) (PreH3 : (((@Zlength Z) (ys)) = n)) (PreH4 : (retval_2 = (SquaredDistance ((Znth point xs 0)) ((Znth point ys 0)) (x2) (y2)))) (PreH5 : (0 <= retval_2)) (PreH6 : (retval_2 <= 8000000)) (PreH7 : (retval = (SquaredDistance ((Znth point xs 0)) ((Znth point ys 0)) (x1) (y1)))) (PreH8 : (0 <= retval)) (PreH9 : (retval <= 8000000)) (PreH10 : (point < n)) (PreH11 : (1 <= n)) (PreH12 : (n <= 100000)) (PreH13 : (0 <= bound)) (PreH14 : (bound <= 8000000)) (PreH15 : ((-1000) <= x1)) (PreH16 : (x1 <= 1000)) (PreH17 : ((-1000) <= y1)) (PreH18 : (y1 <= 1000)) (PreH19 : ((-1000) <= x2)) (PreH20 : (x2 <= 1000)) (PreH21 : ((-1000) <= y2)) (PreH22 : (y2 <= 1000)) (PreH23 : (0 <= point)) (PreH24 : (point <= n)) (PreH25 : (radius = (bound + 1 ))) (PreH26 : (MissileInput xs ys x1 y1 x2 y2 n bound )) (PreH27 : forall (k : Z), (((0 <= k) /\ (k <= bound)) -> ((0 <= ((@Znth Z) (k) (buckets) (0))) /\ (((@Znth Z) (k) (buckets) (0)) <= bound)))) (PreH28 : (MissileBuckets xs ys x1 y1 x2 y2 point bound buckets )),
  (0 <= (SquaredDistance (((@Znth Z) (point) (xs) (0))) (((@Znth Z) (point) (ys) (0))) (x1) (y1)))
.

Definition missile_interception_entail_wit_4_split_goal_5 :=
forall (xs: (@list Z)) (ys: (@list Z)) (n: Z) (x1: Z) (y1: Z) (x2: Z) (y2: Z) (bound: Z) (buckets: (@list Z)) (point: Z) (radius: Z) (retval: Z) (retval_2: Z)  (PreH1 : (((@Zlength Z) (buckets)) = (bound + 1 ))) (PreH2 : (((@Zlength Z) (xs)) = n)) (PreH3 : (((@Zlength Z) (ys)) = n)) (PreH4 : (retval_2 = (SquaredDistance ((Znth point xs 0)) ((Znth point ys 0)) (x2) (y2)))) (PreH5 : (0 <= retval_2)) (PreH6 : (retval_2 <= 8000000)) (PreH7 : (retval = (SquaredDistance ((Znth point xs 0)) ((Znth point ys 0)) (x1) (y1)))) (PreH8 : (0 <= retval)) (PreH9 : (retval <= 8000000)) (PreH10 : (point < n)) (PreH11 : (1 <= n)) (PreH12 : (n <= 100000)) (PreH13 : (0 <= bound)) (PreH14 : (bound <= 8000000)) (PreH15 : ((-1000) <= x1)) (PreH16 : (x1 <= 1000)) (PreH17 : ((-1000) <= y1)) (PreH18 : (y1 <= 1000)) (PreH19 : ((-1000) <= x2)) (PreH20 : (x2 <= 1000)) (PreH21 : ((-1000) <= y2)) (PreH22 : (y2 <= 1000)) (PreH23 : (0 <= point)) (PreH24 : (point <= n)) (PreH25 : (radius = (bound + 1 ))) (PreH26 : (MissileInput xs ys x1 y1 x2 y2 n bound )) (PreH27 : forall (k : Z), (((0 <= k) /\ (k <= bound)) -> ((0 <= ((@Znth Z) (k) (buckets) (0))) /\ (((@Znth Z) (k) (buckets) (0)) <= bound)))) (PreH28 : (MissileBuckets xs ys x1 y1 x2 y2 point bound buckets )),
  (retval_2 = (SquaredDistance (((@Znth Z) (point) (xs) (0))) (((@Znth Z) (point) (ys) (0))) (x2) (y2)))
.

Definition missile_interception_entail_wit_4_split_goal_6 :=
forall (xs: (@list Z)) (ys: (@list Z)) (n: Z) (x1: Z) (y1: Z) (x2: Z) (y2: Z) (bound: Z) (buckets: (@list Z)) (point: Z) (radius: Z) (retval: Z) (retval_2: Z)  (PreH1 : (((@Zlength Z) (buckets)) = (bound + 1 ))) (PreH2 : (((@Zlength Z) (xs)) = n)) (PreH3 : (((@Zlength Z) (ys)) = n)) (PreH4 : (retval_2 = (SquaredDistance ((Znth point xs 0)) ((Znth point ys 0)) (x2) (y2)))) (PreH5 : (0 <= retval_2)) (PreH6 : (retval_2 <= 8000000)) (PreH7 : (retval = (SquaredDistance ((Znth point xs 0)) ((Znth point ys 0)) (x1) (y1)))) (PreH8 : (0 <= retval)) (PreH9 : (retval <= 8000000)) (PreH10 : (point < n)) (PreH11 : (1 <= n)) (PreH12 : (n <= 100000)) (PreH13 : (0 <= bound)) (PreH14 : (bound <= 8000000)) (PreH15 : ((-1000) <= x1)) (PreH16 : (x1 <= 1000)) (PreH17 : ((-1000) <= y1)) (PreH18 : (y1 <= 1000)) (PreH19 : ((-1000) <= x2)) (PreH20 : (x2 <= 1000)) (PreH21 : ((-1000) <= y2)) (PreH22 : (y2 <= 1000)) (PreH23 : (0 <= point)) (PreH24 : (point <= n)) (PreH25 : (radius = (bound + 1 ))) (PreH26 : (MissileInput xs ys x1 y1 x2 y2 n bound )) (PreH27 : forall (k : Z), (((0 <= k) /\ (k <= bound)) -> ((0 <= ((@Znth Z) (k) (buckets) (0))) /\ (((@Znth Z) (k) (buckets) (0)) <= bound)))) (PreH28 : (MissileBuckets xs ys x1 y1 x2 y2 point bound buckets )),
  (retval = (SquaredDistance (((@Znth Z) (point) (xs) (0))) (((@Znth Z) (point) (ys) (0))) (x1) (y1)))
.

Definition missile_interception_entail_wit_4_split_goal_7 :=
forall (xs: (@list Z)) (ys: (@list Z)) (n: Z) (x1: Z) (y1: Z) (x2: Z) (y2: Z) (bound: Z) (buckets: (@list Z)) (point: Z) (radius: Z) (retval: Z) (retval_2: Z)  (PreH1 : (((@Zlength Z) (buckets)) = (bound + 1 ))) (PreH2 : (((@Zlength Z) (xs)) = n)) (PreH3 : (((@Zlength Z) (ys)) = n)) (PreH4 : (retval_2 = (SquaredDistance ((Znth point xs 0)) ((Znth point ys 0)) (x2) (y2)))) (PreH5 : (0 <= retval_2)) (PreH6 : (retval_2 <= 8000000)) (PreH7 : (retval = (SquaredDistance ((Znth point xs 0)) ((Znth point ys 0)) (x1) (y1)))) (PreH8 : (0 <= retval)) (PreH9 : (retval <= 8000000)) (PreH10 : (point < n)) (PreH11 : (1 <= n)) (PreH12 : (n <= 100000)) (PreH13 : (0 <= bound)) (PreH14 : (bound <= 8000000)) (PreH15 : ((-1000) <= x1)) (PreH16 : (x1 <= 1000)) (PreH17 : ((-1000) <= y1)) (PreH18 : (y1 <= 1000)) (PreH19 : ((-1000) <= x2)) (PreH20 : (x2 <= 1000)) (PreH21 : ((-1000) <= y2)) (PreH22 : (y2 <= 1000)) (PreH23 : (0 <= point)) (PreH24 : (point <= n)) (PreH25 : (radius = (bound + 1 ))) (PreH26 : (MissileInput xs ys x1 y1 x2 y2 n bound )) (PreH27 : forall (k : Z), (((0 <= k) /\ (k <= bound)) -> ((0 <= ((@Znth Z) (k) (buckets) (0))) /\ (((@Znth Z) (k) (buckets) (0)) <= bound)))) (PreH28 : (MissileBuckets xs ys x1 y1 x2 y2 point bound buckets )),
  (retval = (SquaredDistance (((@Znth Z) (point) (xs) (0))) (((@Znth Z) (point) (ys) (0))) (x1) (y1)))
.

Definition missile_interception_entail_wit_4_split_goal_8 :=
forall (xs: (@list Z)) (ys: (@list Z)) (n: Z) (x1: Z) (y1: Z) (x2: Z) (y2: Z) (bound: Z) (buckets: (@list Z)) (point: Z) (radius: Z) (retval: Z) (retval_2: Z)  (PreH1 : (((@Zlength Z) (buckets)) = (bound + 1 ))) (PreH2 : (((@Zlength Z) (xs)) = n)) (PreH3 : (((@Zlength Z) (ys)) = n)) (PreH4 : (retval_2 = (SquaredDistance ((Znth point xs 0)) ((Znth point ys 0)) (x2) (y2)))) (PreH5 : (0 <= retval_2)) (PreH6 : (retval_2 <= 8000000)) (PreH7 : (retval = (SquaredDistance ((Znth point xs 0)) ((Znth point ys 0)) (x1) (y1)))) (PreH8 : (0 <= retval)) (PreH9 : (retval <= 8000000)) (PreH10 : (point < n)) (PreH11 : (1 <= n)) (PreH12 : (n <= 100000)) (PreH13 : (0 <= bound)) (PreH14 : (bound <= 8000000)) (PreH15 : ((-1000) <= x1)) (PreH16 : (x1 <= 1000)) (PreH17 : ((-1000) <= y1)) (PreH18 : (y1 <= 1000)) (PreH19 : ((-1000) <= x2)) (PreH20 : (x2 <= 1000)) (PreH21 : ((-1000) <= y2)) (PreH22 : (y2 <= 1000)) (PreH23 : (0 <= point)) (PreH24 : (point <= n)) (PreH25 : (radius = (bound + 1 ))) (PreH26 : (MissileInput xs ys x1 y1 x2 y2 n bound )) (PreH27 : forall (k : Z), (((0 <= k) /\ (k <= bound)) -> ((0 <= ((@Znth Z) (k) (buckets) (0))) /\ (((@Znth Z) (k) (buckets) (0)) <= bound)))) (PreH28 : (MissileBuckets xs ys x1 y1 x2 y2 point bound buckets )),
  (retval_2 = (SquaredDistance (((@Znth Z) (point) (xs) (0))) (((@Znth Z) (point) (ys) (0))) (x2) (y2)))
.

Definition missile_interception_entail_wit_4_split_goal_9 :=
forall (xs: (@list Z)) (ys: (@list Z)) (n: Z) (x1: Z) (y1: Z) (x2: Z) (y2: Z) (bound: Z) (buckets: (@list Z)) (point: Z) (radius: Z) (retval: Z) (retval_2: Z)  (PreH1 : (((@Zlength Z) (buckets)) = (bound + 1 ))) (PreH2 : (((@Zlength Z) (xs)) = n)) (PreH3 : (((@Zlength Z) (ys)) = n)) (PreH4 : (retval_2 = (SquaredDistance ((Znth point xs 0)) ((Znth point ys 0)) (x2) (y2)))) (PreH5 : (0 <= retval_2)) (PreH6 : (retval_2 <= 8000000)) (PreH7 : (retval = (SquaredDistance ((Znth point xs 0)) ((Znth point ys 0)) (x1) (y1)))) (PreH8 : (0 <= retval)) (PreH9 : (retval <= 8000000)) (PreH10 : (point < n)) (PreH11 : (1 <= n)) (PreH12 : (n <= 100000)) (PreH13 : (0 <= bound)) (PreH14 : (bound <= 8000000)) (PreH15 : ((-1000) <= x1)) (PreH16 : (x1 <= 1000)) (PreH17 : ((-1000) <= y1)) (PreH18 : (y1 <= 1000)) (PreH19 : ((-1000) <= x2)) (PreH20 : (x2 <= 1000)) (PreH21 : ((-1000) <= y2)) (PreH22 : (y2 <= 1000)) (PreH23 : (0 <= point)) (PreH24 : (point <= n)) (PreH25 : (radius = (bound + 1 ))) (PreH26 : (MissileInput xs ys x1 y1 x2 y2 n bound )) (PreH27 : forall (k : Z), (((0 <= k) /\ (k <= bound)) -> ((0 <= ((@Znth Z) (k) (buckets) (0))) /\ (((@Znth Z) (k) (buckets) (0)) <= bound)))) (PreH28 : (MissileBuckets xs ys x1 y1 x2 y2 point bound buckets )),
  (retval_2 = (SquaredDistance (((@Znth Z) (point) (xs) (0))) (((@Znth Z) (point) (ys) (0))) (x2) (y2)))
.

Definition missile_interception_entail_wit_4_split_goal_10 :=
forall (xs: (@list Z)) (ys: (@list Z)) (n: Z) (x1: Z) (y1: Z) (x2: Z) (y2: Z) (bound: Z) (buckets: (@list Z)) (point: Z) (radius: Z) (retval: Z) (retval_2: Z)  (PreH1 : (((@Zlength Z) (buckets)) = (bound + 1 ))) (PreH2 : (((@Zlength Z) (xs)) = n)) (PreH3 : (((@Zlength Z) (ys)) = n)) (PreH4 : (retval_2 = (SquaredDistance ((Znth point xs 0)) ((Znth point ys 0)) (x2) (y2)))) (PreH5 : (0 <= retval_2)) (PreH6 : (retval_2 <= 8000000)) (PreH7 : (retval = (SquaredDistance ((Znth point xs 0)) ((Znth point ys 0)) (x1) (y1)))) (PreH8 : (0 <= retval)) (PreH9 : (retval <= 8000000)) (PreH10 : (point < n)) (PreH11 : (1 <= n)) (PreH12 : (n <= 100000)) (PreH13 : (0 <= bound)) (PreH14 : (bound <= 8000000)) (PreH15 : ((-1000) <= x1)) (PreH16 : (x1 <= 1000)) (PreH17 : ((-1000) <= y1)) (PreH18 : (y1 <= 1000)) (PreH19 : ((-1000) <= x2)) (PreH20 : (x2 <= 1000)) (PreH21 : ((-1000) <= y2)) (PreH22 : (y2 <= 1000)) (PreH23 : (0 <= point)) (PreH24 : (point <= n)) (PreH25 : (radius = (bound + 1 ))) (PreH26 : (MissileInput xs ys x1 y1 x2 y2 n bound )) (PreH27 : forall (k : Z), (((0 <= k) /\ (k <= bound)) -> ((0 <= ((@Znth Z) (k) (buckets) (0))) /\ (((@Znth Z) (k) (buckets) (0)) <= bound)))) (PreH28 : (MissileBuckets xs ys x1 y1 x2 y2 point bound buckets )),
  (retval = (SquaredDistance (((@Znth Z) (point) (xs) (0))) (((@Znth Z) (point) (ys) (0))) (x1) (y1)))
.

Definition missile_interception_entail_wit_5_1 :=
(
forall (xs: (@list Z)) (ys: (@list Z)) (x: Z) (y: Z) (n: Z) (x1: Z) (y1: Z) (x2: Z) (y2: Z) (bound: Z) (bucket: Z) (buckets: (@list Z)) (point: Z) (radius: Z) (first: Z) (second: Z)  (PreH1 : (second > (Znth first buckets 0))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= bound)) (PreH5 : (bound <= 8000000)) (PreH6 : ((-1000) <= x1)) (PreH7 : (x1 <= 1000)) (PreH8 : ((-1000) <= y1)) (PreH9 : (y1 <= 1000)) (PreH10 : ((-1000) <= x2)) (PreH11 : (x2 <= 1000)) (PreH12 : ((-1000) <= y2)) (PreH13 : (y2 <= 1000)) (PreH14 : (0 <= point)) (PreH15 : (point < n)) (PreH16 : (radius = (bound + 1 ))) (PreH17 : (first = (SquaredDistance (((@Znth Z) (point) (xs) (0))) (((@Znth Z) (point) (ys) (0))) (x1) (y1)))) (PreH18 : (second = (SquaredDistance (((@Znth Z) (point) (xs) (0))) (((@Znth Z) (point) (ys) (0))) (x2) (y2)))) (PreH19 : (0 <= first)) (PreH20 : (first <= bound)) (PreH21 : (0 <= second)) (PreH22 : (second <= bound)) (PreH23 : (MissileInput xs ys x1 y1 x2 y2 n bound )) (PreH24 : forall (k : Z), (((0 <= k) /\ (k <= bound)) -> ((0 <= ((@Znth Z) (k) (buckets) (0))) /\ (((@Znth Z) (k) (buckets) (0)) <= bound)))) (PreH25 : (MissileBuckets xs ys x1 y1 x2 y2 point bound buckets )),
  (IntArray.full bucket (bound + 1 ) ((@replace_Znth Z) (first) (second) (buckets)) )
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "x1" ) )) # Int  |-> x1)
  **  ((( &( "y1" ) )) # Int  |-> y1)
  **  ((( &( "x2" ) )) # Int  |-> x2)
  **  ((( &( "y2" ) )) # Int  |-> y2)
  **  ((( &( "bound" ) )) # Int  |-> bound)
  **  ((( &( "bucket" ) )) # Ptr  |-> bucket)
  **  ((( &( "point" ) )) # Int  |-> (point + 1 ))
  **  ((( &( "radius" ) )) # Int  |-> radius)
  **  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
|--
  EX (buckets_2: (@list Z))  (point_2: Z)  (radius_2: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= bound) ”
  &&  “ (bound <= 8000000) ”
  &&  “ ((-1000) <= x1) ”
  &&  “ (x1 <= 1000) ”
  &&  “ ((-1000) <= y1) ”
  &&  “ (y1 <= 1000) ”
  &&  “ ((-1000) <= x2) ”
  &&  “ (x2 <= 1000) ”
  &&  “ ((-1000) <= y2) ”
  &&  “ (y2 <= 1000) ”
  &&  “ (0 <= point_2) ”
  &&  “ (point_2 <= n) ”
  &&  “ (radius_2 = (bound + 1 )) ”
  &&  “ (MissileInput xs ys x1 y1 x2 y2 n bound ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k <= bound)) -> ((0 <= ((@Znth Z) (k) (buckets_2) (0))) /\ (((@Znth Z) (k) (buckets_2) (0)) <= bound))) ”
  &&  “ (MissileBuckets xs ys x1 y1 x2 y2 point_2 bound buckets_2 ) ”
  &&  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "x1" ) )) # Int  |-> x1)
  **  ((( &( "y1" ) )) # Int  |-> y1)
  **  ((( &( "x2" ) )) # Int  |-> x2)
  **  ((( &( "y2" ) )) # Int  |-> y2)
  **  ((( &( "bound" ) )) # Int  |-> bound)
  **  ((( &( "bucket" ) )) # Ptr  |-> bucket)
  **  ((( &( "point" ) )) # Int  |-> point_2)
  **  ((( &( "radius" ) )) # Int  |-> radius_2)
  **  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.full bucket (bound + 1 ) buckets_2 )
) \/
(
forall (xs: (@list Z)) (ys: (@list Z)) (n: Z) (x1: Z) (y1: Z) (x2: Z) (y2: Z) (bound: Z) (buckets: (@list Z)) (point: Z) (radius: Z) (first: Z) (second: Z)  (PreH1 : (((@Zlength Z) (ys)) = n)) (PreH2 : (((@Zlength Z) (xs)) = n)) (PreH3 : (((@Zlength Z) (((@replace_Znth Z) (first) (second) (buckets)))) = (bound + 1 ))) (PreH4 : (second > (Znth first buckets 0))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (0 <= bound)) (PreH8 : (bound <= 8000000)) (PreH9 : ((-1000) <= x1)) (PreH10 : (x1 <= 1000)) (PreH11 : ((-1000) <= y1)) (PreH12 : (y1 <= 1000)) (PreH13 : ((-1000) <= x2)) (PreH14 : (x2 <= 1000)) (PreH15 : ((-1000) <= y2)) (PreH16 : (y2 <= 1000)) (PreH17 : (0 <= point)) (PreH18 : (point < n)) (PreH19 : (radius = (bound + 1 ))) (PreH20 : (first = (SquaredDistance (((@Znth Z) (point) (xs) (0))) (((@Znth Z) (point) (ys) (0))) (x1) (y1)))) (PreH21 : (second = (SquaredDistance (((@Znth Z) (point) (xs) (0))) (((@Znth Z) (point) (ys) (0))) (x2) (y2)))) (PreH22 : (0 <= first)) (PreH23 : (first <= bound)) (PreH24 : (0 <= second)) (PreH25 : (second <= bound)) (PreH26 : (MissileInput xs ys x1 y1 x2 y2 n bound )) (PreH27 : forall (k : Z), (((0 <= k) /\ (k <= bound)) -> ((0 <= ((@Znth Z) (k) (buckets) (0))) /\ (((@Znth Z) (k) (buckets) (0)) <= bound)))) (PreH28 : (MissileBuckets xs ys x1 y1 x2 y2 point bound buckets )),
  TT && emp 
|--
  “ (MissileBuckets xs ys x1 y1 x2 y2 (point + 1 ) bound ((@replace_Znth Z) (first) (second) (buckets)) ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k <= bound)) -> ((0 <= ((@Znth Z) (k) (((@replace_Znth Z) (first) (second) (buckets))) (0))) /\ (((@Znth Z) (k) (((@replace_Znth Z) (first) (second) (buckets))) (0)) <= bound))) ”
  &&  emp
).

Definition missile_interception_entail_wit_5_1_split_goal_1 :=
forall (xs: (@list Z)) (ys: (@list Z)) (n: Z) (x1: Z) (y1: Z) (x2: Z) (y2: Z) (bound: Z) (buckets: (@list Z)) (point: Z) (radius: Z) (first: Z) (second: Z)  (PreH1 : (((@Zlength Z) (ys)) = n)) (PreH2 : (((@Zlength Z) (xs)) = n)) (PreH3 : (((@Zlength Z) (((@replace_Znth Z) (first) (second) (buckets)))) = (bound + 1 ))) (PreH4 : (second > (Znth first buckets 0))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (0 <= bound)) (PreH8 : (bound <= 8000000)) (PreH9 : ((-1000) <= x1)) (PreH10 : (x1 <= 1000)) (PreH11 : ((-1000) <= y1)) (PreH12 : (y1 <= 1000)) (PreH13 : ((-1000) <= x2)) (PreH14 : (x2 <= 1000)) (PreH15 : ((-1000) <= y2)) (PreH16 : (y2 <= 1000)) (PreH17 : (0 <= point)) (PreH18 : (point < n)) (PreH19 : (radius = (bound + 1 ))) (PreH20 : (first = (SquaredDistance (((@Znth Z) (point) (xs) (0))) (((@Znth Z) (point) (ys) (0))) (x1) (y1)))) (PreH21 : (second = (SquaredDistance (((@Znth Z) (point) (xs) (0))) (((@Znth Z) (point) (ys) (0))) (x2) (y2)))) (PreH22 : (0 <= first)) (PreH23 : (first <= bound)) (PreH24 : (0 <= second)) (PreH25 : (second <= bound)) (PreH26 : (MissileInput xs ys x1 y1 x2 y2 n bound )) (PreH27 : forall (k : Z), (((0 <= k) /\ (k <= bound)) -> ((0 <= ((@Znth Z) (k) (buckets) (0))) /\ (((@Znth Z) (k) (buckets) (0)) <= bound)))) (PreH28 : (MissileBuckets xs ys x1 y1 x2 y2 point bound buckets )),
  (MissileBuckets xs ys x1 y1 x2 y2 (point + 1 ) bound ((@replace_Znth Z) (first) (second) (buckets)) )
.

Definition missile_interception_entail_wit_5_1_split_goal_2 :=
forall (xs: (@list Z)) (ys: (@list Z)) (n: Z) (x1: Z) (y1: Z) (x2: Z) (y2: Z) (bound: Z) (buckets: (@list Z)) (point: Z) (radius: Z) (first: Z) (second: Z)  (PreH1 : (((@Zlength Z) (ys)) = n)) (PreH2 : (((@Zlength Z) (xs)) = n)) (PreH3 : (((@Zlength Z) (((@replace_Znth Z) (first) (second) (buckets)))) = (bound + 1 ))) (PreH4 : (second > (Znth first buckets 0))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (0 <= bound)) (PreH8 : (bound <= 8000000)) (PreH9 : ((-1000) <= x1)) (PreH10 : (x1 <= 1000)) (PreH11 : ((-1000) <= y1)) (PreH12 : (y1 <= 1000)) (PreH13 : ((-1000) <= x2)) (PreH14 : (x2 <= 1000)) (PreH15 : ((-1000) <= y2)) (PreH16 : (y2 <= 1000)) (PreH17 : (0 <= point)) (PreH18 : (point < n)) (PreH19 : (radius = (bound + 1 ))) (PreH20 : (first = (SquaredDistance (((@Znth Z) (point) (xs) (0))) (((@Znth Z) (point) (ys) (0))) (x1) (y1)))) (PreH21 : (second = (SquaredDistance (((@Znth Z) (point) (xs) (0))) (((@Znth Z) (point) (ys) (0))) (x2) (y2)))) (PreH22 : (0 <= first)) (PreH23 : (first <= bound)) (PreH24 : (0 <= second)) (PreH25 : (second <= bound)) (PreH26 : (MissileInput xs ys x1 y1 x2 y2 n bound )) (PreH27 : forall (k : Z), (((0 <= k) /\ (k <= bound)) -> ((0 <= ((@Znth Z) (k) (buckets) (0))) /\ (((@Znth Z) (k) (buckets) (0)) <= bound)))) (PreH28 : (MissileBuckets xs ys x1 y1 x2 y2 point bound buckets )),
  forall (k : Z), (((0 <= k) /\ (k <= bound)) -> ((0 <= ((@Znth Z) (k) (((@replace_Znth Z) (first) (second) (buckets))) (0))) /\ (((@Znth Z) (k) (((@replace_Znth Z) (first) (second) (buckets))) (0)) <= bound)))
.

Definition missile_interception_entail_wit_5_2 :=
(
forall (xs: (@list Z)) (ys: (@list Z)) (x: Z) (y: Z) (n: Z) (x1: Z) (y1: Z) (x2: Z) (y2: Z) (bound: Z) (bucket: Z) (buckets: (@list Z)) (point: Z) (radius: Z) (first: Z) (second: Z)  (PreH1 : (second <= (Znth first buckets 0))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= bound)) (PreH5 : (bound <= 8000000)) (PreH6 : ((-1000) <= x1)) (PreH7 : (x1 <= 1000)) (PreH8 : ((-1000) <= y1)) (PreH9 : (y1 <= 1000)) (PreH10 : ((-1000) <= x2)) (PreH11 : (x2 <= 1000)) (PreH12 : ((-1000) <= y2)) (PreH13 : (y2 <= 1000)) (PreH14 : (0 <= point)) (PreH15 : (point < n)) (PreH16 : (radius = (bound + 1 ))) (PreH17 : (first = (SquaredDistance (((@Znth Z) (point) (xs) (0))) (((@Znth Z) (point) (ys) (0))) (x1) (y1)))) (PreH18 : (second = (SquaredDistance (((@Znth Z) (point) (xs) (0))) (((@Znth Z) (point) (ys) (0))) (x2) (y2)))) (PreH19 : (0 <= first)) (PreH20 : (first <= bound)) (PreH21 : (0 <= second)) (PreH22 : (second <= bound)) (PreH23 : (MissileInput xs ys x1 y1 x2 y2 n bound )) (PreH24 : forall (k : Z), (((0 <= k) /\ (k <= bound)) -> ((0 <= ((@Znth Z) (k) (buckets) (0))) /\ (((@Znth Z) (k) (buckets) (0)) <= bound)))) (PreH25 : (MissileBuckets xs ys x1 y1 x2 y2 point bound buckets )),
  (IntArray.full bucket (bound + 1 ) buckets )
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "x1" ) )) # Int  |-> x1)
  **  ((( &( "y1" ) )) # Int  |-> y1)
  **  ((( &( "x2" ) )) # Int  |-> x2)
  **  ((( &( "y2" ) )) # Int  |-> y2)
  **  ((( &( "bound" ) )) # Int  |-> bound)
  **  ((( &( "bucket" ) )) # Ptr  |-> bucket)
  **  ((( &( "point" ) )) # Int  |-> (point + 1 ))
  **  ((( &( "radius" ) )) # Int  |-> radius)
  **  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
|--
  EX (buckets_2: (@list Z))  (point_2: Z)  (radius_2: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= bound) ”
  &&  “ (bound <= 8000000) ”
  &&  “ ((-1000) <= x1) ”
  &&  “ (x1 <= 1000) ”
  &&  “ ((-1000) <= y1) ”
  &&  “ (y1 <= 1000) ”
  &&  “ ((-1000) <= x2) ”
  &&  “ (x2 <= 1000) ”
  &&  “ ((-1000) <= y2) ”
  &&  “ (y2 <= 1000) ”
  &&  “ (0 <= point_2) ”
  &&  “ (point_2 <= n) ”
  &&  “ (radius_2 = (bound + 1 )) ”
  &&  “ (MissileInput xs ys x1 y1 x2 y2 n bound ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k <= bound)) -> ((0 <= ((@Znth Z) (k) (buckets_2) (0))) /\ (((@Znth Z) (k) (buckets_2) (0)) <= bound))) ”
  &&  “ (MissileBuckets xs ys x1 y1 x2 y2 point_2 bound buckets_2 ) ”
  &&  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "x1" ) )) # Int  |-> x1)
  **  ((( &( "y1" ) )) # Int  |-> y1)
  **  ((( &( "x2" ) )) # Int  |-> x2)
  **  ((( &( "y2" ) )) # Int  |-> y2)
  **  ((( &( "bound" ) )) # Int  |-> bound)
  **  ((( &( "bucket" ) )) # Ptr  |-> bucket)
  **  ((( &( "point" ) )) # Int  |-> point_2)
  **  ((( &( "radius" ) )) # Int  |-> radius_2)
  **  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.full bucket (bound + 1 ) buckets_2 )
) \/
(
forall (xs: (@list Z)) (ys: (@list Z)) (n: Z) (x1: Z) (y1: Z) (x2: Z) (y2: Z) (bound: Z) (buckets: (@list Z)) (point: Z) (radius: Z) (first: Z) (second: Z)  (PreH1 : (((@Zlength Z) (ys)) = n)) (PreH2 : (((@Zlength Z) (xs)) = n)) (PreH3 : (((@Zlength Z) (buckets)) = (bound + 1 ))) (PreH4 : (second <= (Znth first buckets 0))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (0 <= bound)) (PreH8 : (bound <= 8000000)) (PreH9 : ((-1000) <= x1)) (PreH10 : (x1 <= 1000)) (PreH11 : ((-1000) <= y1)) (PreH12 : (y1 <= 1000)) (PreH13 : ((-1000) <= x2)) (PreH14 : (x2 <= 1000)) (PreH15 : ((-1000) <= y2)) (PreH16 : (y2 <= 1000)) (PreH17 : (0 <= point)) (PreH18 : (point < n)) (PreH19 : (radius = (bound + 1 ))) (PreH20 : (first = (SquaredDistance (((@Znth Z) (point) (xs) (0))) (((@Znth Z) (point) (ys) (0))) (x1) (y1)))) (PreH21 : (second = (SquaredDistance (((@Znth Z) (point) (xs) (0))) (((@Znth Z) (point) (ys) (0))) (x2) (y2)))) (PreH22 : (0 <= first)) (PreH23 : (first <= bound)) (PreH24 : (0 <= second)) (PreH25 : (second <= bound)) (PreH26 : (MissileInput xs ys x1 y1 x2 y2 n bound )) (PreH27 : forall (k : Z), (((0 <= k) /\ (k <= bound)) -> ((0 <= ((@Znth Z) (k) (buckets) (0))) /\ (((@Znth Z) (k) (buckets) (0)) <= bound)))) (PreH28 : (MissileBuckets xs ys x1 y1 x2 y2 point bound buckets )),
  TT && emp 
|--
  “ (MissileBuckets xs ys x1 y1 x2 y2 (point + 1 ) bound buckets ) ”
  &&  emp
).

Definition missile_interception_entail_wit_5_2_split_goal_1 :=
forall (xs: (@list Z)) (ys: (@list Z)) (n: Z) (x1: Z) (y1: Z) (x2: Z) (y2: Z) (bound: Z) (buckets: (@list Z)) (point: Z) (radius: Z) (first: Z) (second: Z)  (PreH1 : (((@Zlength Z) (ys)) = n)) (PreH2 : (((@Zlength Z) (xs)) = n)) (PreH3 : (((@Zlength Z) (buckets)) = (bound + 1 ))) (PreH4 : (second <= (Znth first buckets 0))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (0 <= bound)) (PreH8 : (bound <= 8000000)) (PreH9 : ((-1000) <= x1)) (PreH10 : (x1 <= 1000)) (PreH11 : ((-1000) <= y1)) (PreH12 : (y1 <= 1000)) (PreH13 : ((-1000) <= x2)) (PreH14 : (x2 <= 1000)) (PreH15 : ((-1000) <= y2)) (PreH16 : (y2 <= 1000)) (PreH17 : (0 <= point)) (PreH18 : (point < n)) (PreH19 : (radius = (bound + 1 ))) (PreH20 : (first = (SquaredDistance (((@Znth Z) (point) (xs) (0))) (((@Znth Z) (point) (ys) (0))) (x1) (y1)))) (PreH21 : (second = (SquaredDistance (((@Znth Z) (point) (xs) (0))) (((@Znth Z) (point) (ys) (0))) (x2) (y2)))) (PreH22 : (0 <= first)) (PreH23 : (first <= bound)) (PreH24 : (0 <= second)) (PreH25 : (second <= bound)) (PreH26 : (MissileInput xs ys x1 y1 x2 y2 n bound )) (PreH27 : forall (k : Z), (((0 <= k) /\ (k <= bound)) -> ((0 <= ((@Znth Z) (k) (buckets) (0))) /\ (((@Znth Z) (k) (buckets) (0)) <= bound)))) (PreH28 : (MissileBuckets xs ys x1 y1 x2 y2 point bound buckets )),
  (MissileBuckets xs ys x1 y1 x2 y2 (point + 1 ) bound buckets )
.

Definition missile_interception_entail_wit_6 :=
(
forall (xs: (@list Z)) (ys: (@list Z)) (x: Z) (y: Z) (n: Z) (x1: Z) (y1: Z) (x2: Z) (y2: Z) (bound: Z) (bucket: Z) (buckets: (@list Z)) (point: Z) (radius: Z)  (PreH1 : (point >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= bound)) (PreH5 : (bound <= 8000000)) (PreH6 : ((-1000) <= x1)) (PreH7 : (x1 <= 1000)) (PreH8 : ((-1000) <= y1)) (PreH9 : (y1 <= 1000)) (PreH10 : ((-1000) <= x2)) (PreH11 : (x2 <= 1000)) (PreH12 : ((-1000) <= y2)) (PreH13 : (y2 <= 1000)) (PreH14 : (0 <= point)) (PreH15 : (point <= n)) (PreH16 : (radius = (bound + 1 ))) (PreH17 : (MissileInput xs ys x1 y1 x2 y2 n bound )) (PreH18 : forall (k : Z), (((0 <= k) /\ (k <= bound)) -> ((0 <= ((@Znth Z) (k) (buckets) (0))) /\ (((@Znth Z) (k) (buckets) (0)) <= bound)))) (PreH19 : (MissileBuckets xs ys x1 y1 x2 y2 point bound buckets )),
  ((( &( "answer" ) )) # Int  |-> bound)
  **  ((( &( "needed" ) )) # Int  |-> 0)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "x1" ) )) # Int  |-> x1)
  **  ((( &( "y1" ) )) # Int  |-> y1)
  **  ((( &( "x2" ) )) # Int  |-> x2)
  **  ((( &( "y2" ) )) # Int  |-> y2)
  **  ((( &( "bound" ) )) # Int  |-> bound)
  **  ((( &( "bucket" ) )) # Ptr  |-> bucket)
  **  ((( &( "point" ) )) # Int  |-> point)
  **  ((( &( "radius" ) )) # Int  |-> bound)
  **  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.full bucket (bound + 1 ) buckets )
|--
  EX (buckets_2: (@list Z))  (radius_2: Z)  (point_2: Z)  (needed: Z)  (answer: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= bound) ”
  &&  “ (bound <= 8000000) ”
  &&  “ ((-1) <= radius_2) ”
  &&  “ (radius_2 <= bound) ”
  &&  “ (point_2 = n) ”
  &&  “ (0 <= needed) ”
  &&  “ (needed <= bound) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= bound) ”
  &&  “ (MissileInput xs ys x1 y1 x2 y2 n bound ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k <= bound)) -> ((0 <= ((@Znth Z) (k) (buckets_2) (0))) /\ (((@Znth Z) (k) (buckets_2) (0)) <= bound))) ”
  &&  “ (MissileBuckets xs ys x1 y1 x2 y2 n bound buckets_2 ) ”
  &&  “ (MissileRemainingRadius xs ys x1 y1 x2 y2 radius_2 needed ) ”
  &&  “ (MissilePartialOptimum xs ys x1 y1 x2 y2 (radius_2 + 1 ) bound answer ) ”
  &&  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "x1" ) )) # Int  |-> x1)
  **  ((( &( "y1" ) )) # Int  |-> y1)
  **  ((( &( "x2" ) )) # Int  |-> x2)
  **  ((( &( "y2" ) )) # Int  |-> y2)
  **  ((( &( "bound" ) )) # Int  |-> bound)
  **  ((( &( "bucket" ) )) # Ptr  |-> bucket)
  **  ((( &( "radius" ) )) # Int  |-> radius_2)
  **  ((( &( "point" ) )) # Int  |-> point_2)
  **  ((( &( "needed" ) )) # Int  |-> needed)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.full bucket (bound + 1 ) buckets_2 )
) \/
(
forall (xs: (@list Z)) (ys: (@list Z)) (n: Z) (x1: Z) (y1: Z) (x2: Z) (y2: Z) (bound: Z) (buckets: (@list Z)) (point: Z) (radius: Z)  (PreH1 : (((@Zlength Z) (buckets)) = (bound + 1 ))) (PreH2 : (((@Zlength Z) (ys)) = n)) (PreH3 : (((@Zlength Z) (xs)) = n)) (PreH4 : (point >= n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (0 <= bound)) (PreH8 : (bound <= 8000000)) (PreH9 : ((-1000) <= x1)) (PreH10 : (x1 <= 1000)) (PreH11 : ((-1000) <= y1)) (PreH12 : (y1 <= 1000)) (PreH13 : ((-1000) <= x2)) (PreH14 : (x2 <= 1000)) (PreH15 : ((-1000) <= y2)) (PreH16 : (y2 <= 1000)) (PreH17 : (0 <= point)) (PreH18 : (point <= n)) (PreH19 : (radius = (bound + 1 ))) (PreH20 : (MissileInput xs ys x1 y1 x2 y2 n bound )) (PreH21 : forall (k : Z), (((0 <= k) /\ (k <= bound)) -> ((0 <= ((@Znth Z) (k) (buckets) (0))) /\ (((@Znth Z) (k) (buckets) (0)) <= bound)))) (PreH22 : (MissileBuckets xs ys x1 y1 x2 y2 point bound buckets )),
  TT && emp 
|--
  “ (MissilePartialOptimum xs ys x1 y1 x2 y2 (bound + 1 ) bound bound ) ”
  &&  “ (MissileRemainingRadius xs ys x1 y1 x2 y2 bound 0 ) ”
  &&  “ (MissileBuckets xs ys x1 y1 x2 y2 n bound buckets ) ”
  &&  emp
).

Definition missile_interception_entail_wit_6_split_goal_1 :=
forall (xs: (@list Z)) (ys: (@list Z)) (n: Z) (x1: Z) (y1: Z) (x2: Z) (y2: Z) (bound: Z) (buckets: (@list Z)) (point: Z) (radius: Z)  (PreH1 : (((@Zlength Z) (buckets)) = (bound + 1 ))) (PreH2 : (((@Zlength Z) (ys)) = n)) (PreH3 : (((@Zlength Z) (xs)) = n)) (PreH4 : (point >= n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (0 <= bound)) (PreH8 : (bound <= 8000000)) (PreH9 : ((-1000) <= x1)) (PreH10 : (x1 <= 1000)) (PreH11 : ((-1000) <= y1)) (PreH12 : (y1 <= 1000)) (PreH13 : ((-1000) <= x2)) (PreH14 : (x2 <= 1000)) (PreH15 : ((-1000) <= y2)) (PreH16 : (y2 <= 1000)) (PreH17 : (0 <= point)) (PreH18 : (point <= n)) (PreH19 : (radius = (bound + 1 ))) (PreH20 : (MissileInput xs ys x1 y1 x2 y2 n bound )) (PreH21 : forall (k : Z), (((0 <= k) /\ (k <= bound)) -> ((0 <= ((@Znth Z) (k) (buckets) (0))) /\ (((@Znth Z) (k) (buckets) (0)) <= bound)))) (PreH22 : (MissileBuckets xs ys x1 y1 x2 y2 point bound buckets )),
  (MissilePartialOptimum xs ys x1 y1 x2 y2 (bound + 1 ) bound bound )
.

Definition missile_interception_entail_wit_6_split_goal_2 :=
forall (xs: (@list Z)) (ys: (@list Z)) (n: Z) (x1: Z) (y1: Z) (x2: Z) (y2: Z) (bound: Z) (buckets: (@list Z)) (point: Z) (radius: Z)  (PreH1 : (((@Zlength Z) (buckets)) = (bound + 1 ))) (PreH2 : (((@Zlength Z) (ys)) = n)) (PreH3 : (((@Zlength Z) (xs)) = n)) (PreH4 : (point >= n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (0 <= bound)) (PreH8 : (bound <= 8000000)) (PreH9 : ((-1000) <= x1)) (PreH10 : (x1 <= 1000)) (PreH11 : ((-1000) <= y1)) (PreH12 : (y1 <= 1000)) (PreH13 : ((-1000) <= x2)) (PreH14 : (x2 <= 1000)) (PreH15 : ((-1000) <= y2)) (PreH16 : (y2 <= 1000)) (PreH17 : (0 <= point)) (PreH18 : (point <= n)) (PreH19 : (radius = (bound + 1 ))) (PreH20 : (MissileInput xs ys x1 y1 x2 y2 n bound )) (PreH21 : forall (k : Z), (((0 <= k) /\ (k <= bound)) -> ((0 <= ((@Znth Z) (k) (buckets) (0))) /\ (((@Znth Z) (k) (buckets) (0)) <= bound)))) (PreH22 : (MissileBuckets xs ys x1 y1 x2 y2 point bound buckets )),
  (MissileRemainingRadius xs ys x1 y1 x2 y2 bound 0 )
.

Definition missile_interception_entail_wit_6_split_goal_3 :=
forall (xs: (@list Z)) (ys: (@list Z)) (n: Z) (x1: Z) (y1: Z) (x2: Z) (y2: Z) (bound: Z) (buckets: (@list Z)) (point: Z) (radius: Z)  (PreH1 : (((@Zlength Z) (buckets)) = (bound + 1 ))) (PreH2 : (((@Zlength Z) (ys)) = n)) (PreH3 : (((@Zlength Z) (xs)) = n)) (PreH4 : (point >= n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (0 <= bound)) (PreH8 : (bound <= 8000000)) (PreH9 : ((-1000) <= x1)) (PreH10 : (x1 <= 1000)) (PreH11 : ((-1000) <= y1)) (PreH12 : (y1 <= 1000)) (PreH13 : ((-1000) <= x2)) (PreH14 : (x2 <= 1000)) (PreH15 : ((-1000) <= y2)) (PreH16 : (y2 <= 1000)) (PreH17 : (0 <= point)) (PreH18 : (point <= n)) (PreH19 : (radius = (bound + 1 ))) (PreH20 : (MissileInput xs ys x1 y1 x2 y2 n bound )) (PreH21 : forall (k : Z), (((0 <= k) /\ (k <= bound)) -> ((0 <= ((@Znth Z) (k) (buckets) (0))) /\ (((@Znth Z) (k) (buckets) (0)) <= bound)))) (PreH22 : (MissileBuckets xs ys x1 y1 x2 y2 point bound buckets )),
  (MissileBuckets xs ys x1 y1 x2 y2 n bound buckets )
.

Definition missile_interception_entail_wit_7_1 :=
(
forall (xs: (@list Z)) (ys: (@list Z)) (x: Z) (y: Z) (n: Z) (x1: Z) (y1: Z) (x2: Z) (y2: Z) (bound: Z) (bucket: Z) (buckets: (@list Z)) (radius: Z) (point: Z) (needed: Z) (answer: Z)  (PreH1 : ((Znth radius buckets 0) > needed)) (PreH2 : ((radius + needed ) < answer)) (PreH3 : (radius >= 0)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (0 <= bound)) (PreH7 : (bound <= 8000000)) (PreH8 : ((-1) <= radius)) (PreH9 : (radius <= bound)) (PreH10 : (point = n)) (PreH11 : (0 <= needed)) (PreH12 : (needed <= bound)) (PreH13 : (0 <= answer)) (PreH14 : (answer <= bound)) (PreH15 : (MissileInput xs ys x1 y1 x2 y2 n bound )) (PreH16 : forall (k : Z), (((0 <= k) /\ (k <= bound)) -> ((0 <= ((@Znth Z) (k) (buckets) (0))) /\ (((@Znth Z) (k) (buckets) (0)) <= bound)))) (PreH17 : (MissileBuckets xs ys x1 y1 x2 y2 n bound buckets )) (PreH18 : (MissileRemainingRadius xs ys x1 y1 x2 y2 radius needed )) (PreH19 : (MissilePartialOptimum xs ys x1 y1 x2 y2 (radius + 1 ) bound answer )),
  (IntArray.full bucket (bound + 1 ) buckets )
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "x1" ) )) # Int  |-> x1)
  **  ((( &( "y1" ) )) # Int  |-> y1)
  **  ((( &( "x2" ) )) # Int  |-> x2)
  **  ((( &( "y2" ) )) # Int  |-> y2)
  **  ((( &( "bound" ) )) # Int  |-> bound)
  **  ((( &( "bucket" ) )) # Ptr  |-> bucket)
  **  ((( &( "radius" ) )) # Int  |-> (radius - 1 ))
  **  ((( &( "point" ) )) # Int  |-> point)
  **  ((( &( "needed" ) )) # Int  |-> (Znth radius buckets 0))
  **  ((( &( "answer" ) )) # Int  |-> (radius + needed ))
  **  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
|--
  EX (buckets_2: (@list Z))  (radius_2: Z)  (point_2: Z)  (needed_2: Z)  (answer_2: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= bound) ”
  &&  “ (bound <= 8000000) ”
  &&  “ ((-1) <= radius_2) ”
  &&  “ (radius_2 <= bound) ”
  &&  “ (point_2 = n) ”
  &&  “ (0 <= needed_2) ”
  &&  “ (needed_2 <= bound) ”
  &&  “ (0 <= answer_2) ”
  &&  “ (answer_2 <= bound) ”
  &&  “ (MissileInput xs ys x1 y1 x2 y2 n bound ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k <= bound)) -> ((0 <= ((@Znth Z) (k) (buckets_2) (0))) /\ (((@Znth Z) (k) (buckets_2) (0)) <= bound))) ”
  &&  “ (MissileBuckets xs ys x1 y1 x2 y2 n bound buckets_2 ) ”
  &&  “ (MissileRemainingRadius xs ys x1 y1 x2 y2 radius_2 needed_2 ) ”
  &&  “ (MissilePartialOptimum xs ys x1 y1 x2 y2 (radius_2 + 1 ) bound answer_2 ) ”
  &&  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "x1" ) )) # Int  |-> x1)
  **  ((( &( "y1" ) )) # Int  |-> y1)
  **  ((( &( "x2" ) )) # Int  |-> x2)
  **  ((( &( "y2" ) )) # Int  |-> y2)
  **  ((( &( "bound" ) )) # Int  |-> bound)
  **  ((( &( "bucket" ) )) # Ptr  |-> bucket)
  **  ((( &( "radius" ) )) # Int  |-> radius_2)
  **  ((( &( "point" ) )) # Int  |-> point_2)
  **  ((( &( "needed" ) )) # Int  |-> needed_2)
  **  ((( &( "answer" ) )) # Int  |-> answer_2)
  **  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.full bucket (bound + 1 ) buckets_2 )
) \/
(
forall (xs: (@list Z)) (ys: (@list Z)) (n: Z) (x1: Z) (y1: Z) (x2: Z) (y2: Z) (bound: Z) (buckets: (@list Z)) (radius: Z) (point: Z) (needed: Z) (answer: Z)  (PreH1 : (((@Zlength Z) (ys)) = n)) (PreH2 : (((@Zlength Z) (xs)) = n)) (PreH3 : (((@Zlength Z) (buckets)) = (bound + 1 ))) (PreH4 : ((Znth radius buckets 0) > needed)) (PreH5 : ((radius + needed ) < answer)) (PreH6 : (radius >= 0)) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (0 <= bound)) (PreH10 : (bound <= 8000000)) (PreH11 : ((-1) <= radius)) (PreH12 : (radius <= bound)) (PreH13 : (point = n)) (PreH14 : (0 <= needed)) (PreH15 : (needed <= bound)) (PreH16 : (0 <= answer)) (PreH17 : (answer <= bound)) (PreH18 : (MissileInput xs ys x1 y1 x2 y2 n bound )) (PreH19 : forall (k : Z), (((0 <= k) /\ (k <= bound)) -> ((0 <= ((@Znth Z) (k) (buckets) (0))) /\ (((@Znth Z) (k) (buckets) (0)) <= bound)))) (PreH20 : (MissileBuckets xs ys x1 y1 x2 y2 n bound buckets )) (PreH21 : (MissileRemainingRadius xs ys x1 y1 x2 y2 radius needed )) (PreH22 : (MissilePartialOptimum xs ys x1 y1 x2 y2 (radius + 1 ) bound answer )),
  TT && emp 
|--
  “ (MissilePartialOptimum xs ys x1 y1 x2 y2 ((radius - 1 ) + 1 ) bound (radius + needed ) ) ”
  &&  “ (MissileRemainingRadius xs ys x1 y1 x2 y2 (radius - 1 ) (Znth radius buckets 0) ) ”
  &&  “ ((Znth radius buckets 0) <= bound) ”
  &&  emp
).

Definition missile_interception_entail_wit_7_1_split_goal_1 :=
forall (xs: (@list Z)) (ys: (@list Z)) (n: Z) (x1: Z) (y1: Z) (x2: Z) (y2: Z) (bound: Z) (buckets: (@list Z)) (radius: Z) (point: Z) (needed: Z) (answer: Z)  (PreH1 : (((@Zlength Z) (ys)) = n)) (PreH2 : (((@Zlength Z) (xs)) = n)) (PreH3 : (((@Zlength Z) (buckets)) = (bound + 1 ))) (PreH4 : ((Znth radius buckets 0) > needed)) (PreH5 : ((radius + needed ) < answer)) (PreH6 : (radius >= 0)) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (0 <= bound)) (PreH10 : (bound <= 8000000)) (PreH11 : ((-1) <= radius)) (PreH12 : (radius <= bound)) (PreH13 : (point = n)) (PreH14 : (0 <= needed)) (PreH15 : (needed <= bound)) (PreH16 : (0 <= answer)) (PreH17 : (answer <= bound)) (PreH18 : (MissileInput xs ys x1 y1 x2 y2 n bound )) (PreH19 : forall (k : Z), (((0 <= k) /\ (k <= bound)) -> ((0 <= ((@Znth Z) (k) (buckets) (0))) /\ (((@Znth Z) (k) (buckets) (0)) <= bound)))) (PreH20 : (MissileBuckets xs ys x1 y1 x2 y2 n bound buckets )) (PreH21 : (MissileRemainingRadius xs ys x1 y1 x2 y2 radius needed )) (PreH22 : (MissilePartialOptimum xs ys x1 y1 x2 y2 (radius + 1 ) bound answer )),
  (MissilePartialOptimum xs ys x1 y1 x2 y2 ((radius - 1 ) + 1 ) bound (radius + needed ) )
.

Definition missile_interception_entail_wit_7_1_split_goal_2 :=
forall (xs: (@list Z)) (ys: (@list Z)) (n: Z) (x1: Z) (y1: Z) (x2: Z) (y2: Z) (bound: Z) (buckets: (@list Z)) (radius: Z) (point: Z) (needed: Z) (answer: Z)  (PreH1 : (((@Zlength Z) (ys)) = n)) (PreH2 : (((@Zlength Z) (xs)) = n)) (PreH3 : (((@Zlength Z) (buckets)) = (bound + 1 ))) (PreH4 : ((Znth radius buckets 0) > needed)) (PreH5 : ((radius + needed ) < answer)) (PreH6 : (radius >= 0)) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (0 <= bound)) (PreH10 : (bound <= 8000000)) (PreH11 : ((-1) <= radius)) (PreH12 : (radius <= bound)) (PreH13 : (point = n)) (PreH14 : (0 <= needed)) (PreH15 : (needed <= bound)) (PreH16 : (0 <= answer)) (PreH17 : (answer <= bound)) (PreH18 : (MissileInput xs ys x1 y1 x2 y2 n bound )) (PreH19 : forall (k : Z), (((0 <= k) /\ (k <= bound)) -> ((0 <= ((@Znth Z) (k) (buckets) (0))) /\ (((@Znth Z) (k) (buckets) (0)) <= bound)))) (PreH20 : (MissileBuckets xs ys x1 y1 x2 y2 n bound buckets )) (PreH21 : (MissileRemainingRadius xs ys x1 y1 x2 y2 radius needed )) (PreH22 : (MissilePartialOptimum xs ys x1 y1 x2 y2 (radius + 1 ) bound answer )),
  (MissileRemainingRadius xs ys x1 y1 x2 y2 (radius - 1 ) (Znth radius buckets 0) )
.

Definition missile_interception_entail_wit_7_1_split_goal_3 :=
forall (xs: (@list Z)) (ys: (@list Z)) (n: Z) (x1: Z) (y1: Z) (x2: Z) (y2: Z) (bound: Z) (buckets: (@list Z)) (radius: Z) (point: Z) (needed: Z) (answer: Z)  (PreH1 : (((@Zlength Z) (ys)) = n)) (PreH2 : (((@Zlength Z) (xs)) = n)) (PreH3 : (((@Zlength Z) (buckets)) = (bound + 1 ))) (PreH4 : ((Znth radius buckets 0) > needed)) (PreH5 : ((radius + needed ) < answer)) (PreH6 : (radius >= 0)) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (0 <= bound)) (PreH10 : (bound <= 8000000)) (PreH11 : ((-1) <= radius)) (PreH12 : (radius <= bound)) (PreH13 : (point = n)) (PreH14 : (0 <= needed)) (PreH15 : (needed <= bound)) (PreH16 : (0 <= answer)) (PreH17 : (answer <= bound)) (PreH18 : (MissileInput xs ys x1 y1 x2 y2 n bound )) (PreH19 : forall (k : Z), (((0 <= k) /\ (k <= bound)) -> ((0 <= ((@Znth Z) (k) (buckets) (0))) /\ (((@Znth Z) (k) (buckets) (0)) <= bound)))) (PreH20 : (MissileBuckets xs ys x1 y1 x2 y2 n bound buckets )) (PreH21 : (MissileRemainingRadius xs ys x1 y1 x2 y2 radius needed )) (PreH22 : (MissilePartialOptimum xs ys x1 y1 x2 y2 (radius + 1 ) bound answer )),
  ((Znth radius buckets 0) <= bound)
.

Definition missile_interception_entail_wit_7_2 :=
(
forall (xs: (@list Z)) (ys: (@list Z)) (x: Z) (y: Z) (n: Z) (x1: Z) (y1: Z) (x2: Z) (y2: Z) (bound: Z) (bucket: Z) (buckets: (@list Z)) (radius: Z) (point: Z) (needed: Z) (answer: Z)  (PreH1 : ((Znth radius buckets 0) > needed)) (PreH2 : ((radius + needed ) >= answer)) (PreH3 : (radius >= 0)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (0 <= bound)) (PreH7 : (bound <= 8000000)) (PreH8 : ((-1) <= radius)) (PreH9 : (radius <= bound)) (PreH10 : (point = n)) (PreH11 : (0 <= needed)) (PreH12 : (needed <= bound)) (PreH13 : (0 <= answer)) (PreH14 : (answer <= bound)) (PreH15 : (MissileInput xs ys x1 y1 x2 y2 n bound )) (PreH16 : forall (k : Z), (((0 <= k) /\ (k <= bound)) -> ((0 <= ((@Znth Z) (k) (buckets) (0))) /\ (((@Znth Z) (k) (buckets) (0)) <= bound)))) (PreH17 : (MissileBuckets xs ys x1 y1 x2 y2 n bound buckets )) (PreH18 : (MissileRemainingRadius xs ys x1 y1 x2 y2 radius needed )) (PreH19 : (MissilePartialOptimum xs ys x1 y1 x2 y2 (radius + 1 ) bound answer )),
  (IntArray.full bucket (bound + 1 ) buckets )
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "x1" ) )) # Int  |-> x1)
  **  ((( &( "y1" ) )) # Int  |-> y1)
  **  ((( &( "x2" ) )) # Int  |-> x2)
  **  ((( &( "y2" ) )) # Int  |-> y2)
  **  ((( &( "bound" ) )) # Int  |-> bound)
  **  ((( &( "bucket" ) )) # Ptr  |-> bucket)
  **  ((( &( "radius" ) )) # Int  |-> (radius - 1 ))
  **  ((( &( "point" ) )) # Int  |-> point)
  **  ((( &( "needed" ) )) # Int  |-> (Znth radius buckets 0))
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
|--
  EX (buckets_2: (@list Z))  (radius_2: Z)  (point_2: Z)  (needed_2: Z)  (answer_2: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= bound) ”
  &&  “ (bound <= 8000000) ”
  &&  “ ((-1) <= radius_2) ”
  &&  “ (radius_2 <= bound) ”
  &&  “ (point_2 = n) ”
  &&  “ (0 <= needed_2) ”
  &&  “ (needed_2 <= bound) ”
  &&  “ (0 <= answer_2) ”
  &&  “ (answer_2 <= bound) ”
  &&  “ (MissileInput xs ys x1 y1 x2 y2 n bound ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k <= bound)) -> ((0 <= ((@Znth Z) (k) (buckets_2) (0))) /\ (((@Znth Z) (k) (buckets_2) (0)) <= bound))) ”
  &&  “ (MissileBuckets xs ys x1 y1 x2 y2 n bound buckets_2 ) ”
  &&  “ (MissileRemainingRadius xs ys x1 y1 x2 y2 radius_2 needed_2 ) ”
  &&  “ (MissilePartialOptimum xs ys x1 y1 x2 y2 (radius_2 + 1 ) bound answer_2 ) ”
  &&  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "x1" ) )) # Int  |-> x1)
  **  ((( &( "y1" ) )) # Int  |-> y1)
  **  ((( &( "x2" ) )) # Int  |-> x2)
  **  ((( &( "y2" ) )) # Int  |-> y2)
  **  ((( &( "bound" ) )) # Int  |-> bound)
  **  ((( &( "bucket" ) )) # Ptr  |-> bucket)
  **  ((( &( "radius" ) )) # Int  |-> radius_2)
  **  ((( &( "point" ) )) # Int  |-> point_2)
  **  ((( &( "needed" ) )) # Int  |-> needed_2)
  **  ((( &( "answer" ) )) # Int  |-> answer_2)
  **  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.full bucket (bound + 1 ) buckets_2 )
) \/
(
forall (xs: (@list Z)) (ys: (@list Z)) (n: Z) (x1: Z) (y1: Z) (x2: Z) (y2: Z) (bound: Z) (buckets: (@list Z)) (radius: Z) (point: Z) (needed: Z) (answer: Z)  (PreH1 : (((@Zlength Z) (ys)) = n)) (PreH2 : (((@Zlength Z) (xs)) = n)) (PreH3 : (((@Zlength Z) (buckets)) = (bound + 1 ))) (PreH4 : ((Znth radius buckets 0) > needed)) (PreH5 : ((radius + needed ) >= answer)) (PreH6 : (radius >= 0)) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (0 <= bound)) (PreH10 : (bound <= 8000000)) (PreH11 : ((-1) <= radius)) (PreH12 : (radius <= bound)) (PreH13 : (point = n)) (PreH14 : (0 <= needed)) (PreH15 : (needed <= bound)) (PreH16 : (0 <= answer)) (PreH17 : (answer <= bound)) (PreH18 : (MissileInput xs ys x1 y1 x2 y2 n bound )) (PreH19 : forall (k : Z), (((0 <= k) /\ (k <= bound)) -> ((0 <= ((@Znth Z) (k) (buckets) (0))) /\ (((@Znth Z) (k) (buckets) (0)) <= bound)))) (PreH20 : (MissileBuckets xs ys x1 y1 x2 y2 n bound buckets )) (PreH21 : (MissileRemainingRadius xs ys x1 y1 x2 y2 radius needed )) (PreH22 : (MissilePartialOptimum xs ys x1 y1 x2 y2 (radius + 1 ) bound answer )),
  TT && emp 
|--
  “ (MissilePartialOptimum xs ys x1 y1 x2 y2 ((radius - 1 ) + 1 ) bound answer ) ”
  &&  “ (MissileRemainingRadius xs ys x1 y1 x2 y2 (radius - 1 ) (Znth radius buckets 0) ) ”
  &&  “ ((Znth radius buckets 0) <= bound) ”
  &&  emp
).

Definition missile_interception_entail_wit_7_2_split_goal_1 :=
forall (xs: (@list Z)) (ys: (@list Z)) (n: Z) (x1: Z) (y1: Z) (x2: Z) (y2: Z) (bound: Z) (buckets: (@list Z)) (radius: Z) (point: Z) (needed: Z) (answer: Z)  (PreH1 : (((@Zlength Z) (ys)) = n)) (PreH2 : (((@Zlength Z) (xs)) = n)) (PreH3 : (((@Zlength Z) (buckets)) = (bound + 1 ))) (PreH4 : ((Znth radius buckets 0) > needed)) (PreH5 : ((radius + needed ) >= answer)) (PreH6 : (radius >= 0)) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (0 <= bound)) (PreH10 : (bound <= 8000000)) (PreH11 : ((-1) <= radius)) (PreH12 : (radius <= bound)) (PreH13 : (point = n)) (PreH14 : (0 <= needed)) (PreH15 : (needed <= bound)) (PreH16 : (0 <= answer)) (PreH17 : (answer <= bound)) (PreH18 : (MissileInput xs ys x1 y1 x2 y2 n bound )) (PreH19 : forall (k : Z), (((0 <= k) /\ (k <= bound)) -> ((0 <= ((@Znth Z) (k) (buckets) (0))) /\ (((@Znth Z) (k) (buckets) (0)) <= bound)))) (PreH20 : (MissileBuckets xs ys x1 y1 x2 y2 n bound buckets )) (PreH21 : (MissileRemainingRadius xs ys x1 y1 x2 y2 radius needed )) (PreH22 : (MissilePartialOptimum xs ys x1 y1 x2 y2 (radius + 1 ) bound answer )),
  (MissilePartialOptimum xs ys x1 y1 x2 y2 ((radius - 1 ) + 1 ) bound answer )
.

Definition missile_interception_entail_wit_7_2_split_goal_2 :=
forall (xs: (@list Z)) (ys: (@list Z)) (n: Z) (x1: Z) (y1: Z) (x2: Z) (y2: Z) (bound: Z) (buckets: (@list Z)) (radius: Z) (point: Z) (needed: Z) (answer: Z)  (PreH1 : (((@Zlength Z) (ys)) = n)) (PreH2 : (((@Zlength Z) (xs)) = n)) (PreH3 : (((@Zlength Z) (buckets)) = (bound + 1 ))) (PreH4 : ((Znth radius buckets 0) > needed)) (PreH5 : ((radius + needed ) >= answer)) (PreH6 : (radius >= 0)) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (0 <= bound)) (PreH10 : (bound <= 8000000)) (PreH11 : ((-1) <= radius)) (PreH12 : (radius <= bound)) (PreH13 : (point = n)) (PreH14 : (0 <= needed)) (PreH15 : (needed <= bound)) (PreH16 : (0 <= answer)) (PreH17 : (answer <= bound)) (PreH18 : (MissileInput xs ys x1 y1 x2 y2 n bound )) (PreH19 : forall (k : Z), (((0 <= k) /\ (k <= bound)) -> ((0 <= ((@Znth Z) (k) (buckets) (0))) /\ (((@Znth Z) (k) (buckets) (0)) <= bound)))) (PreH20 : (MissileBuckets xs ys x1 y1 x2 y2 n bound buckets )) (PreH21 : (MissileRemainingRadius xs ys x1 y1 x2 y2 radius needed )) (PreH22 : (MissilePartialOptimum xs ys x1 y1 x2 y2 (radius + 1 ) bound answer )),
  (MissileRemainingRadius xs ys x1 y1 x2 y2 (radius - 1 ) (Znth radius buckets 0) )
.

Definition missile_interception_entail_wit_7_2_split_goal_3 :=
forall (xs: (@list Z)) (ys: (@list Z)) (n: Z) (x1: Z) (y1: Z) (x2: Z) (y2: Z) (bound: Z) (buckets: (@list Z)) (radius: Z) (point: Z) (needed: Z) (answer: Z)  (PreH1 : (((@Zlength Z) (ys)) = n)) (PreH2 : (((@Zlength Z) (xs)) = n)) (PreH3 : (((@Zlength Z) (buckets)) = (bound + 1 ))) (PreH4 : ((Znth radius buckets 0) > needed)) (PreH5 : ((radius + needed ) >= answer)) (PreH6 : (radius >= 0)) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (0 <= bound)) (PreH10 : (bound <= 8000000)) (PreH11 : ((-1) <= radius)) (PreH12 : (radius <= bound)) (PreH13 : (point = n)) (PreH14 : (0 <= needed)) (PreH15 : (needed <= bound)) (PreH16 : (0 <= answer)) (PreH17 : (answer <= bound)) (PreH18 : (MissileInput xs ys x1 y1 x2 y2 n bound )) (PreH19 : forall (k : Z), (((0 <= k) /\ (k <= bound)) -> ((0 <= ((@Znth Z) (k) (buckets) (0))) /\ (((@Znth Z) (k) (buckets) (0)) <= bound)))) (PreH20 : (MissileBuckets xs ys x1 y1 x2 y2 n bound buckets )) (PreH21 : (MissileRemainingRadius xs ys x1 y1 x2 y2 radius needed )) (PreH22 : (MissilePartialOptimum xs ys x1 y1 x2 y2 (radius + 1 ) bound answer )),
  ((Znth radius buckets 0) <= bound)
.

Definition missile_interception_entail_wit_7_3 :=
(
forall (xs: (@list Z)) (ys: (@list Z)) (x: Z) (y: Z) (n: Z) (x1: Z) (y1: Z) (x2: Z) (y2: Z) (bound: Z) (bucket: Z) (buckets: (@list Z)) (radius: Z) (point: Z) (needed: Z) (answer: Z)  (PreH1 : ((Znth radius buckets 0) <= needed)) (PreH2 : ((radius + needed ) < answer)) (PreH3 : (radius >= 0)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (0 <= bound)) (PreH7 : (bound <= 8000000)) (PreH8 : ((-1) <= radius)) (PreH9 : (radius <= bound)) (PreH10 : (point = n)) (PreH11 : (0 <= needed)) (PreH12 : (needed <= bound)) (PreH13 : (0 <= answer)) (PreH14 : (answer <= bound)) (PreH15 : (MissileInput xs ys x1 y1 x2 y2 n bound )) (PreH16 : forall (k : Z), (((0 <= k) /\ (k <= bound)) -> ((0 <= ((@Znth Z) (k) (buckets) (0))) /\ (((@Znth Z) (k) (buckets) (0)) <= bound)))) (PreH17 : (MissileBuckets xs ys x1 y1 x2 y2 n bound buckets )) (PreH18 : (MissileRemainingRadius xs ys x1 y1 x2 y2 radius needed )) (PreH19 : (MissilePartialOptimum xs ys x1 y1 x2 y2 (radius + 1 ) bound answer )),
  (IntArray.full bucket (bound + 1 ) buckets )
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "x1" ) )) # Int  |-> x1)
  **  ((( &( "y1" ) )) # Int  |-> y1)
  **  ((( &( "x2" ) )) # Int  |-> x2)
  **  ((( &( "y2" ) )) # Int  |-> y2)
  **  ((( &( "bound" ) )) # Int  |-> bound)
  **  ((( &( "bucket" ) )) # Ptr  |-> bucket)
  **  ((( &( "radius" ) )) # Int  |-> (radius - 1 ))
  **  ((( &( "point" ) )) # Int  |-> point)
  **  ((( &( "needed" ) )) # Int  |-> needed)
  **  ((( &( "answer" ) )) # Int  |-> (radius + needed ))
  **  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
|--
  EX (buckets_2: (@list Z))  (radius_2: Z)  (point_2: Z)  (needed_2: Z)  (answer_2: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= bound) ”
  &&  “ (bound <= 8000000) ”
  &&  “ ((-1) <= radius_2) ”
  &&  “ (radius_2 <= bound) ”
  &&  “ (point_2 = n) ”
  &&  “ (0 <= needed_2) ”
  &&  “ (needed_2 <= bound) ”
  &&  “ (0 <= answer_2) ”
  &&  “ (answer_2 <= bound) ”
  &&  “ (MissileInput xs ys x1 y1 x2 y2 n bound ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k <= bound)) -> ((0 <= ((@Znth Z) (k) (buckets_2) (0))) /\ (((@Znth Z) (k) (buckets_2) (0)) <= bound))) ”
  &&  “ (MissileBuckets xs ys x1 y1 x2 y2 n bound buckets_2 ) ”
  &&  “ (MissileRemainingRadius xs ys x1 y1 x2 y2 radius_2 needed_2 ) ”
  &&  “ (MissilePartialOptimum xs ys x1 y1 x2 y2 (radius_2 + 1 ) bound answer_2 ) ”
  &&  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "x1" ) )) # Int  |-> x1)
  **  ((( &( "y1" ) )) # Int  |-> y1)
  **  ((( &( "x2" ) )) # Int  |-> x2)
  **  ((( &( "y2" ) )) # Int  |-> y2)
  **  ((( &( "bound" ) )) # Int  |-> bound)
  **  ((( &( "bucket" ) )) # Ptr  |-> bucket)
  **  ((( &( "radius" ) )) # Int  |-> radius_2)
  **  ((( &( "point" ) )) # Int  |-> point_2)
  **  ((( &( "needed" ) )) # Int  |-> needed_2)
  **  ((( &( "answer" ) )) # Int  |-> answer_2)
  **  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.full bucket (bound + 1 ) buckets_2 )
) \/
(
forall (xs: (@list Z)) (ys: (@list Z)) (n: Z) (x1: Z) (y1: Z) (x2: Z) (y2: Z) (bound: Z) (buckets: (@list Z)) (radius: Z) (point: Z) (needed: Z) (answer: Z)  (PreH1 : (((@Zlength Z) (ys)) = n)) (PreH2 : (((@Zlength Z) (xs)) = n)) (PreH3 : (((@Zlength Z) (buckets)) = (bound + 1 ))) (PreH4 : ((Znth radius buckets 0) <= needed)) (PreH5 : ((radius + needed ) < answer)) (PreH6 : (radius >= 0)) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (0 <= bound)) (PreH10 : (bound <= 8000000)) (PreH11 : ((-1) <= radius)) (PreH12 : (radius <= bound)) (PreH13 : (point = n)) (PreH14 : (0 <= needed)) (PreH15 : (needed <= bound)) (PreH16 : (0 <= answer)) (PreH17 : (answer <= bound)) (PreH18 : (MissileInput xs ys x1 y1 x2 y2 n bound )) (PreH19 : forall (k : Z), (((0 <= k) /\ (k <= bound)) -> ((0 <= ((@Znth Z) (k) (buckets) (0))) /\ (((@Znth Z) (k) (buckets) (0)) <= bound)))) (PreH20 : (MissileBuckets xs ys x1 y1 x2 y2 n bound buckets )) (PreH21 : (MissileRemainingRadius xs ys x1 y1 x2 y2 radius needed )) (PreH22 : (MissilePartialOptimum xs ys x1 y1 x2 y2 (radius + 1 ) bound answer )),
  TT && emp 
|--
  “ (MissilePartialOptimum xs ys x1 y1 x2 y2 ((radius - 1 ) + 1 ) bound (radius + needed ) ) ”
  &&  “ (MissileRemainingRadius xs ys x1 y1 x2 y2 (radius - 1 ) needed ) ”
  &&  emp
).

Definition missile_interception_entail_wit_7_3_split_goal_1 :=
forall (xs: (@list Z)) (ys: (@list Z)) (n: Z) (x1: Z) (y1: Z) (x2: Z) (y2: Z) (bound: Z) (buckets: (@list Z)) (radius: Z) (point: Z) (needed: Z) (answer: Z)  (PreH1 : (((@Zlength Z) (ys)) = n)) (PreH2 : (((@Zlength Z) (xs)) = n)) (PreH3 : (((@Zlength Z) (buckets)) = (bound + 1 ))) (PreH4 : ((Znth radius buckets 0) <= needed)) (PreH5 : ((radius + needed ) < answer)) (PreH6 : (radius >= 0)) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (0 <= bound)) (PreH10 : (bound <= 8000000)) (PreH11 : ((-1) <= radius)) (PreH12 : (radius <= bound)) (PreH13 : (point = n)) (PreH14 : (0 <= needed)) (PreH15 : (needed <= bound)) (PreH16 : (0 <= answer)) (PreH17 : (answer <= bound)) (PreH18 : (MissileInput xs ys x1 y1 x2 y2 n bound )) (PreH19 : forall (k : Z), (((0 <= k) /\ (k <= bound)) -> ((0 <= ((@Znth Z) (k) (buckets) (0))) /\ (((@Znth Z) (k) (buckets) (0)) <= bound)))) (PreH20 : (MissileBuckets xs ys x1 y1 x2 y2 n bound buckets )) (PreH21 : (MissileRemainingRadius xs ys x1 y1 x2 y2 radius needed )) (PreH22 : (MissilePartialOptimum xs ys x1 y1 x2 y2 (radius + 1 ) bound answer )),
  (MissilePartialOptimum xs ys x1 y1 x2 y2 ((radius - 1 ) + 1 ) bound (radius + needed ) )
.

Definition missile_interception_entail_wit_7_3_split_goal_2 :=
forall (xs: (@list Z)) (ys: (@list Z)) (n: Z) (x1: Z) (y1: Z) (x2: Z) (y2: Z) (bound: Z) (buckets: (@list Z)) (radius: Z) (point: Z) (needed: Z) (answer: Z)  (PreH1 : (((@Zlength Z) (ys)) = n)) (PreH2 : (((@Zlength Z) (xs)) = n)) (PreH3 : (((@Zlength Z) (buckets)) = (bound + 1 ))) (PreH4 : ((Znth radius buckets 0) <= needed)) (PreH5 : ((radius + needed ) < answer)) (PreH6 : (radius >= 0)) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (0 <= bound)) (PreH10 : (bound <= 8000000)) (PreH11 : ((-1) <= radius)) (PreH12 : (radius <= bound)) (PreH13 : (point = n)) (PreH14 : (0 <= needed)) (PreH15 : (needed <= bound)) (PreH16 : (0 <= answer)) (PreH17 : (answer <= bound)) (PreH18 : (MissileInput xs ys x1 y1 x2 y2 n bound )) (PreH19 : forall (k : Z), (((0 <= k) /\ (k <= bound)) -> ((0 <= ((@Znth Z) (k) (buckets) (0))) /\ (((@Znth Z) (k) (buckets) (0)) <= bound)))) (PreH20 : (MissileBuckets xs ys x1 y1 x2 y2 n bound buckets )) (PreH21 : (MissileRemainingRadius xs ys x1 y1 x2 y2 radius needed )) (PreH22 : (MissilePartialOptimum xs ys x1 y1 x2 y2 (radius + 1 ) bound answer )),
  (MissileRemainingRadius xs ys x1 y1 x2 y2 (radius - 1 ) needed )
.

Definition missile_interception_entail_wit_7_4 :=
(
forall (xs: (@list Z)) (ys: (@list Z)) (x: Z) (y: Z) (n: Z) (x1: Z) (y1: Z) (x2: Z) (y2: Z) (bound: Z) (bucket: Z) (buckets: (@list Z)) (radius: Z) (point: Z) (needed: Z) (answer: Z)  (PreH1 : ((Znth radius buckets 0) <= needed)) (PreH2 : ((radius + needed ) >= answer)) (PreH3 : (radius >= 0)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (0 <= bound)) (PreH7 : (bound <= 8000000)) (PreH8 : ((-1) <= radius)) (PreH9 : (radius <= bound)) (PreH10 : (point = n)) (PreH11 : (0 <= needed)) (PreH12 : (needed <= bound)) (PreH13 : (0 <= answer)) (PreH14 : (answer <= bound)) (PreH15 : (MissileInput xs ys x1 y1 x2 y2 n bound )) (PreH16 : forall (k : Z), (((0 <= k) /\ (k <= bound)) -> ((0 <= ((@Znth Z) (k) (buckets) (0))) /\ (((@Znth Z) (k) (buckets) (0)) <= bound)))) (PreH17 : (MissileBuckets xs ys x1 y1 x2 y2 n bound buckets )) (PreH18 : (MissileRemainingRadius xs ys x1 y1 x2 y2 radius needed )) (PreH19 : (MissilePartialOptimum xs ys x1 y1 x2 y2 (radius + 1 ) bound answer )),
  (IntArray.full bucket (bound + 1 ) buckets )
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "x1" ) )) # Int  |-> x1)
  **  ((( &( "y1" ) )) # Int  |-> y1)
  **  ((( &( "x2" ) )) # Int  |-> x2)
  **  ((( &( "y2" ) )) # Int  |-> y2)
  **  ((( &( "bound" ) )) # Int  |-> bound)
  **  ((( &( "bucket" ) )) # Ptr  |-> bucket)
  **  ((( &( "radius" ) )) # Int  |-> (radius - 1 ))
  **  ((( &( "point" ) )) # Int  |-> point)
  **  ((( &( "needed" ) )) # Int  |-> needed)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
|--
  EX (buckets_2: (@list Z))  (radius_2: Z)  (point_2: Z)  (needed_2: Z)  (answer_2: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= bound) ”
  &&  “ (bound <= 8000000) ”
  &&  “ ((-1) <= radius_2) ”
  &&  “ (radius_2 <= bound) ”
  &&  “ (point_2 = n) ”
  &&  “ (0 <= needed_2) ”
  &&  “ (needed_2 <= bound) ”
  &&  “ (0 <= answer_2) ”
  &&  “ (answer_2 <= bound) ”
  &&  “ (MissileInput xs ys x1 y1 x2 y2 n bound ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k <= bound)) -> ((0 <= ((@Znth Z) (k) (buckets_2) (0))) /\ (((@Znth Z) (k) (buckets_2) (0)) <= bound))) ”
  &&  “ (MissileBuckets xs ys x1 y1 x2 y2 n bound buckets_2 ) ”
  &&  “ (MissileRemainingRadius xs ys x1 y1 x2 y2 radius_2 needed_2 ) ”
  &&  “ (MissilePartialOptimum xs ys x1 y1 x2 y2 (radius_2 + 1 ) bound answer_2 ) ”
  &&  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "x1" ) )) # Int  |-> x1)
  **  ((( &( "y1" ) )) # Int  |-> y1)
  **  ((( &( "x2" ) )) # Int  |-> x2)
  **  ((( &( "y2" ) )) # Int  |-> y2)
  **  ((( &( "bound" ) )) # Int  |-> bound)
  **  ((( &( "bucket" ) )) # Ptr  |-> bucket)
  **  ((( &( "radius" ) )) # Int  |-> radius_2)
  **  ((( &( "point" ) )) # Int  |-> point_2)
  **  ((( &( "needed" ) )) # Int  |-> needed_2)
  **  ((( &( "answer" ) )) # Int  |-> answer_2)
  **  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.full bucket (bound + 1 ) buckets_2 )
) \/
(
forall (xs: (@list Z)) (ys: (@list Z)) (n: Z) (x1: Z) (y1: Z) (x2: Z) (y2: Z) (bound: Z) (buckets: (@list Z)) (radius: Z) (point: Z) (needed: Z) (answer: Z)  (PreH1 : (((@Zlength Z) (ys)) = n)) (PreH2 : (((@Zlength Z) (xs)) = n)) (PreH3 : (((@Zlength Z) (buckets)) = (bound + 1 ))) (PreH4 : ((Znth radius buckets 0) <= needed)) (PreH5 : ((radius + needed ) >= answer)) (PreH6 : (radius >= 0)) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (0 <= bound)) (PreH10 : (bound <= 8000000)) (PreH11 : ((-1) <= radius)) (PreH12 : (radius <= bound)) (PreH13 : (point = n)) (PreH14 : (0 <= needed)) (PreH15 : (needed <= bound)) (PreH16 : (0 <= answer)) (PreH17 : (answer <= bound)) (PreH18 : (MissileInput xs ys x1 y1 x2 y2 n bound )) (PreH19 : forall (k : Z), (((0 <= k) /\ (k <= bound)) -> ((0 <= ((@Znth Z) (k) (buckets) (0))) /\ (((@Znth Z) (k) (buckets) (0)) <= bound)))) (PreH20 : (MissileBuckets xs ys x1 y1 x2 y2 n bound buckets )) (PreH21 : (MissileRemainingRadius xs ys x1 y1 x2 y2 radius needed )) (PreH22 : (MissilePartialOptimum xs ys x1 y1 x2 y2 (radius + 1 ) bound answer )),
  TT && emp 
|--
  “ (MissilePartialOptimum xs ys x1 y1 x2 y2 ((radius - 1 ) + 1 ) bound answer ) ”
  &&  “ (MissileRemainingRadius xs ys x1 y1 x2 y2 (radius - 1 ) needed ) ”
  &&  emp
).

Definition missile_interception_entail_wit_7_4_split_goal_1 :=
forall (xs: (@list Z)) (ys: (@list Z)) (n: Z) (x1: Z) (y1: Z) (x2: Z) (y2: Z) (bound: Z) (buckets: (@list Z)) (radius: Z) (point: Z) (needed: Z) (answer: Z)  (PreH1 : (((@Zlength Z) (ys)) = n)) (PreH2 : (((@Zlength Z) (xs)) = n)) (PreH3 : (((@Zlength Z) (buckets)) = (bound + 1 ))) (PreH4 : ((Znth radius buckets 0) <= needed)) (PreH5 : ((radius + needed ) >= answer)) (PreH6 : (radius >= 0)) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (0 <= bound)) (PreH10 : (bound <= 8000000)) (PreH11 : ((-1) <= radius)) (PreH12 : (radius <= bound)) (PreH13 : (point = n)) (PreH14 : (0 <= needed)) (PreH15 : (needed <= bound)) (PreH16 : (0 <= answer)) (PreH17 : (answer <= bound)) (PreH18 : (MissileInput xs ys x1 y1 x2 y2 n bound )) (PreH19 : forall (k : Z), (((0 <= k) /\ (k <= bound)) -> ((0 <= ((@Znth Z) (k) (buckets) (0))) /\ (((@Znth Z) (k) (buckets) (0)) <= bound)))) (PreH20 : (MissileBuckets xs ys x1 y1 x2 y2 n bound buckets )) (PreH21 : (MissileRemainingRadius xs ys x1 y1 x2 y2 radius needed )) (PreH22 : (MissilePartialOptimum xs ys x1 y1 x2 y2 (radius + 1 ) bound answer )),
  (MissilePartialOptimum xs ys x1 y1 x2 y2 ((radius - 1 ) + 1 ) bound answer )
.

Definition missile_interception_entail_wit_7_4_split_goal_2 :=
forall (xs: (@list Z)) (ys: (@list Z)) (n: Z) (x1: Z) (y1: Z) (x2: Z) (y2: Z) (bound: Z) (buckets: (@list Z)) (radius: Z) (point: Z) (needed: Z) (answer: Z)  (PreH1 : (((@Zlength Z) (ys)) = n)) (PreH2 : (((@Zlength Z) (xs)) = n)) (PreH3 : (((@Zlength Z) (buckets)) = (bound + 1 ))) (PreH4 : ((Znth radius buckets 0) <= needed)) (PreH5 : ((radius + needed ) >= answer)) (PreH6 : (radius >= 0)) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (0 <= bound)) (PreH10 : (bound <= 8000000)) (PreH11 : ((-1) <= radius)) (PreH12 : (radius <= bound)) (PreH13 : (point = n)) (PreH14 : (0 <= needed)) (PreH15 : (needed <= bound)) (PreH16 : (0 <= answer)) (PreH17 : (answer <= bound)) (PreH18 : (MissileInput xs ys x1 y1 x2 y2 n bound )) (PreH19 : forall (k : Z), (((0 <= k) /\ (k <= bound)) -> ((0 <= ((@Znth Z) (k) (buckets) (0))) /\ (((@Znth Z) (k) (buckets) (0)) <= bound)))) (PreH20 : (MissileBuckets xs ys x1 y1 x2 y2 n bound buckets )) (PreH21 : (MissileRemainingRadius xs ys x1 y1 x2 y2 radius needed )) (PreH22 : (MissilePartialOptimum xs ys x1 y1 x2 y2 (radius + 1 ) bound answer )),
  (MissileRemainingRadius xs ys x1 y1 x2 y2 (radius - 1 ) needed )
.

Definition missile_interception_return_wit_1 :=
(
forall (xs: (@list Z)) (ys: (@list Z)) (x: Z) (y: Z) (n: Z) (x1: Z) (y1: Z) (x2: Z) (y2: Z) (bound: Z) (bucket: Z) (buckets: (@list Z)) (radius: Z) (point: Z) (needed: Z) (answer: Z)  (PreH1 : (radius < 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= bound)) (PreH5 : (bound <= 8000000)) (PreH6 : ((-1) <= radius)) (PreH7 : (radius <= bound)) (PreH8 : (point = n)) (PreH9 : (0 <= needed)) (PreH10 : (needed <= bound)) (PreH11 : (0 <= answer)) (PreH12 : (answer <= bound)) (PreH13 : (MissileInput xs ys x1 y1 x2 y2 n bound )) (PreH14 : forall (k : Z), (((0 <= k) /\ (k <= bound)) -> ((0 <= ((@Znth Z) (k) (buckets) (0))) /\ (((@Znth Z) (k) (buckets) (0)) <= bound)))) (PreH15 : (MissileBuckets xs ys x1 y1 x2 y2 n bound buckets )) (PreH16 : (MissileRemainingRadius xs ys x1 y1 x2 y2 radius needed )) (PreH17 : (MissilePartialOptimum xs ys x1 y1 x2 y2 (radius + 1 ) bound answer )),
  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.full bucket (bound + 1 ) buckets )
|--
  EX (buckets_2: (@list Z)) ,
  “ (MissileSpec xs ys x1 y1 x2 y2 answer ) ”
  &&  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.full bucket (bound + 1 ) buckets_2 )
) \/
(
forall (xs: (@list Z)) (ys: (@list Z)) (n: Z) (x1: Z) (y1: Z) (x2: Z) (y2: Z) (bound: Z) (buckets: (@list Z)) (radius: Z) (point: Z) (needed: Z) (answer: Z)  (PreH1 : (((@Zlength Z) (buckets)) = (bound + 1 ))) (PreH2 : (((@Zlength Z) (ys)) = n)) (PreH3 : (((@Zlength Z) (xs)) = n)) (PreH4 : (radius < 0)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (0 <= bound)) (PreH8 : (bound <= 8000000)) (PreH9 : ((-1) <= radius)) (PreH10 : (radius <= bound)) (PreH11 : (point = n)) (PreH12 : (0 <= needed)) (PreH13 : (needed <= bound)) (PreH14 : (0 <= answer)) (PreH15 : (answer <= bound)) (PreH16 : (MissileInput xs ys x1 y1 x2 y2 n bound )) (PreH17 : forall (k : Z), (((0 <= k) /\ (k <= bound)) -> ((0 <= ((@Znth Z) (k) (buckets) (0))) /\ (((@Znth Z) (k) (buckets) (0)) <= bound)))) (PreH18 : (MissileBuckets xs ys x1 y1 x2 y2 n bound buckets )) (PreH19 : (MissileRemainingRadius xs ys x1 y1 x2 y2 radius needed )) (PreH20 : (MissilePartialOptimum xs ys x1 y1 x2 y2 (radius + 1 ) bound answer )),
  TT && emp 
|--
  “ (MissileSpec xs ys x1 y1 x2 y2 answer ) ”
  &&  emp
).

Definition missile_interception_return_wit_1_split_goal_1 :=
forall (xs: (@list Z)) (ys: (@list Z)) (n: Z) (x1: Z) (y1: Z) (x2: Z) (y2: Z) (bound: Z) (buckets: (@list Z)) (radius: Z) (point: Z) (needed: Z) (answer: Z)  (PreH1 : (((@Zlength Z) (buckets)) = (bound + 1 ))) (PreH2 : (((@Zlength Z) (ys)) = n)) (PreH3 : (((@Zlength Z) (xs)) = n)) (PreH4 : (radius < 0)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (0 <= bound)) (PreH8 : (bound <= 8000000)) (PreH9 : ((-1) <= radius)) (PreH10 : (radius <= bound)) (PreH11 : (point = n)) (PreH12 : (0 <= needed)) (PreH13 : (needed <= bound)) (PreH14 : (0 <= answer)) (PreH15 : (answer <= bound)) (PreH16 : (MissileInput xs ys x1 y1 x2 y2 n bound )) (PreH17 : forall (k : Z), (((0 <= k) /\ (k <= bound)) -> ((0 <= ((@Znth Z) (k) (buckets) (0))) /\ (((@Znth Z) (k) (buckets) (0)) <= bound)))) (PreH18 : (MissileBuckets xs ys x1 y1 x2 y2 n bound buckets )) (PreH19 : (MissileRemainingRadius xs ys x1 y1 x2 y2 radius needed )) (PreH20 : (MissilePartialOptimum xs ys x1 y1 x2 y2 (radius + 1 ) bound answer )),
  (MissileSpec xs ys x1 y1 x2 y2 answer )
.

Definition missile_interception_partial_solve_wit_1 :=
forall (xs: (@list Z)) (ys: (@list Z)) (x: Z) (y: Z) (n: Z) (x1: Z) (y1: Z) (x2: Z) (y2: Z) (bound: Z) (bucket: Z) (zeroes: (@list Z)) (radius: Z)  (PreH1 : (radius <= bound)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= bound)) (PreH5 : (bound <= 8000000)) (PreH6 : ((-1000) <= x1)) (PreH7 : (x1 <= 1000)) (PreH8 : ((-1000) <= y1)) (PreH9 : (y1 <= 1000)) (PreH10 : ((-1000) <= x2)) (PreH11 : (x2 <= 1000)) (PreH12 : ((-1000) <= y2)) (PreH13 : (y2 <= 1000)) (PreH14 : (0 <= radius)) (PreH15 : (radius <= (bound + 1 ))) (PreH16 : (MissileInput xs ys x1 y1 x2 y2 n bound )) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < radius)) -> (((@Znth Z) (k) (zeroes) (0)) = 0))),
  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.seg bucket 0 radius zeroes )
  **  (IntArray.undef_seg bucket radius (bound + 1 ) )
|--
  “ (radius <= bound) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= bound) ”
  &&  “ (bound <= 8000000) ”
  &&  “ ((-1000) <= x1) ”
  &&  “ (x1 <= 1000) ”
  &&  “ ((-1000) <= y1) ”
  &&  “ (y1 <= 1000) ”
  &&  “ ((-1000) <= x2) ”
  &&  “ (x2 <= 1000) ”
  &&  “ ((-1000) <= y2) ”
  &&  “ (y2 <= 1000) ”
  &&  “ (0 <= radius) ”
  &&  “ (radius <= (bound + 1 )) ”
  &&  “ (MissileInput xs ys x1 y1 x2 y2 n bound ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < radius)) -> (((@Znth Z) (k) (zeroes) (0)) = 0)) ”
  &&  (((bucket + (radius * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg bucket (radius + 1 ) (bound + 1 ) )
  **  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.seg bucket 0 radius zeroes )
.

Definition missile_interception_partial_solve_wit_2 :=
forall (xs: (@list Z)) (ys: (@list Z)) (x: Z) (y: Z) (n: Z) (x1: Z) (y1: Z) (x2: Z) (y2: Z) (bound: Z) (bucket: Z) (buckets: (@list Z)) (point: Z) (radius: Z)  (PreH1 : (point < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= bound)) (PreH5 : (bound <= 8000000)) (PreH6 : ((-1000) <= x1)) (PreH7 : (x1 <= 1000)) (PreH8 : ((-1000) <= y1)) (PreH9 : (y1 <= 1000)) (PreH10 : ((-1000) <= x2)) (PreH11 : (x2 <= 1000)) (PreH12 : ((-1000) <= y2)) (PreH13 : (y2 <= 1000)) (PreH14 : (0 <= point)) (PreH15 : (point <= n)) (PreH16 : (radius = (bound + 1 ))) (PreH17 : (MissileInput xs ys x1 y1 x2 y2 n bound )) (PreH18 : forall (k : Z), (((0 <= k) /\ (k <= bound)) -> ((0 <= ((@Znth Z) (k) (buckets) (0))) /\ (((@Znth Z) (k) (buckets) (0)) <= bound)))) (PreH19 : (MissileBuckets xs ys x1 y1 x2 y2 point bound buckets )),
  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.full bucket (bound + 1 ) buckets )
|--
  “ (point < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= bound) ”
  &&  “ (bound <= 8000000) ”
  &&  “ ((-1000) <= x1) ”
  &&  “ (x1 <= 1000) ”
  &&  “ ((-1000) <= y1) ”
  &&  “ (y1 <= 1000) ”
  &&  “ ((-1000) <= x2) ”
  &&  “ (x2 <= 1000) ”
  &&  “ ((-1000) <= y2) ”
  &&  “ (y2 <= 1000) ”
  &&  “ (0 <= point) ”
  &&  “ (point <= n) ”
  &&  “ (radius = (bound + 1 )) ”
  &&  “ (MissileInput xs ys x1 y1 x2 y2 n bound ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k <= bound)) -> ((0 <= ((@Znth Z) (k) (buckets) (0))) /\ (((@Znth Z) (k) (buckets) (0)) <= bound))) ”
  &&  “ (MissileBuckets xs ys x1 y1 x2 y2 point bound buckets ) ”
  &&  (((x + (point * sizeof(INT)))) # Int  |-> (Znth point xs 0))
  **  (IntArray.missing_i x point 0 n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.full bucket (bound + 1 ) buckets )
.

Definition missile_interception_partial_solve_wit_3 :=
forall (xs: (@list Z)) (ys: (@list Z)) (x: Z) (y: Z) (n: Z) (x1: Z) (y1: Z) (x2: Z) (y2: Z) (bound: Z) (bucket: Z) (buckets: (@list Z)) (point: Z) (radius: Z)  (PreH1 : (point < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= bound)) (PreH5 : (bound <= 8000000)) (PreH6 : ((-1000) <= x1)) (PreH7 : (x1 <= 1000)) (PreH8 : ((-1000) <= y1)) (PreH9 : (y1 <= 1000)) (PreH10 : ((-1000) <= x2)) (PreH11 : (x2 <= 1000)) (PreH12 : ((-1000) <= y2)) (PreH13 : (y2 <= 1000)) (PreH14 : (0 <= point)) (PreH15 : (point <= n)) (PreH16 : (radius = (bound + 1 ))) (PreH17 : (MissileInput xs ys x1 y1 x2 y2 n bound )) (PreH18 : forall (k : Z), (((0 <= k) /\ (k <= bound)) -> ((0 <= ((@Znth Z) (k) (buckets) (0))) /\ (((@Znth Z) (k) (buckets) (0)) <= bound)))) (PreH19 : (MissileBuckets xs ys x1 y1 x2 y2 point bound buckets )),
  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.full bucket (bound + 1 ) buckets )
|--
  “ (point < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= bound) ”
  &&  “ (bound <= 8000000) ”
  &&  “ ((-1000) <= x1) ”
  &&  “ (x1 <= 1000) ”
  &&  “ ((-1000) <= y1) ”
  &&  “ (y1 <= 1000) ”
  &&  “ ((-1000) <= x2) ”
  &&  “ (x2 <= 1000) ”
  &&  “ ((-1000) <= y2) ”
  &&  “ (y2 <= 1000) ”
  &&  “ (0 <= point) ”
  &&  “ (point <= n) ”
  &&  “ (radius = (bound + 1 )) ”
  &&  “ (MissileInput xs ys x1 y1 x2 y2 n bound ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k <= bound)) -> ((0 <= ((@Znth Z) (k) (buckets) (0))) /\ (((@Znth Z) (k) (buckets) (0)) <= bound))) ”
  &&  “ (MissileBuckets xs ys x1 y1 x2 y2 point bound buckets ) ”
  &&  (((y + (point * sizeof(INT)))) # Int  |-> (Znth point ys 0))
  **  (IntArray.missing_i y point 0 n ys )
  **  (IntArray.full x n xs )
  **  (IntArray.full bucket (bound + 1 ) buckets )
.

Definition missile_interception_partial_solve_wit_4_pure :=
(
forall (xs: (@list Z)) (ys: (@list Z)) (x: Z) (y: Z) (n: Z) (x1: Z) (y1: Z) (x2: Z) (y2: Z) (bound: Z) (bucket: Z) (buckets: (@list Z)) (point: Z) (radius: Z)  (PreH1 : (point < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= bound)) (PreH5 : (bound <= 8000000)) (PreH6 : ((-1000) <= x1)) (PreH7 : (x1 <= 1000)) (PreH8 : ((-1000) <= y1)) (PreH9 : (y1 <= 1000)) (PreH10 : ((-1000) <= x2)) (PreH11 : (x2 <= 1000)) (PreH12 : ((-1000) <= y2)) (PreH13 : (y2 <= 1000)) (PreH14 : (0 <= point)) (PreH15 : (point <= n)) (PreH16 : (radius = (bound + 1 ))) (PreH17 : (MissileInput xs ys x1 y1 x2 y2 n bound )) (PreH18 : forall (k : Z), (((0 <= k) /\ (k <= bound)) -> ((0 <= ((@Znth Z) (k) (buckets) (0))) /\ (((@Znth Z) (k) (buckets) (0)) <= bound)))) (PreH19 : (MissileBuckets xs ys x1 y1 x2 y2 point bound buckets )),
  (IntArray.full y n ys )
  **  (IntArray.full x n xs )
  **  ((( &( "first" ) )) # Int  |->_)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "x1" ) )) # Int  |-> x1)
  **  ((( &( "y1" ) )) # Int  |-> y1)
  **  ((( &( "x2" ) )) # Int  |-> x2)
  **  ((( &( "y2" ) )) # Int  |-> y2)
  **  ((( &( "bound" ) )) # Int  |-> bound)
  **  ((( &( "bucket" ) )) # Ptr  |-> bucket)
  **  ((( &( "point" ) )) # Int  |-> point)
  **  ((( &( "radius" ) )) # Int  |-> radius)
  **  (IntArray.full bucket (bound + 1 ) buckets )
|--
  “ ((Znth point ys 0) <= 1000) ”
  &&  “ ((-1000) <= (Znth point ys 0)) ”
  &&  “ ((Znth point xs 0) <= 1000) ”
  &&  “ ((-1000) <= (Znth point xs 0)) ”
) \/
(
forall (xs: (@list Z)) (ys: (@list Z)) (x: Z) (y: Z) (n: Z) (x1: Z) (y1: Z) (x2: Z) (y2: Z) (bound: Z) (bucket: Z) (buckets: (@list Z)) (point: Z) (radius: Z)  (PreH1 : (radius <= INT_MAX)) (PreH2 : (point <= INT_MAX)) (PreH3 : (bound <= INT_MAX)) (PreH4 : (y2 <= INT_MAX)) (PreH5 : (x2 <= INT_MAX)) (PreH6 : (y1 <= INT_MAX)) (PreH7 : (x1 <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (radius >= INT_MIN)) (PreH10 : (point >= INT_MIN)) (PreH11 : (bound >= INT_MIN)) (PreH12 : (y2 >= INT_MIN)) (PreH13 : (x2 >= INT_MIN)) (PreH14 : (y1 >= INT_MIN)) (PreH15 : (x1 >= INT_MIN)) (PreH16 : (n >= INT_MIN)) (PreH17 : (point < n)) (PreH18 : (1 <= n)) (PreH19 : (n <= 100000)) (PreH20 : (0 <= bound)) (PreH21 : (bound <= 8000000)) (PreH22 : ((-1000) <= x1)) (PreH23 : (x1 <= 1000)) (PreH24 : ((-1000) <= y1)) (PreH25 : (y1 <= 1000)) (PreH26 : ((-1000) <= x2)) (PreH27 : (x2 <= 1000)) (PreH28 : ((-1000) <= y2)) (PreH29 : (y2 <= 1000)) (PreH30 : (0 <= point)) (PreH31 : (point <= n)) (PreH32 : (radius = (bound + 1 ))) (PreH33 : (MissileInput xs ys x1 y1 x2 y2 n bound )) (PreH34 : forall (k : Z), (((0 <= k) /\ (k <= bound)) -> ((0 <= ((@Znth Z) (k) (buckets) (0))) /\ (((@Znth Z) (k) (buckets) (0)) <= bound)))) (PreH35 : (MissileBuckets xs ys x1 y1 x2 y2 point bound buckets )),
  (IntArray.full y n ys )
  **  (IntArray.full x n xs )
  **  ((( &( "first" ) )) # Int  |->_)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "x1" ) )) # Int  |-> x1)
  **  ((( &( "y1" ) )) # Int  |-> y1)
  **  ((( &( "x2" ) )) # Int  |-> x2)
  **  ((( &( "y2" ) )) # Int  |-> y2)
  **  ((( &( "bound" ) )) # Int  |-> bound)
  **  ((( &( "bucket" ) )) # Ptr  |-> bucket)
  **  ((( &( "point" ) )) # Int  |-> point)
  **  ((( &( "radius" ) )) # Int  |-> radius)
  **  (IntArray.full bucket (bound + 1 ) buckets )
|--
  “ ((-1000) <= (Znth point xs 0)) ”
  &&  “ ((Znth point xs 0) <= 1000) ”
  &&  “ ((-1000) <= (Znth point ys 0)) ”
  &&  “ ((Znth point ys 0) <= 1000) ”
).

Definition missile_interception_partial_solve_wit_4_pure_split_goal_1 :=
forall (xs: (@list Z)) (ys: (@list Z)) (x: Z) (y: Z) (n: Z) (x1: Z) (y1: Z) (x2: Z) (y2: Z) (bound: Z) (bucket: Z) (buckets: (@list Z)) (point: Z) (radius: Z)  (PreH1 : (radius <= INT_MAX)) (PreH2 : (point <= INT_MAX)) (PreH3 : (bound <= INT_MAX)) (PreH4 : (y2 <= INT_MAX)) (PreH5 : (x2 <= INT_MAX)) (PreH6 : (y1 <= INT_MAX)) (PreH7 : (x1 <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (radius >= INT_MIN)) (PreH10 : (point >= INT_MIN)) (PreH11 : (bound >= INT_MIN)) (PreH12 : (y2 >= INT_MIN)) (PreH13 : (x2 >= INT_MIN)) (PreH14 : (y1 >= INT_MIN)) (PreH15 : (x1 >= INT_MIN)) (PreH16 : (n >= INT_MIN)) (PreH17 : (point < n)) (PreH18 : (1 <= n)) (PreH19 : (n <= 100000)) (PreH20 : (0 <= bound)) (PreH21 : (bound <= 8000000)) (PreH22 : ((-1000) <= x1)) (PreH23 : (x1 <= 1000)) (PreH24 : ((-1000) <= y1)) (PreH25 : (y1 <= 1000)) (PreH26 : ((-1000) <= x2)) (PreH27 : (x2 <= 1000)) (PreH28 : ((-1000) <= y2)) (PreH29 : (y2 <= 1000)) (PreH30 : (0 <= point)) (PreH31 : (point <= n)) (PreH32 : (radius = (bound + 1 ))) (PreH33 : (MissileInput xs ys x1 y1 x2 y2 n bound )) (PreH34 : forall (k : Z), (((0 <= k) /\ (k <= bound)) -> ((0 <= ((@Znth Z) (k) (buckets) (0))) /\ (((@Znth Z) (k) (buckets) (0)) <= bound)))) (PreH35 : (MissileBuckets xs ys x1 y1 x2 y2 point bound buckets )),
  (IntArray.full y n ys )
  **  (IntArray.full x n xs )
  **  ((( &( "first" ) )) # Int  |->_)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "x1" ) )) # Int  |-> x1)
  **  ((( &( "y1" ) )) # Int  |-> y1)
  **  ((( &( "x2" ) )) # Int  |-> x2)
  **  ((( &( "y2" ) )) # Int  |-> y2)
  **  ((( &( "bound" ) )) # Int  |-> bound)
  **  ((( &( "bucket" ) )) # Ptr  |-> bucket)
  **  ((( &( "point" ) )) # Int  |-> point)
  **  ((( &( "radius" ) )) # Int  |-> radius)
  **  (IntArray.full bucket (bound + 1 ) buckets )
|--
  “ ((-1000) <= (Znth point xs 0)) ”
.

Definition missile_interception_partial_solve_wit_4_pure_split_goal_2 :=
forall (xs: (@list Z)) (ys: (@list Z)) (x: Z) (y: Z) (n: Z) (x1: Z) (y1: Z) (x2: Z) (y2: Z) (bound: Z) (bucket: Z) (buckets: (@list Z)) (point: Z) (radius: Z)  (PreH1 : (radius <= INT_MAX)) (PreH2 : (point <= INT_MAX)) (PreH3 : (bound <= INT_MAX)) (PreH4 : (y2 <= INT_MAX)) (PreH5 : (x2 <= INT_MAX)) (PreH6 : (y1 <= INT_MAX)) (PreH7 : (x1 <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (radius >= INT_MIN)) (PreH10 : (point >= INT_MIN)) (PreH11 : (bound >= INT_MIN)) (PreH12 : (y2 >= INT_MIN)) (PreH13 : (x2 >= INT_MIN)) (PreH14 : (y1 >= INT_MIN)) (PreH15 : (x1 >= INT_MIN)) (PreH16 : (n >= INT_MIN)) (PreH17 : (point < n)) (PreH18 : (1 <= n)) (PreH19 : (n <= 100000)) (PreH20 : (0 <= bound)) (PreH21 : (bound <= 8000000)) (PreH22 : ((-1000) <= x1)) (PreH23 : (x1 <= 1000)) (PreH24 : ((-1000) <= y1)) (PreH25 : (y1 <= 1000)) (PreH26 : ((-1000) <= x2)) (PreH27 : (x2 <= 1000)) (PreH28 : ((-1000) <= y2)) (PreH29 : (y2 <= 1000)) (PreH30 : (0 <= point)) (PreH31 : (point <= n)) (PreH32 : (radius = (bound + 1 ))) (PreH33 : (MissileInput xs ys x1 y1 x2 y2 n bound )) (PreH34 : forall (k : Z), (((0 <= k) /\ (k <= bound)) -> ((0 <= ((@Znth Z) (k) (buckets) (0))) /\ (((@Znth Z) (k) (buckets) (0)) <= bound)))) (PreH35 : (MissileBuckets xs ys x1 y1 x2 y2 point bound buckets )),
  (IntArray.full y n ys )
  **  (IntArray.full x n xs )
  **  ((( &( "first" ) )) # Int  |->_)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "x1" ) )) # Int  |-> x1)
  **  ((( &( "y1" ) )) # Int  |-> y1)
  **  ((( &( "x2" ) )) # Int  |-> x2)
  **  ((( &( "y2" ) )) # Int  |-> y2)
  **  ((( &( "bound" ) )) # Int  |-> bound)
  **  ((( &( "bucket" ) )) # Ptr  |-> bucket)
  **  ((( &( "point" ) )) # Int  |-> point)
  **  ((( &( "radius" ) )) # Int  |-> radius)
  **  (IntArray.full bucket (bound + 1 ) buckets )
|--
  “ ((Znth point xs 0) <= 1000) ”
.

Definition missile_interception_partial_solve_wit_4_pure_split_goal_3 :=
forall (xs: (@list Z)) (ys: (@list Z)) (x: Z) (y: Z) (n: Z) (x1: Z) (y1: Z) (x2: Z) (y2: Z) (bound: Z) (bucket: Z) (buckets: (@list Z)) (point: Z) (radius: Z)  (PreH1 : (radius <= INT_MAX)) (PreH2 : (point <= INT_MAX)) (PreH3 : (bound <= INT_MAX)) (PreH4 : (y2 <= INT_MAX)) (PreH5 : (x2 <= INT_MAX)) (PreH6 : (y1 <= INT_MAX)) (PreH7 : (x1 <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (radius >= INT_MIN)) (PreH10 : (point >= INT_MIN)) (PreH11 : (bound >= INT_MIN)) (PreH12 : (y2 >= INT_MIN)) (PreH13 : (x2 >= INT_MIN)) (PreH14 : (y1 >= INT_MIN)) (PreH15 : (x1 >= INT_MIN)) (PreH16 : (n >= INT_MIN)) (PreH17 : (point < n)) (PreH18 : (1 <= n)) (PreH19 : (n <= 100000)) (PreH20 : (0 <= bound)) (PreH21 : (bound <= 8000000)) (PreH22 : ((-1000) <= x1)) (PreH23 : (x1 <= 1000)) (PreH24 : ((-1000) <= y1)) (PreH25 : (y1 <= 1000)) (PreH26 : ((-1000) <= x2)) (PreH27 : (x2 <= 1000)) (PreH28 : ((-1000) <= y2)) (PreH29 : (y2 <= 1000)) (PreH30 : (0 <= point)) (PreH31 : (point <= n)) (PreH32 : (radius = (bound + 1 ))) (PreH33 : (MissileInput xs ys x1 y1 x2 y2 n bound )) (PreH34 : forall (k : Z), (((0 <= k) /\ (k <= bound)) -> ((0 <= ((@Znth Z) (k) (buckets) (0))) /\ (((@Znth Z) (k) (buckets) (0)) <= bound)))) (PreH35 : (MissileBuckets xs ys x1 y1 x2 y2 point bound buckets )),
  (IntArray.full y n ys )
  **  (IntArray.full x n xs )
  **  ((( &( "first" ) )) # Int  |->_)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "x1" ) )) # Int  |-> x1)
  **  ((( &( "y1" ) )) # Int  |-> y1)
  **  ((( &( "x2" ) )) # Int  |-> x2)
  **  ((( &( "y2" ) )) # Int  |-> y2)
  **  ((( &( "bound" ) )) # Int  |-> bound)
  **  ((( &( "bucket" ) )) # Ptr  |-> bucket)
  **  ((( &( "point" ) )) # Int  |-> point)
  **  ((( &( "radius" ) )) # Int  |-> radius)
  **  (IntArray.full bucket (bound + 1 ) buckets )
|--
  “ ((-1000) <= (Znth point ys 0)) ”
.

Definition missile_interception_partial_solve_wit_4_pure_split_goal_4 :=
forall (xs: (@list Z)) (ys: (@list Z)) (x: Z) (y: Z) (n: Z) (x1: Z) (y1: Z) (x2: Z) (y2: Z) (bound: Z) (bucket: Z) (buckets: (@list Z)) (point: Z) (radius: Z)  (PreH1 : (radius <= INT_MAX)) (PreH2 : (point <= INT_MAX)) (PreH3 : (bound <= INT_MAX)) (PreH4 : (y2 <= INT_MAX)) (PreH5 : (x2 <= INT_MAX)) (PreH6 : (y1 <= INT_MAX)) (PreH7 : (x1 <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (radius >= INT_MIN)) (PreH10 : (point >= INT_MIN)) (PreH11 : (bound >= INT_MIN)) (PreH12 : (y2 >= INT_MIN)) (PreH13 : (x2 >= INT_MIN)) (PreH14 : (y1 >= INT_MIN)) (PreH15 : (x1 >= INT_MIN)) (PreH16 : (n >= INT_MIN)) (PreH17 : (point < n)) (PreH18 : (1 <= n)) (PreH19 : (n <= 100000)) (PreH20 : (0 <= bound)) (PreH21 : (bound <= 8000000)) (PreH22 : ((-1000) <= x1)) (PreH23 : (x1 <= 1000)) (PreH24 : ((-1000) <= y1)) (PreH25 : (y1 <= 1000)) (PreH26 : ((-1000) <= x2)) (PreH27 : (x2 <= 1000)) (PreH28 : ((-1000) <= y2)) (PreH29 : (y2 <= 1000)) (PreH30 : (0 <= point)) (PreH31 : (point <= n)) (PreH32 : (radius = (bound + 1 ))) (PreH33 : (MissileInput xs ys x1 y1 x2 y2 n bound )) (PreH34 : forall (k : Z), (((0 <= k) /\ (k <= bound)) -> ((0 <= ((@Znth Z) (k) (buckets) (0))) /\ (((@Znth Z) (k) (buckets) (0)) <= bound)))) (PreH35 : (MissileBuckets xs ys x1 y1 x2 y2 point bound buckets )),
  (IntArray.full y n ys )
  **  (IntArray.full x n xs )
  **  ((( &( "first" ) )) # Int  |->_)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "x1" ) )) # Int  |-> x1)
  **  ((( &( "y1" ) )) # Int  |-> y1)
  **  ((( &( "x2" ) )) # Int  |-> x2)
  **  ((( &( "y2" ) )) # Int  |-> y2)
  **  ((( &( "bound" ) )) # Int  |-> bound)
  **  ((( &( "bucket" ) )) # Ptr  |-> bucket)
  **  ((( &( "point" ) )) # Int  |-> point)
  **  ((( &( "radius" ) )) # Int  |-> radius)
  **  (IntArray.full bucket (bound + 1 ) buckets )
|--
  “ ((Znth point ys 0) <= 1000) ”
.

Definition missile_interception_partial_solve_wit_4_aux :=
forall (xs: (@list Z)) (ys: (@list Z)) (x: Z) (y: Z) (n: Z) (x1: Z) (y1: Z) (x2: Z) (y2: Z) (bound: Z) (bucket: Z) (buckets: (@list Z)) (point: Z) (radius: Z)  (PreH1 : (point < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= bound)) (PreH5 : (bound <= 8000000)) (PreH6 : ((-1000) <= x1)) (PreH7 : (x1 <= 1000)) (PreH8 : ((-1000) <= y1)) (PreH9 : (y1 <= 1000)) (PreH10 : ((-1000) <= x2)) (PreH11 : (x2 <= 1000)) (PreH12 : ((-1000) <= y2)) (PreH13 : (y2 <= 1000)) (PreH14 : (0 <= point)) (PreH15 : (point <= n)) (PreH16 : (radius = (bound + 1 ))) (PreH17 : (MissileInput xs ys x1 y1 x2 y2 n bound )) (PreH18 : forall (k : Z), (((0 <= k) /\ (k <= bound)) -> ((0 <= ((@Znth Z) (k) (buckets) (0))) /\ (((@Znth Z) (k) (buckets) (0)) <= bound)))) (PreH19 : (MissileBuckets xs ys x1 y1 x2 y2 point bound buckets )),
  (IntArray.full y n ys )
  **  (IntArray.full x n xs )
  **  (IntArray.full bucket (bound + 1 ) buckets )
|--
  “ ((-1000) <= (Znth point xs 0)) ”
  &&  “ ((Znth point xs 0) <= 1000) ”
  &&  “ ((-1000) <= (Znth point ys 0)) ”
  &&  “ ((Znth point ys 0) <= 1000) ”
  &&  “ ((-1000) <= x1) ”
  &&  “ (x1 <= 1000) ”
  &&  “ ((-1000) <= y1) ”
  &&  “ (y1 <= 1000) ”
  &&  “ (point < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= bound) ”
  &&  “ (bound <= 8000000) ”
  &&  “ ((-1000) <= x1) ”
  &&  “ (x1 <= 1000) ”
  &&  “ ((-1000) <= y1) ”
  &&  “ (y1 <= 1000) ”
  &&  “ ((-1000) <= x2) ”
  &&  “ (x2 <= 1000) ”
  &&  “ ((-1000) <= y2) ”
  &&  “ (y2 <= 1000) ”
  &&  “ (0 <= point) ”
  &&  “ (point <= n) ”
  &&  “ (radius = (bound + 1 )) ”
  &&  “ (MissileInput xs ys x1 y1 x2 y2 n bound ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k <= bound)) -> ((0 <= ((@Znth Z) (k) (buckets) (0))) /\ (((@Znth Z) (k) (buckets) (0)) <= bound))) ”
  &&  “ (MissileBuckets xs ys x1 y1 x2 y2 point bound buckets ) ”
  &&  (IntArray.full y n ys )
  **  (IntArray.full x n xs )
  **  (IntArray.full bucket (bound + 1 ) buckets )
.

Definition missile_interception_partial_solve_wit_4 := missile_interception_partial_solve_wit_4_pure -> missile_interception_partial_solve_wit_4_aux.

Definition missile_interception_partial_solve_wit_5 :=
forall (xs: (@list Z)) (ys: (@list Z)) (x: Z) (y: Z) (n: Z) (x1: Z) (y1: Z) (x2: Z) (y2: Z) (bound: Z) (bucket: Z) (buckets: (@list Z)) (point: Z) (radius: Z) (retval: Z)  (PreH1 : (retval = (SquaredDistance ((Znth point xs 0)) ((Znth point ys 0)) (x1) (y1)))) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 8000000)) (PreH4 : (point < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (0 <= bound)) (PreH8 : (bound <= 8000000)) (PreH9 : ((-1000) <= x1)) (PreH10 : (x1 <= 1000)) (PreH11 : ((-1000) <= y1)) (PreH12 : (y1 <= 1000)) (PreH13 : ((-1000) <= x2)) (PreH14 : (x2 <= 1000)) (PreH15 : ((-1000) <= y2)) (PreH16 : (y2 <= 1000)) (PreH17 : (0 <= point)) (PreH18 : (point <= n)) (PreH19 : (radius = (bound + 1 ))) (PreH20 : (MissileInput xs ys x1 y1 x2 y2 n bound )) (PreH21 : forall (k : Z), (((0 <= k) /\ (k <= bound)) -> ((0 <= ((@Znth Z) (k) (buckets) (0))) /\ (((@Znth Z) (k) (buckets) (0)) <= bound)))) (PreH22 : (MissileBuckets xs ys x1 y1 x2 y2 point bound buckets )),
  (IntArray.full y n ys )
  **  (IntArray.full x n xs )
  **  (IntArray.full bucket (bound + 1 ) buckets )
|--
  “ (retval = (SquaredDistance ((Znth point xs 0)) ((Znth point ys 0)) (x1) (y1))) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= 8000000) ”
  &&  “ (point < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= bound) ”
  &&  “ (bound <= 8000000) ”
  &&  “ ((-1000) <= x1) ”
  &&  “ (x1 <= 1000) ”
  &&  “ ((-1000) <= y1) ”
  &&  “ (y1 <= 1000) ”
  &&  “ ((-1000) <= x2) ”
  &&  “ (x2 <= 1000) ”
  &&  “ ((-1000) <= y2) ”
  &&  “ (y2 <= 1000) ”
  &&  “ (0 <= point) ”
  &&  “ (point <= n) ”
  &&  “ (radius = (bound + 1 )) ”
  &&  “ (MissileInput xs ys x1 y1 x2 y2 n bound ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k <= bound)) -> ((0 <= ((@Znth Z) (k) (buckets) (0))) /\ (((@Znth Z) (k) (buckets) (0)) <= bound))) ”
  &&  “ (MissileBuckets xs ys x1 y1 x2 y2 point bound buckets ) ”
  &&  (((x + (point * sizeof(INT)))) # Int  |-> (Znth point xs 0))
  **  (IntArray.missing_i x point 0 n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.full bucket (bound + 1 ) buckets )
.

Definition missile_interception_partial_solve_wit_6 :=
forall (xs: (@list Z)) (ys: (@list Z)) (x: Z) (y: Z) (n: Z) (x1: Z) (y1: Z) (x2: Z) (y2: Z) (bound: Z) (bucket: Z) (buckets: (@list Z)) (point: Z) (radius: Z) (retval: Z)  (PreH1 : (retval = (SquaredDistance ((Znth point xs 0)) ((Znth point ys 0)) (x1) (y1)))) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 8000000)) (PreH4 : (point < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (0 <= bound)) (PreH8 : (bound <= 8000000)) (PreH9 : ((-1000) <= x1)) (PreH10 : (x1 <= 1000)) (PreH11 : ((-1000) <= y1)) (PreH12 : (y1 <= 1000)) (PreH13 : ((-1000) <= x2)) (PreH14 : (x2 <= 1000)) (PreH15 : ((-1000) <= y2)) (PreH16 : (y2 <= 1000)) (PreH17 : (0 <= point)) (PreH18 : (point <= n)) (PreH19 : (radius = (bound + 1 ))) (PreH20 : (MissileInput xs ys x1 y1 x2 y2 n bound )) (PreH21 : forall (k : Z), (((0 <= k) /\ (k <= bound)) -> ((0 <= ((@Znth Z) (k) (buckets) (0))) /\ (((@Znth Z) (k) (buckets) (0)) <= bound)))) (PreH22 : (MissileBuckets xs ys x1 y1 x2 y2 point bound buckets )),
  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.full bucket (bound + 1 ) buckets )
|--
  “ (retval = (SquaredDistance ((Znth point xs 0)) ((Znth point ys 0)) (x1) (y1))) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= 8000000) ”
  &&  “ (point < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= bound) ”
  &&  “ (bound <= 8000000) ”
  &&  “ ((-1000) <= x1) ”
  &&  “ (x1 <= 1000) ”
  &&  “ ((-1000) <= y1) ”
  &&  “ (y1 <= 1000) ”
  &&  “ ((-1000) <= x2) ”
  &&  “ (x2 <= 1000) ”
  &&  “ ((-1000) <= y2) ”
  &&  “ (y2 <= 1000) ”
  &&  “ (0 <= point) ”
  &&  “ (point <= n) ”
  &&  “ (radius = (bound + 1 )) ”
  &&  “ (MissileInput xs ys x1 y1 x2 y2 n bound ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k <= bound)) -> ((0 <= ((@Znth Z) (k) (buckets) (0))) /\ (((@Znth Z) (k) (buckets) (0)) <= bound))) ”
  &&  “ (MissileBuckets xs ys x1 y1 x2 y2 point bound buckets ) ”
  &&  (((y + (point * sizeof(INT)))) # Int  |-> (Znth point ys 0))
  **  (IntArray.missing_i y point 0 n ys )
  **  (IntArray.full x n xs )
  **  (IntArray.full bucket (bound + 1 ) buckets )
.

Definition missile_interception_partial_solve_wit_7_pure :=
(
forall (xs: (@list Z)) (ys: (@list Z)) (x: Z) (y: Z) (n: Z) (x1: Z) (y1: Z) (x2: Z) (y2: Z) (bound: Z) (bucket: Z) (buckets: (@list Z)) (point: Z) (radius: Z) (retval: Z)  (PreH1 : (retval = (SquaredDistance ((Znth point xs 0)) ((Znth point ys 0)) (x1) (y1)))) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 8000000)) (PreH4 : (point < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (0 <= bound)) (PreH8 : (bound <= 8000000)) (PreH9 : ((-1000) <= x1)) (PreH10 : (x1 <= 1000)) (PreH11 : ((-1000) <= y1)) (PreH12 : (y1 <= 1000)) (PreH13 : ((-1000) <= x2)) (PreH14 : (x2 <= 1000)) (PreH15 : ((-1000) <= y2)) (PreH16 : (y2 <= 1000)) (PreH17 : (0 <= point)) (PreH18 : (point <= n)) (PreH19 : (radius = (bound + 1 ))) (PreH20 : (MissileInput xs ys x1 y1 x2 y2 n bound )) (PreH21 : forall (k : Z), (((0 <= k) /\ (k <= bound)) -> ((0 <= ((@Znth Z) (k) (buckets) (0))) /\ (((@Znth Z) (k) (buckets) (0)) <= bound)))) (PreH22 : (MissileBuckets xs ys x1 y1 x2 y2 point bound buckets )),
  (IntArray.full y n ys )
  **  (IntArray.full x n xs )
  **  ((( &( "second" ) )) # Int  |->_)
  **  ((( &( "first" ) )) # Int  |-> retval)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "x1" ) )) # Int  |-> x1)
  **  ((( &( "y1" ) )) # Int  |-> y1)
  **  ((( &( "x2" ) )) # Int  |-> x2)
  **  ((( &( "y2" ) )) # Int  |-> y2)
  **  ((( &( "bound" ) )) # Int  |-> bound)
  **  ((( &( "bucket" ) )) # Ptr  |-> bucket)
  **  ((( &( "point" ) )) # Int  |-> point)
  **  ((( &( "radius" ) )) # Int  |-> radius)
  **  (IntArray.full bucket (bound + 1 ) buckets )
|--
  “ ((Znth point ys 0) <= 1000) ”
  &&  “ ((-1000) <= (Znth point ys 0)) ”
  &&  “ ((Znth point xs 0) <= 1000) ”
  &&  “ ((-1000) <= (Znth point xs 0)) ”
) \/
(
forall (xs: (@list Z)) (ys: (@list Z)) (x: Z) (y: Z) (n: Z) (x1: Z) (y1: Z) (x2: Z) (y2: Z) (bound: Z) (bucket: Z) (buckets: (@list Z)) (point: Z) (radius: Z) (retval: Z)  (PreH1 : (radius <= INT_MAX)) (PreH2 : (point <= INT_MAX)) (PreH3 : (bound <= INT_MAX)) (PreH4 : (y2 <= INT_MAX)) (PreH5 : (x2 <= INT_MAX)) (PreH6 : (y1 <= INT_MAX)) (PreH7 : (x1 <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (retval <= INT_MAX)) (PreH10 : (radius >= INT_MIN)) (PreH11 : (point >= INT_MIN)) (PreH12 : (bound >= INT_MIN)) (PreH13 : (y2 >= INT_MIN)) (PreH14 : (x2 >= INT_MIN)) (PreH15 : (y1 >= INT_MIN)) (PreH16 : (x1 >= INT_MIN)) (PreH17 : (n >= INT_MIN)) (PreH18 : (retval >= INT_MIN)) (PreH19 : (retval = (SquaredDistance ((Znth point xs 0)) ((Znth point ys 0)) (x1) (y1)))) (PreH20 : (0 <= retval)) (PreH21 : (retval <= 8000000)) (PreH22 : (point < n)) (PreH23 : (1 <= n)) (PreH24 : (n <= 100000)) (PreH25 : (0 <= bound)) (PreH26 : (bound <= 8000000)) (PreH27 : ((-1000) <= x1)) (PreH28 : (x1 <= 1000)) (PreH29 : ((-1000) <= y1)) (PreH30 : (y1 <= 1000)) (PreH31 : ((-1000) <= x2)) (PreH32 : (x2 <= 1000)) (PreH33 : ((-1000) <= y2)) (PreH34 : (y2 <= 1000)) (PreH35 : (0 <= point)) (PreH36 : (point <= n)) (PreH37 : (radius = (bound + 1 ))) (PreH38 : (MissileInput xs ys x1 y1 x2 y2 n bound )) (PreH39 : forall (k : Z), (((0 <= k) /\ (k <= bound)) -> ((0 <= ((@Znth Z) (k) (buckets) (0))) /\ (((@Znth Z) (k) (buckets) (0)) <= bound)))) (PreH40 : (MissileBuckets xs ys x1 y1 x2 y2 point bound buckets )),
  (IntArray.full y n ys )
  **  (IntArray.full x n xs )
  **  ((( &( "second" ) )) # Int  |->_)
  **  ((( &( "first" ) )) # Int  |-> retval)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "x1" ) )) # Int  |-> x1)
  **  ((( &( "y1" ) )) # Int  |-> y1)
  **  ((( &( "x2" ) )) # Int  |-> x2)
  **  ((( &( "y2" ) )) # Int  |-> y2)
  **  ((( &( "bound" ) )) # Int  |-> bound)
  **  ((( &( "bucket" ) )) # Ptr  |-> bucket)
  **  ((( &( "point" ) )) # Int  |-> point)
  **  ((( &( "radius" ) )) # Int  |-> radius)
  **  (IntArray.full bucket (bound + 1 ) buckets )
|--
  “ ((-1000) <= (Znth point xs 0)) ”
  &&  “ ((Znth point xs 0) <= 1000) ”
  &&  “ ((-1000) <= (Znth point ys 0)) ”
  &&  “ ((Znth point ys 0) <= 1000) ”
).

Definition missile_interception_partial_solve_wit_7_pure_split_goal_1 :=
forall (xs: (@list Z)) (ys: (@list Z)) (x: Z) (y: Z) (n: Z) (x1: Z) (y1: Z) (x2: Z) (y2: Z) (bound: Z) (bucket: Z) (buckets: (@list Z)) (point: Z) (radius: Z) (retval: Z)  (PreH1 : (radius <= INT_MAX)) (PreH2 : (point <= INT_MAX)) (PreH3 : (bound <= INT_MAX)) (PreH4 : (y2 <= INT_MAX)) (PreH5 : (x2 <= INT_MAX)) (PreH6 : (y1 <= INT_MAX)) (PreH7 : (x1 <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (retval <= INT_MAX)) (PreH10 : (radius >= INT_MIN)) (PreH11 : (point >= INT_MIN)) (PreH12 : (bound >= INT_MIN)) (PreH13 : (y2 >= INT_MIN)) (PreH14 : (x2 >= INT_MIN)) (PreH15 : (y1 >= INT_MIN)) (PreH16 : (x1 >= INT_MIN)) (PreH17 : (n >= INT_MIN)) (PreH18 : (retval >= INT_MIN)) (PreH19 : (retval = (SquaredDistance ((Znth point xs 0)) ((Znth point ys 0)) (x1) (y1)))) (PreH20 : (0 <= retval)) (PreH21 : (retval <= 8000000)) (PreH22 : (point < n)) (PreH23 : (1 <= n)) (PreH24 : (n <= 100000)) (PreH25 : (0 <= bound)) (PreH26 : (bound <= 8000000)) (PreH27 : ((-1000) <= x1)) (PreH28 : (x1 <= 1000)) (PreH29 : ((-1000) <= y1)) (PreH30 : (y1 <= 1000)) (PreH31 : ((-1000) <= x2)) (PreH32 : (x2 <= 1000)) (PreH33 : ((-1000) <= y2)) (PreH34 : (y2 <= 1000)) (PreH35 : (0 <= point)) (PreH36 : (point <= n)) (PreH37 : (radius = (bound + 1 ))) (PreH38 : (MissileInput xs ys x1 y1 x2 y2 n bound )) (PreH39 : forall (k : Z), (((0 <= k) /\ (k <= bound)) -> ((0 <= ((@Znth Z) (k) (buckets) (0))) /\ (((@Znth Z) (k) (buckets) (0)) <= bound)))) (PreH40 : (MissileBuckets xs ys x1 y1 x2 y2 point bound buckets )),
  (IntArray.full y n ys )
  **  (IntArray.full x n xs )
  **  ((( &( "second" ) )) # Int  |->_)
  **  ((( &( "first" ) )) # Int  |-> retval)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "x1" ) )) # Int  |-> x1)
  **  ((( &( "y1" ) )) # Int  |-> y1)
  **  ((( &( "x2" ) )) # Int  |-> x2)
  **  ((( &( "y2" ) )) # Int  |-> y2)
  **  ((( &( "bound" ) )) # Int  |-> bound)
  **  ((( &( "bucket" ) )) # Ptr  |-> bucket)
  **  ((( &( "point" ) )) # Int  |-> point)
  **  ((( &( "radius" ) )) # Int  |-> radius)
  **  (IntArray.full bucket (bound + 1 ) buckets )
|--
  “ ((-1000) <= (Znth point xs 0)) ”
.

Definition missile_interception_partial_solve_wit_7_pure_split_goal_2 :=
forall (xs: (@list Z)) (ys: (@list Z)) (x: Z) (y: Z) (n: Z) (x1: Z) (y1: Z) (x2: Z) (y2: Z) (bound: Z) (bucket: Z) (buckets: (@list Z)) (point: Z) (radius: Z) (retval: Z)  (PreH1 : (radius <= INT_MAX)) (PreH2 : (point <= INT_MAX)) (PreH3 : (bound <= INT_MAX)) (PreH4 : (y2 <= INT_MAX)) (PreH5 : (x2 <= INT_MAX)) (PreH6 : (y1 <= INT_MAX)) (PreH7 : (x1 <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (retval <= INT_MAX)) (PreH10 : (radius >= INT_MIN)) (PreH11 : (point >= INT_MIN)) (PreH12 : (bound >= INT_MIN)) (PreH13 : (y2 >= INT_MIN)) (PreH14 : (x2 >= INT_MIN)) (PreH15 : (y1 >= INT_MIN)) (PreH16 : (x1 >= INT_MIN)) (PreH17 : (n >= INT_MIN)) (PreH18 : (retval >= INT_MIN)) (PreH19 : (retval = (SquaredDistance ((Znth point xs 0)) ((Znth point ys 0)) (x1) (y1)))) (PreH20 : (0 <= retval)) (PreH21 : (retval <= 8000000)) (PreH22 : (point < n)) (PreH23 : (1 <= n)) (PreH24 : (n <= 100000)) (PreH25 : (0 <= bound)) (PreH26 : (bound <= 8000000)) (PreH27 : ((-1000) <= x1)) (PreH28 : (x1 <= 1000)) (PreH29 : ((-1000) <= y1)) (PreH30 : (y1 <= 1000)) (PreH31 : ((-1000) <= x2)) (PreH32 : (x2 <= 1000)) (PreH33 : ((-1000) <= y2)) (PreH34 : (y2 <= 1000)) (PreH35 : (0 <= point)) (PreH36 : (point <= n)) (PreH37 : (radius = (bound + 1 ))) (PreH38 : (MissileInput xs ys x1 y1 x2 y2 n bound )) (PreH39 : forall (k : Z), (((0 <= k) /\ (k <= bound)) -> ((0 <= ((@Znth Z) (k) (buckets) (0))) /\ (((@Znth Z) (k) (buckets) (0)) <= bound)))) (PreH40 : (MissileBuckets xs ys x1 y1 x2 y2 point bound buckets )),
  (IntArray.full y n ys )
  **  (IntArray.full x n xs )
  **  ((( &( "second" ) )) # Int  |->_)
  **  ((( &( "first" ) )) # Int  |-> retval)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "x1" ) )) # Int  |-> x1)
  **  ((( &( "y1" ) )) # Int  |-> y1)
  **  ((( &( "x2" ) )) # Int  |-> x2)
  **  ((( &( "y2" ) )) # Int  |-> y2)
  **  ((( &( "bound" ) )) # Int  |-> bound)
  **  ((( &( "bucket" ) )) # Ptr  |-> bucket)
  **  ((( &( "point" ) )) # Int  |-> point)
  **  ((( &( "radius" ) )) # Int  |-> radius)
  **  (IntArray.full bucket (bound + 1 ) buckets )
|--
  “ ((Znth point xs 0) <= 1000) ”
.

Definition missile_interception_partial_solve_wit_7_pure_split_goal_3 :=
forall (xs: (@list Z)) (ys: (@list Z)) (x: Z) (y: Z) (n: Z) (x1: Z) (y1: Z) (x2: Z) (y2: Z) (bound: Z) (bucket: Z) (buckets: (@list Z)) (point: Z) (radius: Z) (retval: Z)  (PreH1 : (radius <= INT_MAX)) (PreH2 : (point <= INT_MAX)) (PreH3 : (bound <= INT_MAX)) (PreH4 : (y2 <= INT_MAX)) (PreH5 : (x2 <= INT_MAX)) (PreH6 : (y1 <= INT_MAX)) (PreH7 : (x1 <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (retval <= INT_MAX)) (PreH10 : (radius >= INT_MIN)) (PreH11 : (point >= INT_MIN)) (PreH12 : (bound >= INT_MIN)) (PreH13 : (y2 >= INT_MIN)) (PreH14 : (x2 >= INT_MIN)) (PreH15 : (y1 >= INT_MIN)) (PreH16 : (x1 >= INT_MIN)) (PreH17 : (n >= INT_MIN)) (PreH18 : (retval >= INT_MIN)) (PreH19 : (retval = (SquaredDistance ((Znth point xs 0)) ((Znth point ys 0)) (x1) (y1)))) (PreH20 : (0 <= retval)) (PreH21 : (retval <= 8000000)) (PreH22 : (point < n)) (PreH23 : (1 <= n)) (PreH24 : (n <= 100000)) (PreH25 : (0 <= bound)) (PreH26 : (bound <= 8000000)) (PreH27 : ((-1000) <= x1)) (PreH28 : (x1 <= 1000)) (PreH29 : ((-1000) <= y1)) (PreH30 : (y1 <= 1000)) (PreH31 : ((-1000) <= x2)) (PreH32 : (x2 <= 1000)) (PreH33 : ((-1000) <= y2)) (PreH34 : (y2 <= 1000)) (PreH35 : (0 <= point)) (PreH36 : (point <= n)) (PreH37 : (radius = (bound + 1 ))) (PreH38 : (MissileInput xs ys x1 y1 x2 y2 n bound )) (PreH39 : forall (k : Z), (((0 <= k) /\ (k <= bound)) -> ((0 <= ((@Znth Z) (k) (buckets) (0))) /\ (((@Znth Z) (k) (buckets) (0)) <= bound)))) (PreH40 : (MissileBuckets xs ys x1 y1 x2 y2 point bound buckets )),
  (IntArray.full y n ys )
  **  (IntArray.full x n xs )
  **  ((( &( "second" ) )) # Int  |->_)
  **  ((( &( "first" ) )) # Int  |-> retval)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "x1" ) )) # Int  |-> x1)
  **  ((( &( "y1" ) )) # Int  |-> y1)
  **  ((( &( "x2" ) )) # Int  |-> x2)
  **  ((( &( "y2" ) )) # Int  |-> y2)
  **  ((( &( "bound" ) )) # Int  |-> bound)
  **  ((( &( "bucket" ) )) # Ptr  |-> bucket)
  **  ((( &( "point" ) )) # Int  |-> point)
  **  ((( &( "radius" ) )) # Int  |-> radius)
  **  (IntArray.full bucket (bound + 1 ) buckets )
|--
  “ ((-1000) <= (Znth point ys 0)) ”
.

Definition missile_interception_partial_solve_wit_7_pure_split_goal_4 :=
forall (xs: (@list Z)) (ys: (@list Z)) (x: Z) (y: Z) (n: Z) (x1: Z) (y1: Z) (x2: Z) (y2: Z) (bound: Z) (bucket: Z) (buckets: (@list Z)) (point: Z) (radius: Z) (retval: Z)  (PreH1 : (radius <= INT_MAX)) (PreH2 : (point <= INT_MAX)) (PreH3 : (bound <= INT_MAX)) (PreH4 : (y2 <= INT_MAX)) (PreH5 : (x2 <= INT_MAX)) (PreH6 : (y1 <= INT_MAX)) (PreH7 : (x1 <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (retval <= INT_MAX)) (PreH10 : (radius >= INT_MIN)) (PreH11 : (point >= INT_MIN)) (PreH12 : (bound >= INT_MIN)) (PreH13 : (y2 >= INT_MIN)) (PreH14 : (x2 >= INT_MIN)) (PreH15 : (y1 >= INT_MIN)) (PreH16 : (x1 >= INT_MIN)) (PreH17 : (n >= INT_MIN)) (PreH18 : (retval >= INT_MIN)) (PreH19 : (retval = (SquaredDistance ((Znth point xs 0)) ((Znth point ys 0)) (x1) (y1)))) (PreH20 : (0 <= retval)) (PreH21 : (retval <= 8000000)) (PreH22 : (point < n)) (PreH23 : (1 <= n)) (PreH24 : (n <= 100000)) (PreH25 : (0 <= bound)) (PreH26 : (bound <= 8000000)) (PreH27 : ((-1000) <= x1)) (PreH28 : (x1 <= 1000)) (PreH29 : ((-1000) <= y1)) (PreH30 : (y1 <= 1000)) (PreH31 : ((-1000) <= x2)) (PreH32 : (x2 <= 1000)) (PreH33 : ((-1000) <= y2)) (PreH34 : (y2 <= 1000)) (PreH35 : (0 <= point)) (PreH36 : (point <= n)) (PreH37 : (radius = (bound + 1 ))) (PreH38 : (MissileInput xs ys x1 y1 x2 y2 n bound )) (PreH39 : forall (k : Z), (((0 <= k) /\ (k <= bound)) -> ((0 <= ((@Znth Z) (k) (buckets) (0))) /\ (((@Znth Z) (k) (buckets) (0)) <= bound)))) (PreH40 : (MissileBuckets xs ys x1 y1 x2 y2 point bound buckets )),
  (IntArray.full y n ys )
  **  (IntArray.full x n xs )
  **  ((( &( "second" ) )) # Int  |->_)
  **  ((( &( "first" ) )) # Int  |-> retval)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "x1" ) )) # Int  |-> x1)
  **  ((( &( "y1" ) )) # Int  |-> y1)
  **  ((( &( "x2" ) )) # Int  |-> x2)
  **  ((( &( "y2" ) )) # Int  |-> y2)
  **  ((( &( "bound" ) )) # Int  |-> bound)
  **  ((( &( "bucket" ) )) # Ptr  |-> bucket)
  **  ((( &( "point" ) )) # Int  |-> point)
  **  ((( &( "radius" ) )) # Int  |-> radius)
  **  (IntArray.full bucket (bound + 1 ) buckets )
|--
  “ ((Znth point ys 0) <= 1000) ”
.

Definition missile_interception_partial_solve_wit_7_aux :=
forall (xs: (@list Z)) (ys: (@list Z)) (x: Z) (y: Z) (n: Z) (x1: Z) (y1: Z) (x2: Z) (y2: Z) (bound: Z) (bucket: Z) (buckets: (@list Z)) (point: Z) (radius: Z) (retval: Z)  (PreH1 : (retval = (SquaredDistance ((Znth point xs 0)) ((Znth point ys 0)) (x1) (y1)))) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 8000000)) (PreH4 : (point < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (0 <= bound)) (PreH8 : (bound <= 8000000)) (PreH9 : ((-1000) <= x1)) (PreH10 : (x1 <= 1000)) (PreH11 : ((-1000) <= y1)) (PreH12 : (y1 <= 1000)) (PreH13 : ((-1000) <= x2)) (PreH14 : (x2 <= 1000)) (PreH15 : ((-1000) <= y2)) (PreH16 : (y2 <= 1000)) (PreH17 : (0 <= point)) (PreH18 : (point <= n)) (PreH19 : (radius = (bound + 1 ))) (PreH20 : (MissileInput xs ys x1 y1 x2 y2 n bound )) (PreH21 : forall (k : Z), (((0 <= k) /\ (k <= bound)) -> ((0 <= ((@Znth Z) (k) (buckets) (0))) /\ (((@Znth Z) (k) (buckets) (0)) <= bound)))) (PreH22 : (MissileBuckets xs ys x1 y1 x2 y2 point bound buckets )),
  (IntArray.full y n ys )
  **  (IntArray.full x n xs )
  **  (IntArray.full bucket (bound + 1 ) buckets )
|--
  “ ((-1000) <= (Znth point xs 0)) ”
  &&  “ ((Znth point xs 0) <= 1000) ”
  &&  “ ((-1000) <= (Znth point ys 0)) ”
  &&  “ ((Znth point ys 0) <= 1000) ”
  &&  “ ((-1000) <= x2) ”
  &&  “ (x2 <= 1000) ”
  &&  “ ((-1000) <= y2) ”
  &&  “ (y2 <= 1000) ”
  &&  “ (retval = (SquaredDistance ((Znth point xs 0)) ((Znth point ys 0)) (x1) (y1))) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= 8000000) ”
  &&  “ (point < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= bound) ”
  &&  “ (bound <= 8000000) ”
  &&  “ ((-1000) <= x1) ”
  &&  “ (x1 <= 1000) ”
  &&  “ ((-1000) <= y1) ”
  &&  “ (y1 <= 1000) ”
  &&  “ ((-1000) <= x2) ”
  &&  “ (x2 <= 1000) ”
  &&  “ ((-1000) <= y2) ”
  &&  “ (y2 <= 1000) ”
  &&  “ (0 <= point) ”
  &&  “ (point <= n) ”
  &&  “ (radius = (bound + 1 )) ”
  &&  “ (MissileInput xs ys x1 y1 x2 y2 n bound ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k <= bound)) -> ((0 <= ((@Znth Z) (k) (buckets) (0))) /\ (((@Znth Z) (k) (buckets) (0)) <= bound))) ”
  &&  “ (MissileBuckets xs ys x1 y1 x2 y2 point bound buckets ) ”
  &&  (IntArray.full y n ys )
  **  (IntArray.full x n xs )
  **  (IntArray.full bucket (bound + 1 ) buckets )
.

Definition missile_interception_partial_solve_wit_7 := missile_interception_partial_solve_wit_7_pure -> missile_interception_partial_solve_wit_7_aux.

Definition missile_interception_partial_solve_wit_8 :=
forall (xs: (@list Z)) (ys: (@list Z)) (x: Z) (y: Z) (n: Z) (x1: Z) (y1: Z) (x2: Z) (y2: Z) (bound: Z) (bucket: Z) (buckets: (@list Z)) (point: Z) (radius: Z) (first: Z) (second: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (0 <= bound)) (PreH4 : (bound <= 8000000)) (PreH5 : ((-1000) <= x1)) (PreH6 : (x1 <= 1000)) (PreH7 : ((-1000) <= y1)) (PreH8 : (y1 <= 1000)) (PreH9 : ((-1000) <= x2)) (PreH10 : (x2 <= 1000)) (PreH11 : ((-1000) <= y2)) (PreH12 : (y2 <= 1000)) (PreH13 : (0 <= point)) (PreH14 : (point < n)) (PreH15 : (radius = (bound + 1 ))) (PreH16 : (first = (SquaredDistance (((@Znth Z) (point) (xs) (0))) (((@Znth Z) (point) (ys) (0))) (x1) (y1)))) (PreH17 : (second = (SquaredDistance (((@Znth Z) (point) (xs) (0))) (((@Znth Z) (point) (ys) (0))) (x2) (y2)))) (PreH18 : (0 <= first)) (PreH19 : (first <= bound)) (PreH20 : (0 <= second)) (PreH21 : (second <= bound)) (PreH22 : (MissileInput xs ys x1 y1 x2 y2 n bound )) (PreH23 : forall (k : Z), (((0 <= k) /\ (k <= bound)) -> ((0 <= ((@Znth Z) (k) (buckets) (0))) /\ (((@Znth Z) (k) (buckets) (0)) <= bound)))) (PreH24 : (MissileBuckets xs ys x1 y1 x2 y2 point bound buckets )),
  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.full bucket (bound + 1 ) buckets )
|--
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= bound) ”
  &&  “ (bound <= 8000000) ”
  &&  “ ((-1000) <= x1) ”
  &&  “ (x1 <= 1000) ”
  &&  “ ((-1000) <= y1) ”
  &&  “ (y1 <= 1000) ”
  &&  “ ((-1000) <= x2) ”
  &&  “ (x2 <= 1000) ”
  &&  “ ((-1000) <= y2) ”
  &&  “ (y2 <= 1000) ”
  &&  “ (0 <= point) ”
  &&  “ (point < n) ”
  &&  “ (radius = (bound + 1 )) ”
  &&  “ (first = (SquaredDistance (((@Znth Z) (point) (xs) (0))) (((@Znth Z) (point) (ys) (0))) (x1) (y1))) ”
  &&  “ (second = (SquaredDistance (((@Znth Z) (point) (xs) (0))) (((@Znth Z) (point) (ys) (0))) (x2) (y2))) ”
  &&  “ (0 <= first) ”
  &&  “ (first <= bound) ”
  &&  “ (0 <= second) ”
  &&  “ (second <= bound) ”
  &&  “ (MissileInput xs ys x1 y1 x2 y2 n bound ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k <= bound)) -> ((0 <= ((@Znth Z) (k) (buckets) (0))) /\ (((@Znth Z) (k) (buckets) (0)) <= bound))) ”
  &&  “ (MissileBuckets xs ys x1 y1 x2 y2 point bound buckets ) ”
  &&  (((bucket + (first * sizeof(INT)))) # Int  |-> (Znth first buckets 0))
  **  (IntArray.missing_i bucket first 0 (bound + 1 ) buckets )
  **  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
.

Definition missile_interception_partial_solve_wit_9 :=
forall (xs: (@list Z)) (ys: (@list Z)) (x: Z) (y: Z) (n: Z) (x1: Z) (y1: Z) (x2: Z) (y2: Z) (bound: Z) (bucket: Z) (buckets: (@list Z)) (point: Z) (radius: Z) (first: Z) (second: Z)  (PreH1 : (second > (Znth first buckets 0))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= bound)) (PreH5 : (bound <= 8000000)) (PreH6 : ((-1000) <= x1)) (PreH7 : (x1 <= 1000)) (PreH8 : ((-1000) <= y1)) (PreH9 : (y1 <= 1000)) (PreH10 : ((-1000) <= x2)) (PreH11 : (x2 <= 1000)) (PreH12 : ((-1000) <= y2)) (PreH13 : (y2 <= 1000)) (PreH14 : (0 <= point)) (PreH15 : (point < n)) (PreH16 : (radius = (bound + 1 ))) (PreH17 : (first = (SquaredDistance (((@Znth Z) (point) (xs) (0))) (((@Znth Z) (point) (ys) (0))) (x1) (y1)))) (PreH18 : (second = (SquaredDistance (((@Znth Z) (point) (xs) (0))) (((@Znth Z) (point) (ys) (0))) (x2) (y2)))) (PreH19 : (0 <= first)) (PreH20 : (first <= bound)) (PreH21 : (0 <= second)) (PreH22 : (second <= bound)) (PreH23 : (MissileInput xs ys x1 y1 x2 y2 n bound )) (PreH24 : forall (k : Z), (((0 <= k) /\ (k <= bound)) -> ((0 <= ((@Znth Z) (k) (buckets) (0))) /\ (((@Znth Z) (k) (buckets) (0)) <= bound)))) (PreH25 : (MissileBuckets xs ys x1 y1 x2 y2 point bound buckets )),
  (IntArray.full bucket (bound + 1 ) buckets )
  **  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
|--
  “ (second > (Znth first buckets 0)) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= bound) ”
  &&  “ (bound <= 8000000) ”
  &&  “ ((-1000) <= x1) ”
  &&  “ (x1 <= 1000) ”
  &&  “ ((-1000) <= y1) ”
  &&  “ (y1 <= 1000) ”
  &&  “ ((-1000) <= x2) ”
  &&  “ (x2 <= 1000) ”
  &&  “ ((-1000) <= y2) ”
  &&  “ (y2 <= 1000) ”
  &&  “ (0 <= point) ”
  &&  “ (point < n) ”
  &&  “ (radius = (bound + 1 )) ”
  &&  “ (first = (SquaredDistance (((@Znth Z) (point) (xs) (0))) (((@Znth Z) (point) (ys) (0))) (x1) (y1))) ”
  &&  “ (second = (SquaredDistance (((@Znth Z) (point) (xs) (0))) (((@Znth Z) (point) (ys) (0))) (x2) (y2))) ”
  &&  “ (0 <= first) ”
  &&  “ (first <= bound) ”
  &&  “ (0 <= second) ”
  &&  “ (second <= bound) ”
  &&  “ (MissileInput xs ys x1 y1 x2 y2 n bound ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k <= bound)) -> ((0 <= ((@Znth Z) (k) (buckets) (0))) /\ (((@Znth Z) (k) (buckets) (0)) <= bound))) ”
  &&  “ (MissileBuckets xs ys x1 y1 x2 y2 point bound buckets ) ”
  &&  (((bucket + (first * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i bucket first 0 (bound + 1 ) buckets )
  **  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
.

Definition missile_interception_partial_solve_wit_10 :=
forall (xs: (@list Z)) (ys: (@list Z)) (x: Z) (y: Z) (n: Z) (x1: Z) (y1: Z) (x2: Z) (y2: Z) (bound: Z) (bucket: Z) (buckets: (@list Z)) (radius: Z) (point: Z) (needed: Z) (answer: Z)  (PreH1 : ((radius + needed ) < answer)) (PreH2 : (radius >= 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= bound)) (PreH6 : (bound <= 8000000)) (PreH7 : ((-1) <= radius)) (PreH8 : (radius <= bound)) (PreH9 : (point = n)) (PreH10 : (0 <= needed)) (PreH11 : (needed <= bound)) (PreH12 : (0 <= answer)) (PreH13 : (answer <= bound)) (PreH14 : (MissileInput xs ys x1 y1 x2 y2 n bound )) (PreH15 : forall (k : Z), (((0 <= k) /\ (k <= bound)) -> ((0 <= ((@Znth Z) (k) (buckets) (0))) /\ (((@Znth Z) (k) (buckets) (0)) <= bound)))) (PreH16 : (MissileBuckets xs ys x1 y1 x2 y2 n bound buckets )) (PreH17 : (MissileRemainingRadius xs ys x1 y1 x2 y2 radius needed )) (PreH18 : (MissilePartialOptimum xs ys x1 y1 x2 y2 (radius + 1 ) bound answer )),
  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.full bucket (bound + 1 ) buckets )
|--
  “ ((radius + needed ) < answer) ”
  &&  “ (radius >= 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= bound) ”
  &&  “ (bound <= 8000000) ”
  &&  “ ((-1) <= radius) ”
  &&  “ (radius <= bound) ”
  &&  “ (point = n) ”
  &&  “ (0 <= needed) ”
  &&  “ (needed <= bound) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= bound) ”
  &&  “ (MissileInput xs ys x1 y1 x2 y2 n bound ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k <= bound)) -> ((0 <= ((@Znth Z) (k) (buckets) (0))) /\ (((@Znth Z) (k) (buckets) (0)) <= bound))) ”
  &&  “ (MissileBuckets xs ys x1 y1 x2 y2 n bound buckets ) ”
  &&  “ (MissileRemainingRadius xs ys x1 y1 x2 y2 radius needed ) ”
  &&  “ (MissilePartialOptimum xs ys x1 y1 x2 y2 (radius + 1 ) bound answer ) ”
  &&  (((bucket + (radius * sizeof(INT)))) # Int  |-> (Znth radius buckets 0))
  **  (IntArray.missing_i bucket radius 0 (bound + 1 ) buckets )
  **  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
.

Definition missile_interception_partial_solve_wit_11 :=
forall (xs: (@list Z)) (ys: (@list Z)) (x: Z) (y: Z) (n: Z) (x1: Z) (y1: Z) (x2: Z) (y2: Z) (bound: Z) (bucket: Z) (buckets: (@list Z)) (radius: Z) (point: Z) (needed: Z) (answer: Z)  (PreH1 : ((radius + needed ) >= answer)) (PreH2 : (radius >= 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= bound)) (PreH6 : (bound <= 8000000)) (PreH7 : ((-1) <= radius)) (PreH8 : (radius <= bound)) (PreH9 : (point = n)) (PreH10 : (0 <= needed)) (PreH11 : (needed <= bound)) (PreH12 : (0 <= answer)) (PreH13 : (answer <= bound)) (PreH14 : (MissileInput xs ys x1 y1 x2 y2 n bound )) (PreH15 : forall (k : Z), (((0 <= k) /\ (k <= bound)) -> ((0 <= ((@Znth Z) (k) (buckets) (0))) /\ (((@Znth Z) (k) (buckets) (0)) <= bound)))) (PreH16 : (MissileBuckets xs ys x1 y1 x2 y2 n bound buckets )) (PreH17 : (MissileRemainingRadius xs ys x1 y1 x2 y2 radius needed )) (PreH18 : (MissilePartialOptimum xs ys x1 y1 x2 y2 (radius + 1 ) bound answer )),
  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.full bucket (bound + 1 ) buckets )
|--
  “ ((radius + needed ) >= answer) ”
  &&  “ (radius >= 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= bound) ”
  &&  “ (bound <= 8000000) ”
  &&  “ ((-1) <= radius) ”
  &&  “ (radius <= bound) ”
  &&  “ (point = n) ”
  &&  “ (0 <= needed) ”
  &&  “ (needed <= bound) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= bound) ”
  &&  “ (MissileInput xs ys x1 y1 x2 y2 n bound ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k <= bound)) -> ((0 <= ((@Znth Z) (k) (buckets) (0))) /\ (((@Znth Z) (k) (buckets) (0)) <= bound))) ”
  &&  “ (MissileBuckets xs ys x1 y1 x2 y2 n bound buckets ) ”
  &&  “ (MissileRemainingRadius xs ys x1 y1 x2 y2 radius needed ) ”
  &&  “ (MissilePartialOptimum xs ys x1 y1 x2 y2 (radius + 1 ) bound answer ) ”
  &&  (((bucket + (radius * sizeof(INT)))) # Int  |-> (Znth radius buckets 0))
  **  (IntArray.missing_i bucket radius 0 (bound + 1 ) buckets )
  **  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
.

Definition missile_interception_partial_solve_wit_12 :=
forall (xs: (@list Z)) (ys: (@list Z)) (x: Z) (y: Z) (n: Z) (x1: Z) (y1: Z) (x2: Z) (y2: Z) (bound: Z) (bucket: Z) (buckets: (@list Z)) (radius: Z) (point: Z) (needed: Z) (answer: Z)  (PreH1 : ((Znth radius buckets 0) > needed)) (PreH2 : ((radius + needed ) < answer)) (PreH3 : (radius >= 0)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (0 <= bound)) (PreH7 : (bound <= 8000000)) (PreH8 : ((-1) <= radius)) (PreH9 : (radius <= bound)) (PreH10 : (point = n)) (PreH11 : (0 <= needed)) (PreH12 : (needed <= bound)) (PreH13 : (0 <= answer)) (PreH14 : (answer <= bound)) (PreH15 : (MissileInput xs ys x1 y1 x2 y2 n bound )) (PreH16 : forall (k : Z), (((0 <= k) /\ (k <= bound)) -> ((0 <= ((@Znth Z) (k) (buckets) (0))) /\ (((@Znth Z) (k) (buckets) (0)) <= bound)))) (PreH17 : (MissileBuckets xs ys x1 y1 x2 y2 n bound buckets )) (PreH18 : (MissileRemainingRadius xs ys x1 y1 x2 y2 radius needed )) (PreH19 : (MissilePartialOptimum xs ys x1 y1 x2 y2 (radius + 1 ) bound answer )),
  (IntArray.full bucket (bound + 1 ) buckets )
  **  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
|--
  “ ((Znth radius buckets 0) > needed) ”
  &&  “ ((radius + needed ) < answer) ”
  &&  “ (radius >= 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= bound) ”
  &&  “ (bound <= 8000000) ”
  &&  “ ((-1) <= radius) ”
  &&  “ (radius <= bound) ”
  &&  “ (point = n) ”
  &&  “ (0 <= needed) ”
  &&  “ (needed <= bound) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= bound) ”
  &&  “ (MissileInput xs ys x1 y1 x2 y2 n bound ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k <= bound)) -> ((0 <= ((@Znth Z) (k) (buckets) (0))) /\ (((@Znth Z) (k) (buckets) (0)) <= bound))) ”
  &&  “ (MissileBuckets xs ys x1 y1 x2 y2 n bound buckets ) ”
  &&  “ (MissileRemainingRadius xs ys x1 y1 x2 y2 radius needed ) ”
  &&  “ (MissilePartialOptimum xs ys x1 y1 x2 y2 (radius + 1 ) bound answer ) ”
  &&  (((bucket + (radius * sizeof(INT)))) # Int  |-> (Znth radius buckets 0))
  **  (IntArray.missing_i bucket radius 0 (bound + 1 ) buckets )
  **  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
.

Definition missile_interception_partial_solve_wit_13 :=
forall (xs: (@list Z)) (ys: (@list Z)) (x: Z) (y: Z) (n: Z) (x1: Z) (y1: Z) (x2: Z) (y2: Z) (bound: Z) (bucket: Z) (buckets: (@list Z)) (radius: Z) (point: Z) (needed: Z) (answer: Z)  (PreH1 : ((Znth radius buckets 0) > needed)) (PreH2 : ((radius + needed ) >= answer)) (PreH3 : (radius >= 0)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (0 <= bound)) (PreH7 : (bound <= 8000000)) (PreH8 : ((-1) <= radius)) (PreH9 : (radius <= bound)) (PreH10 : (point = n)) (PreH11 : (0 <= needed)) (PreH12 : (needed <= bound)) (PreH13 : (0 <= answer)) (PreH14 : (answer <= bound)) (PreH15 : (MissileInput xs ys x1 y1 x2 y2 n bound )) (PreH16 : forall (k : Z), (((0 <= k) /\ (k <= bound)) -> ((0 <= ((@Znth Z) (k) (buckets) (0))) /\ (((@Znth Z) (k) (buckets) (0)) <= bound)))) (PreH17 : (MissileBuckets xs ys x1 y1 x2 y2 n bound buckets )) (PreH18 : (MissileRemainingRadius xs ys x1 y1 x2 y2 radius needed )) (PreH19 : (MissilePartialOptimum xs ys x1 y1 x2 y2 (radius + 1 ) bound answer )),
  (IntArray.full bucket (bound + 1 ) buckets )
  **  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
|--
  “ ((Znth radius buckets 0) > needed) ”
  &&  “ ((radius + needed ) >= answer) ”
  &&  “ (radius >= 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= bound) ”
  &&  “ (bound <= 8000000) ”
  &&  “ ((-1) <= radius) ”
  &&  “ (radius <= bound) ”
  &&  “ (point = n) ”
  &&  “ (0 <= needed) ”
  &&  “ (needed <= bound) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= bound) ”
  &&  “ (MissileInput xs ys x1 y1 x2 y2 n bound ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k <= bound)) -> ((0 <= ((@Znth Z) (k) (buckets) (0))) /\ (((@Znth Z) (k) (buckets) (0)) <= bound))) ”
  &&  “ (MissileBuckets xs ys x1 y1 x2 y2 n bound buckets ) ”
  &&  “ (MissileRemainingRadius xs ys x1 y1 x2 y2 radius needed ) ”
  &&  “ (MissilePartialOptimum xs ys x1 y1 x2 y2 (radius + 1 ) bound answer ) ”
  &&  (((bucket + (radius * sizeof(INT)))) # Int  |-> (Znth radius buckets 0))
  **  (IntArray.missing_i bucket radius 0 (bound + 1 ) buckets )
  **  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
.

Module Type VC_Correct.


Axiom proof_of_squared_distance_safety_wit_1 : squared_distance_safety_wit_1.
Axiom proof_of_squared_distance_safety_wit_2 : squared_distance_safety_wit_2.
Axiom proof_of_squared_distance_safety_wit_3 : squared_distance_safety_wit_3.
Axiom proof_of_squared_distance_safety_wit_4 : squared_distance_safety_wit_4.
Axiom proof_of_squared_distance_safety_wit_5 : squared_distance_safety_wit_5.
Axiom proof_of_squared_distance_return_wit_1 : squared_distance_return_wit_1.
Axiom proof_of_missile_interception_safety_wit_1 : missile_interception_safety_wit_1.
Axiom proof_of_missile_interception_safety_wit_2 : missile_interception_safety_wit_2.
Axiom proof_of_missile_interception_safety_wit_3 : missile_interception_safety_wit_3.
Axiom proof_of_missile_interception_safety_wit_4 : missile_interception_safety_wit_4.
Axiom proof_of_missile_interception_safety_wit_5 : missile_interception_safety_wit_5.
Axiom proof_of_missile_interception_safety_wit_6 : missile_interception_safety_wit_6.
Axiom proof_of_missile_interception_safety_wit_7 : missile_interception_safety_wit_7.
Axiom proof_of_missile_interception_safety_wit_8 : missile_interception_safety_wit_8.
Axiom proof_of_missile_interception_safety_wit_9 : missile_interception_safety_wit_9.
Axiom proof_of_missile_interception_safety_wit_10 : missile_interception_safety_wit_10.
Axiom proof_of_missile_interception_safety_wit_11 : missile_interception_safety_wit_11.
Axiom proof_of_missile_interception_safety_wit_12 : missile_interception_safety_wit_12.
Axiom proof_of_missile_interception_safety_wit_13 : missile_interception_safety_wit_13.
Axiom proof_of_missile_interception_safety_wit_14 : missile_interception_safety_wit_14.
Axiom proof_of_missile_interception_safety_wit_15 : missile_interception_safety_wit_15.
Axiom proof_of_missile_interception_safety_wit_16 : missile_interception_safety_wit_16.
Axiom proof_of_missile_interception_safety_wit_17 : missile_interception_safety_wit_17.
Axiom proof_of_missile_interception_safety_wit_18 : missile_interception_safety_wit_18.
Axiom proof_of_missile_interception_safety_wit_19 : missile_interception_safety_wit_19.
Axiom proof_of_missile_interception_safety_wit_20 : missile_interception_safety_wit_20.
Axiom proof_of_missile_interception_entail_wit_1 : missile_interception_entail_wit_1.
Axiom proof_of_missile_interception_entail_wit_2 : missile_interception_entail_wit_2.
Axiom proof_of_missile_interception_entail_wit_3 : missile_interception_entail_wit_3.
Axiom proof_of_missile_interception_entail_wit_4 : missile_interception_entail_wit_4.
Axiom proof_of_missile_interception_entail_wit_5_1 : missile_interception_entail_wit_5_1.
Axiom proof_of_missile_interception_entail_wit_5_2 : missile_interception_entail_wit_5_2.
Axiom proof_of_missile_interception_entail_wit_6 : missile_interception_entail_wit_6.
Axiom proof_of_missile_interception_entail_wit_7_1 : missile_interception_entail_wit_7_1.
Axiom proof_of_missile_interception_entail_wit_7_2 : missile_interception_entail_wit_7_2.
Axiom proof_of_missile_interception_entail_wit_7_3 : missile_interception_entail_wit_7_3.
Axiom proof_of_missile_interception_entail_wit_7_4 : missile_interception_entail_wit_7_4.
Axiom proof_of_missile_interception_return_wit_1 : missile_interception_return_wit_1.
Axiom proof_of_missile_interception_partial_solve_wit_1 : missile_interception_partial_solve_wit_1.
Axiom proof_of_missile_interception_partial_solve_wit_2 : missile_interception_partial_solve_wit_2.
Axiom proof_of_missile_interception_partial_solve_wit_3 : missile_interception_partial_solve_wit_3.
Axiom proof_of_missile_interception_partial_solve_wit_4_pure : missile_interception_partial_solve_wit_4_pure.
Axiom proof_of_missile_interception_partial_solve_wit_4 : missile_interception_partial_solve_wit_4.
Axiom proof_of_missile_interception_partial_solve_wit_5 : missile_interception_partial_solve_wit_5.
Axiom proof_of_missile_interception_partial_solve_wit_6 : missile_interception_partial_solve_wit_6.
Axiom proof_of_missile_interception_partial_solve_wit_7_pure : missile_interception_partial_solve_wit_7_pure.
Axiom proof_of_missile_interception_partial_solve_wit_7 : missile_interception_partial_solve_wit_7.
Axiom proof_of_missile_interception_partial_solve_wit_8 : missile_interception_partial_solve_wit_8.
Axiom proof_of_missile_interception_partial_solve_wit_9 : missile_interception_partial_solve_wit_9.
Axiom proof_of_missile_interception_partial_solve_wit_10 : missile_interception_partial_solve_wit_10.
Axiom proof_of_missile_interception_partial_solve_wit_11 : missile_interception_partial_solve_wit_11.
Axiom proof_of_missile_interception_partial_solve_wit_12 : missile_interception_partial_solve_wit_12.
Axiom proof_of_missile_interception_partial_solve_wit_13 : missile_interception_partial_solve_wit_13.

End VC_Correct.
