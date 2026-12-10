From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_lib.
Local Open Scope sac.

Module Specs.
Module sort.
Definition default : naive_C_Rules.Spec ([ * struct "Point"; i32], void)%ctype :=
  fun F =>
ALL (flat: (@list Z)),
ALL (pts_l: (@list point)),
ALL (gx: Z),
ALL (gy: Z),
HoareFun ([ * struct "Point"; i32], void)%ctype
  (fun '((_ as pts), (_ as n)) =>
  (“ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (((@Zlength point) (pts_l)) = n) ”
  &&  “ (FlatPoints flat pts_l ) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) ) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) ) ”
  &&  ((&(( &( "gp" ) )->ₛ "x")) # Int  |-> gx)
  **  ((&(( &( "gp" ) )->ₛ "y")) # Int  |-> gy)
  **  (IntArray.full pts (2 * n ) flat )))
  (fun '((_ as pts), (_ as n)) (_ : unit) =>
  (EX (flat_out: (@list Z))  (pts_out: (@list point)) ,
  “ (FlatPoints flat_out pts_out ) ”
  &&  “ (PointPermutation pts_l pts_out ) ”
  &&  “ (PolarSorted (mk_point (gx) (gy)) pts_out ) ”
  &&  ((&(( &( "gp" ) )->ₛ "x")) # Int  |-> gx)
  **  ((&(( &( "gp" ) )->ₛ "y")) # Int  |-> gy)
  **  (IntArray.full pts (2 * n ) flat_out )))
  F.
End sort.
Module quicksort_points_range.
Definition default : naive_C_Rules.Spec ([ * i32; i32; i32; i32; i32; i32], void)%ctype :=
  fun F =>
ALL (flat: (@list Z)),
HoareFun ([ * i32; i32; i32; i32; i32; i32], void)%ctype
  (fun '((_ as coords), ((_ as n), ((_ as left), ((_ as right), ((_ as gx), (_ as gy)))))) =>
  (“ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= left) ”
  &&  “ ((-1) <= right) ”
  &&  “ (right < n) ”
  &&  “ (PointFlatModel flat ) ”
  &&  “ (((@Zlength Z) (flat)) = (2 * n )) ”
  &&  “ ((-10000) <= gx) ”
  &&  “ (gx <= 10000) ”
  &&  “ ((-10000) <= gy) ”
  &&  “ (gy <= 10000) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) flat ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) flat ) ”
  &&  (IntArray.full coords (2 * n ) flat )))
  (fun '((_ as coords), ((_ as n), ((_ as left), ((_ as right), ((_ as gx), (_ as gy)))))) (_ : unit) =>
  (EX (flat_out: (@list Z))  (pts_out: (@list point)) ,
  “ (FlatPoints flat_out pts_out ) ”
  &&  “ (PointRangeSortResult (mk_point (gx) (gy)) flat pts_out left right ) ”
  &&  (IntArray.full coords (2 * n ) flat_out )))
  F.
End quicksort_points_range.
Module partition_points.
Definition default : naive_C_Rules.Spec ([ * i32; i32; i32; i32; i32; i32], i32)%ctype :=
  fun F =>
ALL (flat: (@list Z)),
ALL (pts_l: (@list point)),
HoareFun ([ * i32; i32; i32; i32; i32; i32], i32)%ctype
  (fun '((_ as coords), ((_ as n), ((_ as low), ((_ as high), ((_ as gx), (_ as gy)))))) =>
  (“ (0 <= low) ”
  &&  “ (low <= high) ”
  &&  “ (high < n) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (((@Zlength point) (pts_l)) = n) ”
  &&  “ (FlatPoints flat pts_l ) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) ) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) ) ”
  &&  (IntArray.full coords (2 * n ) flat )))
  (fun '((_ as coords), ((_ as n), ((_ as low), ((_ as high), ((_ as gx), (_ as gy)))))) retval =>
  (EX (flat_out: (@list Z))  (pts_out: (@list point)) ,
  “ (low <= retval) ”
  &&  “ (retval <= high) ”
  &&  “ (FlatPoints flat_out pts_out ) ”
  &&  “ (PointPermutation pts_l pts_out ) ”
  &&  “ (PointSameOutsideRange pts_l pts_out low high ) ”
  &&  “ (PointPartitionedAt (mk_point (gx) (gy)) pts_out low high retval ) ”
  &&  (IntArray.full coords (2 * n ) flat_out )))
  F.
End partition_points.
Module swap_points.
Definition default : naive_C_Rules.Spec ([ * i32; i32; i32; i32], void)%ctype :=
  fun F =>
ALL (flat: (@list Z)),
ALL (pts_l: (@list point)),
HoareFun ([ * i32; i32; i32; i32], void)%ctype
  (fun '((_ as coords), ((_ as n), ((_ as i), (_ as j)))) =>
  (“ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < n) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (((@Zlength point) (pts_l)) = n) ”
  &&  “ (FlatPoints flat pts_l ) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (pts_l)) ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (pts_l)) ) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (pts_l)) ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (pts_l)) ) ”
  &&  (IntArray.full coords (2 * n ) flat )))
  (fun '((_ as coords), ((_ as n), ((_ as i), (_ as j)))) (_ : unit) =>
  (“ (FlatPoints (point_swap_flat (flat) (i) (j)) (point_swap_points (pts_l) (i) (j)) ) ”
  &&  “ (PointPermutation pts_l (point_swap_points (pts_l) (i) (j)) ) ”
  &&  (IntArray.full coords (2 * n ) (point_swap_flat (flat) (i) (j)) )))
  F.
End swap_points.
Module cmp_polar_values.
Definition default : naive_C_Rules.Spec ([i32; i32; i32; i32; i32; i32], i32)%ctype :=
  fun F =>
HoareFun ([i32; i32; i32; i32; i32; i32], i32)%ctype
  (fun '((_ as gx), ((_ as gy), ((_ as a_x), ((_ as a_y), ((_ as b_x), (_ as b_y)))))) =>
  (“ ((-10000) <= gx) ”
  &&  “ (gx <= 10000) ”
  &&  “ ((-10000) <= gy) ”
  &&  “ (gy <= 10000) ”
  &&  “ ((-10000) <= a_x) ”
  &&  “ (a_x <= 10000) ”
  &&  “ ((-10000) <= a_y) ”
  &&  “ (a_y <= 10000) ”
  &&  “ ((-10000) <= b_x) ”
  &&  “ (b_x <= 10000) ”
  &&  “ ((-10000) <= b_y) ”
  &&  “ (b_y <= 10000) ”
  &&  emp))
  (fun '((_ as gx), ((_ as gy), ((_ as a_x), ((_ as a_y), ((_ as b_x), (_ as b_y)))))) retval =>
  (“ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) retval ) ”
  &&  emp))
  F.
End cmp_polar_values.
End Specs.

Module FnPtrSpec.
Module sort.
Definition default : Assertion :=
  func_ptr_spec ( &( "sort" ) ) Specs.sort.default.
End sort.
Module quicksort_points_range.
Definition default : Assertion :=
  func_ptr_spec ( &( "quicksort_points_range" ) ) Specs.quicksort_points_range.default.
End quicksort_points_range.
Module partition_points.
Definition default : Assertion :=
  func_ptr_spec ( &( "partition_points" ) ) Specs.partition_points.default.
End partition_points.
Module swap_points.
Definition default : Assertion :=
  func_ptr_spec ( &( "swap_points" ) ) Specs.swap_points.default.
End swap_points.
Module cmp_polar_values.
Definition default : Assertion :=
  func_ptr_spec ( &( "cmp_polar_values" ) ) Specs.cmp_polar_values.default.
End cmp_polar_values.
End FnPtrSpec.

(*----- Function cmp_polar_values -----*)

Definition cmp_polar_values_safety_wit_1 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((-10000) <= gx)) (PreH2 : (gx <= 10000)) (PreH3 : ((-10000) <= gy)) (PreH4 : (gy <= 10000)) (PreH5 : ((-10000) <= a_x)) (PreH6 : (a_x <= 10000)) (PreH7 : ((-10000) <= a_y)) (PreH8 : (a_y <= 10000)) (PreH9 : ((-10000) <= b_x)) (PreH10 : (b_x <= 10000)) (PreH11 : ((-10000) <= b_y)) (PreH12 : (b_y <= 10000)),
  ((( &( "adx" ) )) # Int  |->_)
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ ((a_x - gx ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (a_x - gx )) ”
.

Definition cmp_polar_values_safety_wit_2 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((-10000) <= gx)) (PreH2 : (gx <= 10000)) (PreH3 : ((-10000) <= gy)) (PreH4 : (gy <= 10000)) (PreH5 : ((-10000) <= a_x)) (PreH6 : (a_x <= 10000)) (PreH7 : ((-10000) <= a_y)) (PreH8 : (a_y <= 10000)) (PreH9 : ((-10000) <= b_x)) (PreH10 : (b_x <= 10000)) (PreH11 : ((-10000) <= b_y)) (PreH12 : (b_y <= 10000)),
  ((( &( "ady" ) )) # Int  |->_)
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ ((a_y - gy ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (a_y - gy )) ”
.

Definition cmp_polar_values_safety_wit_3 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((-10000) <= gx)) (PreH2 : (gx <= 10000)) (PreH3 : ((-10000) <= gy)) (PreH4 : (gy <= 10000)) (PreH5 : ((-10000) <= a_x)) (PreH6 : (a_x <= 10000)) (PreH7 : ((-10000) <= a_y)) (PreH8 : (a_y <= 10000)) (PreH9 : ((-10000) <= b_x)) (PreH10 : (b_x <= 10000)) (PreH11 : ((-10000) <= b_y)) (PreH12 : (b_y <= 10000)),
  ((( &( "bdx" ) )) # Int  |->_)
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ ((b_x - gx ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (b_x - gx )) ”
.

Definition cmp_polar_values_safety_wit_4 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((-10000) <= gx)) (PreH2 : (gx <= 10000)) (PreH3 : ((-10000) <= gy)) (PreH4 : (gy <= 10000)) (PreH5 : ((-10000) <= a_x)) (PreH6 : (a_x <= 10000)) (PreH7 : ((-10000) <= a_y)) (PreH8 : (a_y <= 10000)) (PreH9 : ((-10000) <= b_x)) (PreH10 : (b_x <= 10000)) (PreH11 : ((-10000) <= b_y)) (PreH12 : (b_y <= 10000)),
  ((( &( "bdy" ) )) # Int  |->_)
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ ((b_y - gy ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (b_y - gy )) ”
.

Definition cmp_polar_values_safety_wit_5 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((-10000) <= gx)) (PreH2 : (gx <= 10000)) (PreH3 : ((-10000) <= gy)) (PreH4 : (gy <= 10000)) (PreH5 : ((-10000) <= a_x)) (PreH6 : (a_x <= 10000)) (PreH7 : ((-10000) <= a_y)) (PreH8 : (a_y <= 10000)) (PreH9 : ((-10000) <= b_x)) (PreH10 : (b_x <= 10000)) (PreH11 : ((-10000) <= b_y)) (PreH12 : (b_y <= 10000)),
  ((( &( "cr" ) )) # Int  |->_)
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) )) ”
.

Definition cmp_polar_values_safety_wit_6 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((-10000) <= gx)) (PreH2 : (gx <= 10000)) (PreH3 : ((-10000) <= gy)) (PreH4 : (gy <= 10000)) (PreH5 : ((-10000) <= a_x)) (PreH6 : (a_x <= 10000)) (PreH7 : ((-10000) <= a_y)) (PreH8 : (a_y <= 10000)) (PreH9 : ((-10000) <= b_x)) (PreH10 : (b_x <= 10000)) (PreH11 : ((-10000) <= b_y)) (PreH12 : (b_y <= 10000)),
  ((( &( "cr" ) )) # Int  |->_)
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (((a_y - gy ) * (b_x - gx ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((a_y - gy ) * (b_x - gx ) )) ”
.

Definition cmp_polar_values_safety_wit_7 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((-10000) <= gx)) (PreH2 : (gx <= 10000)) (PreH3 : ((-10000) <= gy)) (PreH4 : (gy <= 10000)) (PreH5 : ((-10000) <= a_x)) (PreH6 : (a_x <= 10000)) (PreH7 : ((-10000) <= a_y)) (PreH8 : (a_y <= 10000)) (PreH9 : ((-10000) <= b_x)) (PreH10 : (b_x <= 10000)) (PreH11 : ((-10000) <= b_y)) (PreH12 : (b_y <= 10000)),
  ((( &( "cr" ) )) # Int  |->_)
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (((a_x - gx ) * (b_y - gy ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((a_x - gx ) * (b_y - gy ) )) ”
.

Definition cmp_polar_values_safety_wit_8 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((-10000) <= gx)) (PreH2 : (gx <= 10000)) (PreH3 : ((-10000) <= gy)) (PreH4 : (gy <= 10000)) (PreH5 : ((-10000) <= a_x)) (PreH6 : (a_x <= 10000)) (PreH7 : ((-10000) <= a_y)) (PreH8 : (a_y <= 10000)) (PreH9 : ((-10000) <= b_x)) (PreH10 : (b_x <= 10000)) (PreH11 : ((-10000) <= b_y)) (PreH12 : (b_y <= 10000)),
  ((( &( "da" ) )) # Int  |->_)
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) )) ”
.

Definition cmp_polar_values_safety_wit_9 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((-10000) <= gx)) (PreH2 : (gx <= 10000)) (PreH3 : ((-10000) <= gy)) (PreH4 : (gy <= 10000)) (PreH5 : ((-10000) <= a_x)) (PreH6 : (a_x <= 10000)) (PreH7 : ((-10000) <= a_y)) (PreH8 : (a_y <= 10000)) (PreH9 : ((-10000) <= b_x)) (PreH10 : (b_x <= 10000)) (PreH11 : ((-10000) <= b_y)) (PreH12 : (b_y <= 10000)),
  ((( &( "da" ) )) # Int  |->_)
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (((a_y - gy ) * (a_y - gy ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((a_y - gy ) * (a_y - gy ) )) ”
.

Definition cmp_polar_values_safety_wit_10 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((-10000) <= gx)) (PreH2 : (gx <= 10000)) (PreH3 : ((-10000) <= gy)) (PreH4 : (gy <= 10000)) (PreH5 : ((-10000) <= a_x)) (PreH6 : (a_x <= 10000)) (PreH7 : ((-10000) <= a_y)) (PreH8 : (a_y <= 10000)) (PreH9 : ((-10000) <= b_x)) (PreH10 : (b_x <= 10000)) (PreH11 : ((-10000) <= b_y)) (PreH12 : (b_y <= 10000)),
  ((( &( "da" ) )) # Int  |->_)
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (((a_x - gx ) * (a_x - gx ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((a_x - gx ) * (a_x - gx ) )) ”
.

Definition cmp_polar_values_safety_wit_11 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((-10000) <= gx)) (PreH2 : (gx <= 10000)) (PreH3 : ((-10000) <= gy)) (PreH4 : (gy <= 10000)) (PreH5 : ((-10000) <= a_x)) (PreH6 : (a_x <= 10000)) (PreH7 : ((-10000) <= a_y)) (PreH8 : (a_y <= 10000)) (PreH9 : ((-10000) <= b_x)) (PreH10 : (b_x <= 10000)) (PreH11 : ((-10000) <= b_y)) (PreH12 : (b_y <= 10000)),
  ((( &( "db" ) )) # Int  |->_)
  **  ((( &( "da" ) )) # Int  |-> (((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ))
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ ((((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) )) ”
.

Definition cmp_polar_values_safety_wit_12 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((-10000) <= gx)) (PreH2 : (gx <= 10000)) (PreH3 : ((-10000) <= gy)) (PreH4 : (gy <= 10000)) (PreH5 : ((-10000) <= a_x)) (PreH6 : (a_x <= 10000)) (PreH7 : ((-10000) <= a_y)) (PreH8 : (a_y <= 10000)) (PreH9 : ((-10000) <= b_x)) (PreH10 : (b_x <= 10000)) (PreH11 : ((-10000) <= b_y)) (PreH12 : (b_y <= 10000)),
  ((( &( "db" ) )) # Int  |->_)
  **  ((( &( "da" ) )) # Int  |-> (((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ))
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (((b_y - gy ) * (b_y - gy ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((b_y - gy ) * (b_y - gy ) )) ”
.

Definition cmp_polar_values_safety_wit_13 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((-10000) <= gx)) (PreH2 : (gx <= 10000)) (PreH3 : ((-10000) <= gy)) (PreH4 : (gy <= 10000)) (PreH5 : ((-10000) <= a_x)) (PreH6 : (a_x <= 10000)) (PreH7 : ((-10000) <= a_y)) (PreH8 : (a_y <= 10000)) (PreH9 : ((-10000) <= b_x)) (PreH10 : (b_x <= 10000)) (PreH11 : ((-10000) <= b_y)) (PreH12 : (b_y <= 10000)),
  ((( &( "db" ) )) # Int  |->_)
  **  ((( &( "da" ) )) # Int  |-> (((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ))
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (((b_x - gx ) * (b_x - gx ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((b_x - gx ) * (b_x - gx ) )) ”
.

Definition cmp_polar_values_safety_wit_14 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((-10000) <= gx)) (PreH2 : (gx <= 10000)) (PreH3 : ((-10000) <= gy)) (PreH4 : (gy <= 10000)) (PreH5 : ((-10000) <= a_x)) (PreH6 : (a_x <= 10000)) (PreH7 : ((-10000) <= a_y)) (PreH8 : (a_y <= 10000)) (PreH9 : ((-10000) <= b_x)) (PreH10 : (b_x <= 10000)) (PreH11 : ((-10000) <= b_y)) (PreH12 : (b_y <= 10000)),
  ((( &( "ah" ) )) # Int  |->_)
  **  ((( &( "db" ) )) # Int  |-> (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))
  **  ((( &( "da" ) )) # Int  |-> (((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ))
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition cmp_polar_values_safety_wit_15 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((-10000) <= gx)) (PreH2 : (gx <= 10000)) (PreH3 : ((-10000) <= gy)) (PreH4 : (gy <= 10000)) (PreH5 : ((-10000) <= a_x)) (PreH6 : (a_x <= 10000)) (PreH7 : ((-10000) <= a_y)) (PreH8 : (a_y <= 10000)) (PreH9 : ((-10000) <= b_x)) (PreH10 : (b_x <= 10000)) (PreH11 : ((-10000) <= b_y)) (PreH12 : (b_y <= 10000)),
  ((( &( "ah" ) )) # Int  |-> 0)
  **  ((( &( "db" ) )) # Int  |-> (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))
  **  ((( &( "da" ) )) # Int  |-> (((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ))
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition cmp_polar_values_safety_wit_16 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((a_y - gy ) > 0)) (PreH2 : ((-10000) <= gx)) (PreH3 : (gx <= 10000)) (PreH4 : ((-10000) <= gy)) (PreH5 : (gy <= 10000)) (PreH6 : ((-10000) <= a_x)) (PreH7 : (a_x <= 10000)) (PreH8 : ((-10000) <= a_y)) (PreH9 : (a_y <= 10000)) (PreH10 : ((-10000) <= b_x)) (PreH11 : (b_x <= 10000)) (PreH12 : ((-10000) <= b_y)) (PreH13 : (b_y <= 10000)),
  ((( &( "ah" ) )) # Int  |-> 0)
  **  ((( &( "db" ) )) # Int  |-> (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))
  **  ((( &( "da" ) )) # Int  |-> (((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ))
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cmp_polar_values_safety_wit_17 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((a_y - gy ) <= 0)) (PreH2 : ((-10000) <= gx)) (PreH3 : (gx <= 10000)) (PreH4 : ((-10000) <= gy)) (PreH5 : (gy <= 10000)) (PreH6 : ((-10000) <= a_x)) (PreH7 : (a_x <= 10000)) (PreH8 : ((-10000) <= a_y)) (PreH9 : (a_y <= 10000)) (PreH10 : ((-10000) <= b_x)) (PreH11 : (b_x <= 10000)) (PreH12 : ((-10000) <= b_y)) (PreH13 : (b_y <= 10000)),
  ((( &( "ah" ) )) # Int  |-> 0)
  **  ((( &( "db" ) )) # Int  |-> (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))
  **  ((( &( "da" ) )) # Int  |-> (((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ))
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition cmp_polar_values_safety_wit_18 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((a_y - gy ) = 0)) (PreH2 : ((a_y - gy ) <= 0)) (PreH3 : ((-10000) <= gx)) (PreH4 : (gx <= 10000)) (PreH5 : ((-10000) <= gy)) (PreH6 : (gy <= 10000)) (PreH7 : ((-10000) <= a_x)) (PreH8 : (a_x <= 10000)) (PreH9 : ((-10000) <= a_y)) (PreH10 : (a_y <= 10000)) (PreH11 : ((-10000) <= b_x)) (PreH12 : (b_x <= 10000)) (PreH13 : ((-10000) <= b_y)) (PreH14 : (b_y <= 10000)),
  ((( &( "ah" ) )) # Int  |-> 0)
  **  ((( &( "db" ) )) # Int  |-> (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))
  **  ((( &( "da" ) )) # Int  |-> (((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ))
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition cmp_polar_values_safety_wit_19 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((a_x - gx ) >= 0)) (PreH2 : ((a_y - gy ) = 0)) (PreH3 : ((a_y - gy ) <= 0)) (PreH4 : ((-10000) <= gx)) (PreH5 : (gx <= 10000)) (PreH6 : ((-10000) <= gy)) (PreH7 : (gy <= 10000)) (PreH8 : ((-10000) <= a_x)) (PreH9 : (a_x <= 10000)) (PreH10 : ((-10000) <= a_y)) (PreH11 : (a_y <= 10000)) (PreH12 : ((-10000) <= b_x)) (PreH13 : (b_x <= 10000)) (PreH14 : ((-10000) <= b_y)) (PreH15 : (b_y <= 10000)),
  ((( &( "ah" ) )) # Int  |-> 0)
  **  ((( &( "db" ) )) # Int  |-> (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))
  **  ((( &( "da" ) )) # Int  |-> (((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ))
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cmp_polar_values_safety_wit_20 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((a_y - gy ) > 0)) (PreH2 : ((-10000) <= gx)) (PreH3 : (gx <= 10000)) (PreH4 : ((-10000) <= gy)) (PreH5 : (gy <= 10000)) (PreH6 : ((-10000) <= a_x)) (PreH7 : (a_x <= 10000)) (PreH8 : ((-10000) <= a_y)) (PreH9 : (a_y <= 10000)) (PreH10 : ((-10000) <= b_x)) (PreH11 : (b_x <= 10000)) (PreH12 : ((-10000) <= b_y)) (PreH13 : (b_y <= 10000)),
  ((( &( "bh" ) )) # Int  |->_)
  **  ((( &( "ah" ) )) # Int  |-> 1)
  **  ((( &( "db" ) )) # Int  |-> (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))
  **  ((( &( "da" ) )) # Int  |-> (((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ))
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition cmp_polar_values_safety_wit_21 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((a_x - gx ) >= 0)) (PreH2 : ((a_y - gy ) = 0)) (PreH3 : ((a_y - gy ) <= 0)) (PreH4 : ((-10000) <= gx)) (PreH5 : (gx <= 10000)) (PreH6 : ((-10000) <= gy)) (PreH7 : (gy <= 10000)) (PreH8 : ((-10000) <= a_x)) (PreH9 : (a_x <= 10000)) (PreH10 : ((-10000) <= a_y)) (PreH11 : (a_y <= 10000)) (PreH12 : ((-10000) <= b_x)) (PreH13 : (b_x <= 10000)) (PreH14 : ((-10000) <= b_y)) (PreH15 : (b_y <= 10000)),
  ((( &( "bh" ) )) # Int  |->_)
  **  ((( &( "ah" ) )) # Int  |-> 1)
  **  ((( &( "db" ) )) # Int  |-> (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))
  **  ((( &( "da" ) )) # Int  |-> (((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ))
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition cmp_polar_values_safety_wit_22 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((a_x - gx ) < 0)) (PreH2 : ((a_y - gy ) = 0)) (PreH3 : ((a_y - gy ) <= 0)) (PreH4 : ((-10000) <= gx)) (PreH5 : (gx <= 10000)) (PreH6 : ((-10000) <= gy)) (PreH7 : (gy <= 10000)) (PreH8 : ((-10000) <= a_x)) (PreH9 : (a_x <= 10000)) (PreH10 : ((-10000) <= a_y)) (PreH11 : (a_y <= 10000)) (PreH12 : ((-10000) <= b_x)) (PreH13 : (b_x <= 10000)) (PreH14 : ((-10000) <= b_y)) (PreH15 : (b_y <= 10000)),
  ((( &( "bh" ) )) # Int  |->_)
  **  ((( &( "ah" ) )) # Int  |-> 0)
  **  ((( &( "db" ) )) # Int  |-> (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))
  **  ((( &( "da" ) )) # Int  |-> (((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ))
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition cmp_polar_values_safety_wit_23 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((a_y - gy ) <> 0)) (PreH2 : ((a_y - gy ) <= 0)) (PreH3 : ((-10000) <= gx)) (PreH4 : (gx <= 10000)) (PreH5 : ((-10000) <= gy)) (PreH6 : (gy <= 10000)) (PreH7 : ((-10000) <= a_x)) (PreH8 : (a_x <= 10000)) (PreH9 : ((-10000) <= a_y)) (PreH10 : (a_y <= 10000)) (PreH11 : ((-10000) <= b_x)) (PreH12 : (b_x <= 10000)) (PreH13 : ((-10000) <= b_y)) (PreH14 : (b_y <= 10000)),
  ((( &( "bh" ) )) # Int  |->_)
  **  ((( &( "ah" ) )) # Int  |-> 0)
  **  ((( &( "db" ) )) # Int  |-> (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))
  **  ((( &( "da" ) )) # Int  |-> (((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ))
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition cmp_polar_values_safety_wit_24 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((a_y - gy ) > 0)) (PreH2 : ((-10000) <= gx)) (PreH3 : (gx <= 10000)) (PreH4 : ((-10000) <= gy)) (PreH5 : (gy <= 10000)) (PreH6 : ((-10000) <= a_x)) (PreH7 : (a_x <= 10000)) (PreH8 : ((-10000) <= a_y)) (PreH9 : (a_y <= 10000)) (PreH10 : ((-10000) <= b_x)) (PreH11 : (b_x <= 10000)) (PreH12 : ((-10000) <= b_y)) (PreH13 : (b_y <= 10000)),
  ((( &( "bh" ) )) # Int  |-> 0)
  **  ((( &( "ah" ) )) # Int  |-> 1)
  **  ((( &( "db" ) )) # Int  |-> (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))
  **  ((( &( "da" ) )) # Int  |-> (((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ))
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition cmp_polar_values_safety_wit_25 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((a_x - gx ) >= 0)) (PreH2 : ((a_y - gy ) = 0)) (PreH3 : ((a_y - gy ) <= 0)) (PreH4 : ((-10000) <= gx)) (PreH5 : (gx <= 10000)) (PreH6 : ((-10000) <= gy)) (PreH7 : (gy <= 10000)) (PreH8 : ((-10000) <= a_x)) (PreH9 : (a_x <= 10000)) (PreH10 : ((-10000) <= a_y)) (PreH11 : (a_y <= 10000)) (PreH12 : ((-10000) <= b_x)) (PreH13 : (b_x <= 10000)) (PreH14 : ((-10000) <= b_y)) (PreH15 : (b_y <= 10000)),
  ((( &( "bh" ) )) # Int  |-> 0)
  **  ((( &( "ah" ) )) # Int  |-> 1)
  **  ((( &( "db" ) )) # Int  |-> (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))
  **  ((( &( "da" ) )) # Int  |-> (((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ))
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition cmp_polar_values_safety_wit_26 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((a_x - gx ) < 0)) (PreH2 : ((a_y - gy ) = 0)) (PreH3 : ((a_y - gy ) <= 0)) (PreH4 : ((-10000) <= gx)) (PreH5 : (gx <= 10000)) (PreH6 : ((-10000) <= gy)) (PreH7 : (gy <= 10000)) (PreH8 : ((-10000) <= a_x)) (PreH9 : (a_x <= 10000)) (PreH10 : ((-10000) <= a_y)) (PreH11 : (a_y <= 10000)) (PreH12 : ((-10000) <= b_x)) (PreH13 : (b_x <= 10000)) (PreH14 : ((-10000) <= b_y)) (PreH15 : (b_y <= 10000)),
  ((( &( "bh" ) )) # Int  |-> 0)
  **  ((( &( "ah" ) )) # Int  |-> 0)
  **  ((( &( "db" ) )) # Int  |-> (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))
  **  ((( &( "da" ) )) # Int  |-> (((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ))
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition cmp_polar_values_safety_wit_27 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((a_y - gy ) <> 0)) (PreH2 : ((a_y - gy ) <= 0)) (PreH3 : ((-10000) <= gx)) (PreH4 : (gx <= 10000)) (PreH5 : ((-10000) <= gy)) (PreH6 : (gy <= 10000)) (PreH7 : ((-10000) <= a_x)) (PreH8 : (a_x <= 10000)) (PreH9 : ((-10000) <= a_y)) (PreH10 : (a_y <= 10000)) (PreH11 : ((-10000) <= b_x)) (PreH12 : (b_x <= 10000)) (PreH13 : ((-10000) <= b_y)) (PreH14 : (b_y <= 10000)),
  ((( &( "bh" ) )) # Int  |-> 0)
  **  ((( &( "ah" ) )) # Int  |-> 0)
  **  ((( &( "db" ) )) # Int  |-> (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))
  **  ((( &( "da" ) )) # Int  |-> (((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ))
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition cmp_polar_values_safety_wit_28 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((b_y - gy ) > 0)) (PreH2 : ((a_y - gy ) > 0)) (PreH3 : ((-10000) <= gx)) (PreH4 : (gx <= 10000)) (PreH5 : ((-10000) <= gy)) (PreH6 : (gy <= 10000)) (PreH7 : ((-10000) <= a_x)) (PreH8 : (a_x <= 10000)) (PreH9 : ((-10000) <= a_y)) (PreH10 : (a_y <= 10000)) (PreH11 : ((-10000) <= b_x)) (PreH12 : (b_x <= 10000)) (PreH13 : ((-10000) <= b_y)) (PreH14 : (b_y <= 10000)),
  ((( &( "bh" ) )) # Int  |-> 0)
  **  ((( &( "ah" ) )) # Int  |-> 1)
  **  ((( &( "db" ) )) # Int  |-> (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))
  **  ((( &( "da" ) )) # Int  |-> (((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ))
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cmp_polar_values_safety_wit_29 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((b_y - gy ) > 0)) (PreH2 : ((a_x - gx ) >= 0)) (PreH3 : ((a_y - gy ) = 0)) (PreH4 : ((a_y - gy ) <= 0)) (PreH5 : ((-10000) <= gx)) (PreH6 : (gx <= 10000)) (PreH7 : ((-10000) <= gy)) (PreH8 : (gy <= 10000)) (PreH9 : ((-10000) <= a_x)) (PreH10 : (a_x <= 10000)) (PreH11 : ((-10000) <= a_y)) (PreH12 : (a_y <= 10000)) (PreH13 : ((-10000) <= b_x)) (PreH14 : (b_x <= 10000)) (PreH15 : ((-10000) <= b_y)) (PreH16 : (b_y <= 10000)),
  ((( &( "bh" ) )) # Int  |-> 0)
  **  ((( &( "ah" ) )) # Int  |-> 1)
  **  ((( &( "db" ) )) # Int  |-> (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))
  **  ((( &( "da" ) )) # Int  |-> (((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ))
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cmp_polar_values_safety_wit_30 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((b_y - gy ) > 0)) (PreH2 : ((a_x - gx ) < 0)) (PreH3 : ((a_y - gy ) = 0)) (PreH4 : ((a_y - gy ) <= 0)) (PreH5 : ((-10000) <= gx)) (PreH6 : (gx <= 10000)) (PreH7 : ((-10000) <= gy)) (PreH8 : (gy <= 10000)) (PreH9 : ((-10000) <= a_x)) (PreH10 : (a_x <= 10000)) (PreH11 : ((-10000) <= a_y)) (PreH12 : (a_y <= 10000)) (PreH13 : ((-10000) <= b_x)) (PreH14 : (b_x <= 10000)) (PreH15 : ((-10000) <= b_y)) (PreH16 : (b_y <= 10000)),
  ((( &( "bh" ) )) # Int  |-> 0)
  **  ((( &( "ah" ) )) # Int  |-> 0)
  **  ((( &( "db" ) )) # Int  |-> (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))
  **  ((( &( "da" ) )) # Int  |-> (((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ))
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cmp_polar_values_safety_wit_31 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((b_y - gy ) > 0)) (PreH2 : ((a_y - gy ) <> 0)) (PreH3 : ((a_y - gy ) <= 0)) (PreH4 : ((-10000) <= gx)) (PreH5 : (gx <= 10000)) (PreH6 : ((-10000) <= gy)) (PreH7 : (gy <= 10000)) (PreH8 : ((-10000) <= a_x)) (PreH9 : (a_x <= 10000)) (PreH10 : ((-10000) <= a_y)) (PreH11 : (a_y <= 10000)) (PreH12 : ((-10000) <= b_x)) (PreH13 : (b_x <= 10000)) (PreH14 : ((-10000) <= b_y)) (PreH15 : (b_y <= 10000)),
  ((( &( "bh" ) )) # Int  |-> 0)
  **  ((( &( "ah" ) )) # Int  |-> 0)
  **  ((( &( "db" ) )) # Int  |-> (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))
  **  ((( &( "da" ) )) # Int  |-> (((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ))
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cmp_polar_values_safety_wit_32 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((b_y - gy ) <= 0)) (PreH2 : ((a_y - gy ) > 0)) (PreH3 : ((-10000) <= gx)) (PreH4 : (gx <= 10000)) (PreH5 : ((-10000) <= gy)) (PreH6 : (gy <= 10000)) (PreH7 : ((-10000) <= a_x)) (PreH8 : (a_x <= 10000)) (PreH9 : ((-10000) <= a_y)) (PreH10 : (a_y <= 10000)) (PreH11 : ((-10000) <= b_x)) (PreH12 : (b_x <= 10000)) (PreH13 : ((-10000) <= b_y)) (PreH14 : (b_y <= 10000)),
  ((( &( "bh" ) )) # Int  |-> 0)
  **  ((( &( "ah" ) )) # Int  |-> 1)
  **  ((( &( "db" ) )) # Int  |-> (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))
  **  ((( &( "da" ) )) # Int  |-> (((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ))
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition cmp_polar_values_safety_wit_33 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((b_y - gy ) <= 0)) (PreH2 : ((a_x - gx ) >= 0)) (PreH3 : ((a_y - gy ) = 0)) (PreH4 : ((a_y - gy ) <= 0)) (PreH5 : ((-10000) <= gx)) (PreH6 : (gx <= 10000)) (PreH7 : ((-10000) <= gy)) (PreH8 : (gy <= 10000)) (PreH9 : ((-10000) <= a_x)) (PreH10 : (a_x <= 10000)) (PreH11 : ((-10000) <= a_y)) (PreH12 : (a_y <= 10000)) (PreH13 : ((-10000) <= b_x)) (PreH14 : (b_x <= 10000)) (PreH15 : ((-10000) <= b_y)) (PreH16 : (b_y <= 10000)),
  ((( &( "bh" ) )) # Int  |-> 0)
  **  ((( &( "ah" ) )) # Int  |-> 1)
  **  ((( &( "db" ) )) # Int  |-> (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))
  **  ((( &( "da" ) )) # Int  |-> (((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ))
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition cmp_polar_values_safety_wit_34 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((b_y - gy ) <= 0)) (PreH2 : ((a_x - gx ) < 0)) (PreH3 : ((a_y - gy ) = 0)) (PreH4 : ((a_y - gy ) <= 0)) (PreH5 : ((-10000) <= gx)) (PreH6 : (gx <= 10000)) (PreH7 : ((-10000) <= gy)) (PreH8 : (gy <= 10000)) (PreH9 : ((-10000) <= a_x)) (PreH10 : (a_x <= 10000)) (PreH11 : ((-10000) <= a_y)) (PreH12 : (a_y <= 10000)) (PreH13 : ((-10000) <= b_x)) (PreH14 : (b_x <= 10000)) (PreH15 : ((-10000) <= b_y)) (PreH16 : (b_y <= 10000)),
  ((( &( "bh" ) )) # Int  |-> 0)
  **  ((( &( "ah" ) )) # Int  |-> 0)
  **  ((( &( "db" ) )) # Int  |-> (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))
  **  ((( &( "da" ) )) # Int  |-> (((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ))
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition cmp_polar_values_safety_wit_35 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((b_y - gy ) <= 0)) (PreH2 : ((a_y - gy ) <> 0)) (PreH3 : ((a_y - gy ) <= 0)) (PreH4 : ((-10000) <= gx)) (PreH5 : (gx <= 10000)) (PreH6 : ((-10000) <= gy)) (PreH7 : (gy <= 10000)) (PreH8 : ((-10000) <= a_x)) (PreH9 : (a_x <= 10000)) (PreH10 : ((-10000) <= a_y)) (PreH11 : (a_y <= 10000)) (PreH12 : ((-10000) <= b_x)) (PreH13 : (b_x <= 10000)) (PreH14 : ((-10000) <= b_y)) (PreH15 : (b_y <= 10000)),
  ((( &( "bh" ) )) # Int  |-> 0)
  **  ((( &( "ah" ) )) # Int  |-> 0)
  **  ((( &( "db" ) )) # Int  |-> (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))
  **  ((( &( "da" ) )) # Int  |-> (((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ))
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition cmp_polar_values_safety_wit_36 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((b_y - gy ) = 0)) (PreH2 : ((b_y - gy ) <= 0)) (PreH3 : ((a_y - gy ) > 0)) (PreH4 : ((-10000) <= gx)) (PreH5 : (gx <= 10000)) (PreH6 : ((-10000) <= gy)) (PreH7 : (gy <= 10000)) (PreH8 : ((-10000) <= a_x)) (PreH9 : (a_x <= 10000)) (PreH10 : ((-10000) <= a_y)) (PreH11 : (a_y <= 10000)) (PreH12 : ((-10000) <= b_x)) (PreH13 : (b_x <= 10000)) (PreH14 : ((-10000) <= b_y)) (PreH15 : (b_y <= 10000)),
  ((( &( "bh" ) )) # Int  |-> 0)
  **  ((( &( "ah" ) )) # Int  |-> 1)
  **  ((( &( "db" ) )) # Int  |-> (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))
  **  ((( &( "da" ) )) # Int  |-> (((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ))
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition cmp_polar_values_safety_wit_37 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((b_y - gy ) = 0)) (PreH2 : ((b_y - gy ) <= 0)) (PreH3 : ((a_x - gx ) >= 0)) (PreH4 : ((a_y - gy ) = 0)) (PreH5 : ((a_y - gy ) <= 0)) (PreH6 : ((-10000) <= gx)) (PreH7 : (gx <= 10000)) (PreH8 : ((-10000) <= gy)) (PreH9 : (gy <= 10000)) (PreH10 : ((-10000) <= a_x)) (PreH11 : (a_x <= 10000)) (PreH12 : ((-10000) <= a_y)) (PreH13 : (a_y <= 10000)) (PreH14 : ((-10000) <= b_x)) (PreH15 : (b_x <= 10000)) (PreH16 : ((-10000) <= b_y)) (PreH17 : (b_y <= 10000)),
  ((( &( "bh" ) )) # Int  |-> 0)
  **  ((( &( "ah" ) )) # Int  |-> 1)
  **  ((( &( "db" ) )) # Int  |-> (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))
  **  ((( &( "da" ) )) # Int  |-> (((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ))
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition cmp_polar_values_safety_wit_38 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((b_y - gy ) = 0)) (PreH2 : ((b_y - gy ) <= 0)) (PreH3 : ((a_x - gx ) < 0)) (PreH4 : ((a_y - gy ) = 0)) (PreH5 : ((a_y - gy ) <= 0)) (PreH6 : ((-10000) <= gx)) (PreH7 : (gx <= 10000)) (PreH8 : ((-10000) <= gy)) (PreH9 : (gy <= 10000)) (PreH10 : ((-10000) <= a_x)) (PreH11 : (a_x <= 10000)) (PreH12 : ((-10000) <= a_y)) (PreH13 : (a_y <= 10000)) (PreH14 : ((-10000) <= b_x)) (PreH15 : (b_x <= 10000)) (PreH16 : ((-10000) <= b_y)) (PreH17 : (b_y <= 10000)),
  ((( &( "bh" ) )) # Int  |-> 0)
  **  ((( &( "ah" ) )) # Int  |-> 0)
  **  ((( &( "db" ) )) # Int  |-> (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))
  **  ((( &( "da" ) )) # Int  |-> (((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ))
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition cmp_polar_values_safety_wit_39 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((b_y - gy ) = 0)) (PreH2 : ((b_y - gy ) <= 0)) (PreH3 : ((a_y - gy ) <> 0)) (PreH4 : ((a_y - gy ) <= 0)) (PreH5 : ((-10000) <= gx)) (PreH6 : (gx <= 10000)) (PreH7 : ((-10000) <= gy)) (PreH8 : (gy <= 10000)) (PreH9 : ((-10000) <= a_x)) (PreH10 : (a_x <= 10000)) (PreH11 : ((-10000) <= a_y)) (PreH12 : (a_y <= 10000)) (PreH13 : ((-10000) <= b_x)) (PreH14 : (b_x <= 10000)) (PreH15 : ((-10000) <= b_y)) (PreH16 : (b_y <= 10000)),
  ((( &( "bh" ) )) # Int  |-> 0)
  **  ((( &( "ah" ) )) # Int  |-> 0)
  **  ((( &( "db" ) )) # Int  |-> (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))
  **  ((( &( "da" ) )) # Int  |-> (((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ))
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition cmp_polar_values_safety_wit_40 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((b_x - gx ) >= 0)) (PreH2 : ((b_y - gy ) = 0)) (PreH3 : ((b_y - gy ) <= 0)) (PreH4 : ((a_y - gy ) > 0)) (PreH5 : ((-10000) <= gx)) (PreH6 : (gx <= 10000)) (PreH7 : ((-10000) <= gy)) (PreH8 : (gy <= 10000)) (PreH9 : ((-10000) <= a_x)) (PreH10 : (a_x <= 10000)) (PreH11 : ((-10000) <= a_y)) (PreH12 : (a_y <= 10000)) (PreH13 : ((-10000) <= b_x)) (PreH14 : (b_x <= 10000)) (PreH15 : ((-10000) <= b_y)) (PreH16 : (b_y <= 10000)),
  ((( &( "bh" ) )) # Int  |-> 0)
  **  ((( &( "ah" ) )) # Int  |-> 1)
  **  ((( &( "db" ) )) # Int  |-> (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))
  **  ((( &( "da" ) )) # Int  |-> (((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ))
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cmp_polar_values_safety_wit_41 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((b_x - gx ) >= 0)) (PreH2 : ((b_y - gy ) = 0)) (PreH3 : ((b_y - gy ) <= 0)) (PreH4 : ((a_x - gx ) >= 0)) (PreH5 : ((a_y - gy ) = 0)) (PreH6 : ((a_y - gy ) <= 0)) (PreH7 : ((-10000) <= gx)) (PreH8 : (gx <= 10000)) (PreH9 : ((-10000) <= gy)) (PreH10 : (gy <= 10000)) (PreH11 : ((-10000) <= a_x)) (PreH12 : (a_x <= 10000)) (PreH13 : ((-10000) <= a_y)) (PreH14 : (a_y <= 10000)) (PreH15 : ((-10000) <= b_x)) (PreH16 : (b_x <= 10000)) (PreH17 : ((-10000) <= b_y)) (PreH18 : (b_y <= 10000)),
  ((( &( "bh" ) )) # Int  |-> 0)
  **  ((( &( "ah" ) )) # Int  |-> 1)
  **  ((( &( "db" ) )) # Int  |-> (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))
  **  ((( &( "da" ) )) # Int  |-> (((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ))
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cmp_polar_values_safety_wit_42 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((b_x - gx ) >= 0)) (PreH2 : ((b_y - gy ) = 0)) (PreH3 : ((b_y - gy ) <= 0)) (PreH4 : ((a_x - gx ) < 0)) (PreH5 : ((a_y - gy ) = 0)) (PreH6 : ((a_y - gy ) <= 0)) (PreH7 : ((-10000) <= gx)) (PreH8 : (gx <= 10000)) (PreH9 : ((-10000) <= gy)) (PreH10 : (gy <= 10000)) (PreH11 : ((-10000) <= a_x)) (PreH12 : (a_x <= 10000)) (PreH13 : ((-10000) <= a_y)) (PreH14 : (a_y <= 10000)) (PreH15 : ((-10000) <= b_x)) (PreH16 : (b_x <= 10000)) (PreH17 : ((-10000) <= b_y)) (PreH18 : (b_y <= 10000)),
  ((( &( "bh" ) )) # Int  |-> 0)
  **  ((( &( "ah" ) )) # Int  |-> 0)
  **  ((( &( "db" ) )) # Int  |-> (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))
  **  ((( &( "da" ) )) # Int  |-> (((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ))
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cmp_polar_values_safety_wit_43 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((b_x - gx ) >= 0)) (PreH2 : ((b_y - gy ) = 0)) (PreH3 : ((b_y - gy ) <= 0)) (PreH4 : ((a_y - gy ) <> 0)) (PreH5 : ((a_y - gy ) <= 0)) (PreH6 : ((-10000) <= gx)) (PreH7 : (gx <= 10000)) (PreH8 : ((-10000) <= gy)) (PreH9 : (gy <= 10000)) (PreH10 : ((-10000) <= a_x)) (PreH11 : (a_x <= 10000)) (PreH12 : ((-10000) <= a_y)) (PreH13 : (a_y <= 10000)) (PreH14 : ((-10000) <= b_x)) (PreH15 : (b_x <= 10000)) (PreH16 : ((-10000) <= b_y)) (PreH17 : (b_y <= 10000)),
  ((( &( "bh" ) )) # Int  |-> 0)
  **  ((( &( "ah" ) )) # Int  |-> 0)
  **  ((( &( "db" ) )) # Int  |-> (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))
  **  ((( &( "da" ) )) # Int  |-> (((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ))
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cmp_polar_values_safety_wit_44 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((b_y - gy ) <> 0)) (PreH2 : ((b_y - gy ) <= 0)) (PreH3 : ((a_x - gx ) >= 0)) (PreH4 : ((a_y - gy ) = 0)) (PreH5 : ((a_y - gy ) <= 0)) (PreH6 : ((-10000) <= gx)) (PreH7 : (gx <= 10000)) (PreH8 : ((-10000) <= gy)) (PreH9 : (gy <= 10000)) (PreH10 : ((-10000) <= a_x)) (PreH11 : (a_x <= 10000)) (PreH12 : ((-10000) <= a_y)) (PreH13 : (a_y <= 10000)) (PreH14 : ((-10000) <= b_x)) (PreH15 : (b_x <= 10000)) (PreH16 : ((-10000) <= b_y)) (PreH17 : (b_y <= 10000)),
  ((( &( "bh" ) )) # Int  |-> 0)
  **  ((( &( "ah" ) )) # Int  |-> 1)
  **  ((( &( "db" ) )) # Int  |-> (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))
  **  ((( &( "da" ) )) # Int  |-> (((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ))
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (1 <> (INT_MIN)) ”
.

Definition cmp_polar_values_safety_wit_45 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((b_y - gy ) <> 0)) (PreH2 : ((b_y - gy ) <= 0)) (PreH3 : ((a_y - gy ) > 0)) (PreH4 : ((-10000) <= gx)) (PreH5 : (gx <= 10000)) (PreH6 : ((-10000) <= gy)) (PreH7 : (gy <= 10000)) (PreH8 : ((-10000) <= a_x)) (PreH9 : (a_x <= 10000)) (PreH10 : ((-10000) <= a_y)) (PreH11 : (a_y <= 10000)) (PreH12 : ((-10000) <= b_x)) (PreH13 : (b_x <= 10000)) (PreH14 : ((-10000) <= b_y)) (PreH15 : (b_y <= 10000)),
  ((( &( "bh" ) )) # Int  |-> 0)
  **  ((( &( "ah" ) )) # Int  |-> 1)
  **  ((( &( "db" ) )) # Int  |-> (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))
  **  ((( &( "da" ) )) # Int  |-> (((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ))
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (1 <> (INT_MIN)) ”
.

Definition cmp_polar_values_safety_wit_46 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((b_x - gx ) < 0)) (PreH2 : ((b_y - gy ) = 0)) (PreH3 : ((b_y - gy ) <= 0)) (PreH4 : ((a_x - gx ) >= 0)) (PreH5 : ((a_y - gy ) = 0)) (PreH6 : ((a_y - gy ) <= 0)) (PreH7 : ((-10000) <= gx)) (PreH8 : (gx <= 10000)) (PreH9 : ((-10000) <= gy)) (PreH10 : (gy <= 10000)) (PreH11 : ((-10000) <= a_x)) (PreH12 : (a_x <= 10000)) (PreH13 : ((-10000) <= a_y)) (PreH14 : (a_y <= 10000)) (PreH15 : ((-10000) <= b_x)) (PreH16 : (b_x <= 10000)) (PreH17 : ((-10000) <= b_y)) (PreH18 : (b_y <= 10000)),
  ((( &( "bh" ) )) # Int  |-> 0)
  **  ((( &( "ah" ) )) # Int  |-> 1)
  **  ((( &( "db" ) )) # Int  |-> (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))
  **  ((( &( "da" ) )) # Int  |-> (((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ))
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (1 <> (INT_MIN)) ”
.

Definition cmp_polar_values_safety_wit_47 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((b_x - gx ) < 0)) (PreH2 : ((b_y - gy ) = 0)) (PreH3 : ((b_y - gy ) <= 0)) (PreH4 : ((a_y - gy ) > 0)) (PreH5 : ((-10000) <= gx)) (PreH6 : (gx <= 10000)) (PreH7 : ((-10000) <= gy)) (PreH8 : (gy <= 10000)) (PreH9 : ((-10000) <= a_x)) (PreH10 : (a_x <= 10000)) (PreH11 : ((-10000) <= a_y)) (PreH12 : (a_y <= 10000)) (PreH13 : ((-10000) <= b_x)) (PreH14 : (b_x <= 10000)) (PreH15 : ((-10000) <= b_y)) (PreH16 : (b_y <= 10000)),
  ((( &( "bh" ) )) # Int  |-> 0)
  **  ((( &( "ah" ) )) # Int  |-> 1)
  **  ((( &( "db" ) )) # Int  |-> (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))
  **  ((( &( "da" ) )) # Int  |-> (((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ))
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (1 <> (INT_MIN)) ”
.

Definition cmp_polar_values_safety_wit_48 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((b_x - gx ) < 0)) (PreH2 : ((b_y - gy ) = 0)) (PreH3 : ((b_y - gy ) <= 0)) (PreH4 : ((a_y - gy ) > 0)) (PreH5 : ((-10000) <= gx)) (PreH6 : (gx <= 10000)) (PreH7 : ((-10000) <= gy)) (PreH8 : (gy <= 10000)) (PreH9 : ((-10000) <= a_x)) (PreH10 : (a_x <= 10000)) (PreH11 : ((-10000) <= a_y)) (PreH12 : (a_y <= 10000)) (PreH13 : ((-10000) <= b_x)) (PreH14 : (b_x <= 10000)) (PreH15 : ((-10000) <= b_y)) (PreH16 : (b_y <= 10000)),
  ((( &( "bh" ) )) # Int  |-> 0)
  **  ((( &( "ah" ) )) # Int  |-> 1)
  **  ((( &( "db" ) )) # Int  |-> (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))
  **  ((( &( "da" ) )) # Int  |-> (((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ))
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cmp_polar_values_safety_wit_49 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((b_x - gx ) < 0)) (PreH2 : ((b_y - gy ) = 0)) (PreH3 : ((b_y - gy ) <= 0)) (PreH4 : ((a_x - gx ) >= 0)) (PreH5 : ((a_y - gy ) = 0)) (PreH6 : ((a_y - gy ) <= 0)) (PreH7 : ((-10000) <= gx)) (PreH8 : (gx <= 10000)) (PreH9 : ((-10000) <= gy)) (PreH10 : (gy <= 10000)) (PreH11 : ((-10000) <= a_x)) (PreH12 : (a_x <= 10000)) (PreH13 : ((-10000) <= a_y)) (PreH14 : (a_y <= 10000)) (PreH15 : ((-10000) <= b_x)) (PreH16 : (b_x <= 10000)) (PreH17 : ((-10000) <= b_y)) (PreH18 : (b_y <= 10000)),
  ((( &( "bh" ) )) # Int  |-> 0)
  **  ((( &( "ah" ) )) # Int  |-> 1)
  **  ((( &( "db" ) )) # Int  |-> (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))
  **  ((( &( "da" ) )) # Int  |-> (((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ))
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cmp_polar_values_safety_wit_50 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((b_y - gy ) <> 0)) (PreH2 : ((b_y - gy ) <= 0)) (PreH3 : ((a_y - gy ) > 0)) (PreH4 : ((-10000) <= gx)) (PreH5 : (gx <= 10000)) (PreH6 : ((-10000) <= gy)) (PreH7 : (gy <= 10000)) (PreH8 : ((-10000) <= a_x)) (PreH9 : (a_x <= 10000)) (PreH10 : ((-10000) <= a_y)) (PreH11 : (a_y <= 10000)) (PreH12 : ((-10000) <= b_x)) (PreH13 : (b_x <= 10000)) (PreH14 : ((-10000) <= b_y)) (PreH15 : (b_y <= 10000)),
  ((( &( "bh" ) )) # Int  |-> 0)
  **  ((( &( "ah" ) )) # Int  |-> 1)
  **  ((( &( "db" ) )) # Int  |-> (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))
  **  ((( &( "da" ) )) # Int  |-> (((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ))
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cmp_polar_values_safety_wit_51 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((b_y - gy ) <> 0)) (PreH2 : ((b_y - gy ) <= 0)) (PreH3 : ((a_x - gx ) >= 0)) (PreH4 : ((a_y - gy ) = 0)) (PreH5 : ((a_y - gy ) <= 0)) (PreH6 : ((-10000) <= gx)) (PreH7 : (gx <= 10000)) (PreH8 : ((-10000) <= gy)) (PreH9 : (gy <= 10000)) (PreH10 : ((-10000) <= a_x)) (PreH11 : (a_x <= 10000)) (PreH12 : ((-10000) <= a_y)) (PreH13 : (a_y <= 10000)) (PreH14 : ((-10000) <= b_x)) (PreH15 : (b_x <= 10000)) (PreH16 : ((-10000) <= b_y)) (PreH17 : (b_y <= 10000)),
  ((( &( "bh" ) )) # Int  |-> 0)
  **  ((( &( "ah" ) )) # Int  |-> 1)
  **  ((( &( "db" ) )) # Int  |-> (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))
  **  ((( &( "da" ) )) # Int  |-> (((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ))
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cmp_polar_values_safety_wit_52 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((b_y - gy ) > 0)) (PreH2 : ((a_x - gx ) < 0)) (PreH3 : ((a_y - gy ) = 0)) (PreH4 : ((a_y - gy ) <= 0)) (PreH5 : ((-10000) <= gx)) (PreH6 : (gx <= 10000)) (PreH7 : ((-10000) <= gy)) (PreH8 : (gy <= 10000)) (PreH9 : ((-10000) <= a_x)) (PreH10 : (a_x <= 10000)) (PreH11 : ((-10000) <= a_y)) (PreH12 : (a_y <= 10000)) (PreH13 : ((-10000) <= b_x)) (PreH14 : (b_x <= 10000)) (PreH15 : ((-10000) <= b_y)) (PreH16 : (b_y <= 10000)),
  ((( &( "bh" ) )) # Int  |-> 1)
  **  ((( &( "ah" ) )) # Int  |-> 0)
  **  ((( &( "db" ) )) # Int  |-> (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))
  **  ((( &( "da" ) )) # Int  |-> (((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ))
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cmp_polar_values_safety_wit_53 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((b_y - gy ) > 0)) (PreH2 : ((a_y - gy ) <> 0)) (PreH3 : ((a_y - gy ) <= 0)) (PreH4 : ((-10000) <= gx)) (PreH5 : (gx <= 10000)) (PreH6 : ((-10000) <= gy)) (PreH7 : (gy <= 10000)) (PreH8 : ((-10000) <= a_x)) (PreH9 : (a_x <= 10000)) (PreH10 : ((-10000) <= a_y)) (PreH11 : (a_y <= 10000)) (PreH12 : ((-10000) <= b_x)) (PreH13 : (b_x <= 10000)) (PreH14 : ((-10000) <= b_y)) (PreH15 : (b_y <= 10000)),
  ((( &( "bh" ) )) # Int  |-> 1)
  **  ((( &( "ah" ) )) # Int  |-> 0)
  **  ((( &( "db" ) )) # Int  |-> (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))
  **  ((( &( "da" ) )) # Int  |-> (((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ))
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cmp_polar_values_safety_wit_54 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((b_x - gx ) >= 0)) (PreH2 : ((b_y - gy ) = 0)) (PreH3 : ((b_y - gy ) <= 0)) (PreH4 : ((a_x - gx ) < 0)) (PreH5 : ((a_y - gy ) = 0)) (PreH6 : ((a_y - gy ) <= 0)) (PreH7 : ((-10000) <= gx)) (PreH8 : (gx <= 10000)) (PreH9 : ((-10000) <= gy)) (PreH10 : (gy <= 10000)) (PreH11 : ((-10000) <= a_x)) (PreH12 : (a_x <= 10000)) (PreH13 : ((-10000) <= a_y)) (PreH14 : (a_y <= 10000)) (PreH15 : ((-10000) <= b_x)) (PreH16 : (b_x <= 10000)) (PreH17 : ((-10000) <= b_y)) (PreH18 : (b_y <= 10000)),
  ((( &( "bh" ) )) # Int  |-> 1)
  **  ((( &( "ah" ) )) # Int  |-> 0)
  **  ((( &( "db" ) )) # Int  |-> (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))
  **  ((( &( "da" ) )) # Int  |-> (((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ))
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cmp_polar_values_safety_wit_55 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((b_x - gx ) >= 0)) (PreH2 : ((b_y - gy ) = 0)) (PreH3 : ((b_y - gy ) <= 0)) (PreH4 : ((a_y - gy ) <> 0)) (PreH5 : ((a_y - gy ) <= 0)) (PreH6 : ((-10000) <= gx)) (PreH7 : (gx <= 10000)) (PreH8 : ((-10000) <= gy)) (PreH9 : (gy <= 10000)) (PreH10 : ((-10000) <= a_x)) (PreH11 : (a_x <= 10000)) (PreH12 : ((-10000) <= a_y)) (PreH13 : (a_y <= 10000)) (PreH14 : ((-10000) <= b_x)) (PreH15 : (b_x <= 10000)) (PreH16 : ((-10000) <= b_y)) (PreH17 : (b_y <= 10000)),
  ((( &( "bh" ) )) # Int  |-> 1)
  **  ((( &( "ah" ) )) # Int  |-> 0)
  **  ((( &( "db" ) )) # Int  |-> (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))
  **  ((( &( "da" ) )) # Int  |-> (((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ))
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cmp_polar_values_safety_wit_56 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((b_y - gy ) > 0)) (PreH2 : ((a_y - gy ) > 0)) (PreH3 : ((-10000) <= gx)) (PreH4 : (gx <= 10000)) (PreH5 : ((-10000) <= gy)) (PreH6 : (gy <= 10000)) (PreH7 : ((-10000) <= a_x)) (PreH8 : (a_x <= 10000)) (PreH9 : ((-10000) <= a_y)) (PreH10 : (a_y <= 10000)) (PreH11 : ((-10000) <= b_x)) (PreH12 : (b_x <= 10000)) (PreH13 : ((-10000) <= b_y)) (PreH14 : (b_y <= 10000)),
  ((( &( "bh" ) )) # Int  |-> 1)
  **  ((( &( "ah" ) )) # Int  |-> 1)
  **  ((( &( "db" ) )) # Int  |-> (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))
  **  ((( &( "da" ) )) # Int  |-> (((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ))
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition cmp_polar_values_safety_wit_57 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((b_y - gy ) > 0)) (PreH2 : ((a_x - gx ) >= 0)) (PreH3 : ((a_y - gy ) = 0)) (PreH4 : ((a_y - gy ) <= 0)) (PreH5 : ((-10000) <= gx)) (PreH6 : (gx <= 10000)) (PreH7 : ((-10000) <= gy)) (PreH8 : (gy <= 10000)) (PreH9 : ((-10000) <= a_x)) (PreH10 : (a_x <= 10000)) (PreH11 : ((-10000) <= a_y)) (PreH12 : (a_y <= 10000)) (PreH13 : ((-10000) <= b_x)) (PreH14 : (b_x <= 10000)) (PreH15 : ((-10000) <= b_y)) (PreH16 : (b_y <= 10000)),
  ((( &( "bh" ) )) # Int  |-> 1)
  **  ((( &( "ah" ) )) # Int  |-> 1)
  **  ((( &( "db" ) )) # Int  |-> (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))
  **  ((( &( "da" ) )) # Int  |-> (((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ))
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition cmp_polar_values_safety_wit_58 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((b_x - gx ) >= 0)) (PreH2 : ((b_y - gy ) = 0)) (PreH3 : ((b_y - gy ) <= 0)) (PreH4 : ((a_y - gy ) > 0)) (PreH5 : ((-10000) <= gx)) (PreH6 : (gx <= 10000)) (PreH7 : ((-10000) <= gy)) (PreH8 : (gy <= 10000)) (PreH9 : ((-10000) <= a_x)) (PreH10 : (a_x <= 10000)) (PreH11 : ((-10000) <= a_y)) (PreH12 : (a_y <= 10000)) (PreH13 : ((-10000) <= b_x)) (PreH14 : (b_x <= 10000)) (PreH15 : ((-10000) <= b_y)) (PreH16 : (b_y <= 10000)),
  ((( &( "bh" ) )) # Int  |-> 1)
  **  ((( &( "ah" ) )) # Int  |-> 1)
  **  ((( &( "db" ) )) # Int  |-> (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))
  **  ((( &( "da" ) )) # Int  |-> (((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ))
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition cmp_polar_values_safety_wit_59 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((b_x - gx ) >= 0)) (PreH2 : ((b_y - gy ) = 0)) (PreH3 : ((b_y - gy ) <= 0)) (PreH4 : ((a_x - gx ) >= 0)) (PreH5 : ((a_y - gy ) = 0)) (PreH6 : ((a_y - gy ) <= 0)) (PreH7 : ((-10000) <= gx)) (PreH8 : (gx <= 10000)) (PreH9 : ((-10000) <= gy)) (PreH10 : (gy <= 10000)) (PreH11 : ((-10000) <= a_x)) (PreH12 : (a_x <= 10000)) (PreH13 : ((-10000) <= a_y)) (PreH14 : (a_y <= 10000)) (PreH15 : ((-10000) <= b_x)) (PreH16 : (b_x <= 10000)) (PreH17 : ((-10000) <= b_y)) (PreH18 : (b_y <= 10000)),
  ((( &( "bh" ) )) # Int  |-> 1)
  **  ((( &( "ah" ) )) # Int  |-> 1)
  **  ((( &( "db" ) )) # Int  |-> (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))
  **  ((( &( "da" ) )) # Int  |-> (((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ))
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition cmp_polar_values_safety_wit_60 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((b_x - gx ) < 0)) (PreH2 : ((b_y - gy ) = 0)) (PreH3 : ((b_y - gy ) <= 0)) (PreH4 : ((a_x - gx ) < 0)) (PreH5 : ((a_y - gy ) = 0)) (PreH6 : ((a_y - gy ) <= 0)) (PreH7 : ((-10000) <= gx)) (PreH8 : (gx <= 10000)) (PreH9 : ((-10000) <= gy)) (PreH10 : (gy <= 10000)) (PreH11 : ((-10000) <= a_x)) (PreH12 : (a_x <= 10000)) (PreH13 : ((-10000) <= a_y)) (PreH14 : (a_y <= 10000)) (PreH15 : ((-10000) <= b_x)) (PreH16 : (b_x <= 10000)) (PreH17 : ((-10000) <= b_y)) (PreH18 : (b_y <= 10000)),
  ((( &( "bh" ) )) # Int  |-> 0)
  **  ((( &( "ah" ) )) # Int  |-> 0)
  **  ((( &( "db" ) )) # Int  |-> (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))
  **  ((( &( "da" ) )) # Int  |-> (((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ))
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition cmp_polar_values_safety_wit_61 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((b_x - gx ) < 0)) (PreH2 : ((b_y - gy ) = 0)) (PreH3 : ((b_y - gy ) <= 0)) (PreH4 : ((a_y - gy ) <> 0)) (PreH5 : ((a_y - gy ) <= 0)) (PreH6 : ((-10000) <= gx)) (PreH7 : (gx <= 10000)) (PreH8 : ((-10000) <= gy)) (PreH9 : (gy <= 10000)) (PreH10 : ((-10000) <= a_x)) (PreH11 : (a_x <= 10000)) (PreH12 : ((-10000) <= a_y)) (PreH13 : (a_y <= 10000)) (PreH14 : ((-10000) <= b_x)) (PreH15 : (b_x <= 10000)) (PreH16 : ((-10000) <= b_y)) (PreH17 : (b_y <= 10000)),
  ((( &( "bh" ) )) # Int  |-> 0)
  **  ((( &( "ah" ) )) # Int  |-> 0)
  **  ((( &( "db" ) )) # Int  |-> (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))
  **  ((( &( "da" ) )) # Int  |-> (((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ))
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition cmp_polar_values_safety_wit_62 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((b_y - gy ) <> 0)) (PreH2 : ((b_y - gy ) <= 0)) (PreH3 : ((a_x - gx ) < 0)) (PreH4 : ((a_y - gy ) = 0)) (PreH5 : ((a_y - gy ) <= 0)) (PreH6 : ((-10000) <= gx)) (PreH7 : (gx <= 10000)) (PreH8 : ((-10000) <= gy)) (PreH9 : (gy <= 10000)) (PreH10 : ((-10000) <= a_x)) (PreH11 : (a_x <= 10000)) (PreH12 : ((-10000) <= a_y)) (PreH13 : (a_y <= 10000)) (PreH14 : ((-10000) <= b_x)) (PreH15 : (b_x <= 10000)) (PreH16 : ((-10000) <= b_y)) (PreH17 : (b_y <= 10000)),
  ((( &( "bh" ) )) # Int  |-> 0)
  **  ((( &( "ah" ) )) # Int  |-> 0)
  **  ((( &( "db" ) )) # Int  |-> (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))
  **  ((( &( "da" ) )) # Int  |-> (((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ))
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition cmp_polar_values_safety_wit_63 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((b_y - gy ) <> 0)) (PreH2 : ((b_y - gy ) <= 0)) (PreH3 : ((a_y - gy ) <> 0)) (PreH4 : ((a_y - gy ) <= 0)) (PreH5 : ((-10000) <= gx)) (PreH6 : (gx <= 10000)) (PreH7 : ((-10000) <= gy)) (PreH8 : (gy <= 10000)) (PreH9 : ((-10000) <= a_x)) (PreH10 : (a_x <= 10000)) (PreH11 : ((-10000) <= a_y)) (PreH12 : (a_y <= 10000)) (PreH13 : ((-10000) <= b_x)) (PreH14 : (b_x <= 10000)) (PreH15 : ((-10000) <= b_y)) (PreH16 : (b_y <= 10000)),
  ((( &( "bh" ) )) # Int  |-> 0)
  **  ((( &( "ah" ) )) # Int  |-> 0)
  **  ((( &( "db" ) )) # Int  |-> (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))
  **  ((( &( "da" ) )) # Int  |-> (((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ))
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition cmp_polar_values_safety_wit_64 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) > 0)) (PreH2 : ((b_x - gx ) >= 0)) (PreH3 : ((b_y - gy ) = 0)) (PreH4 : ((b_y - gy ) <= 0)) (PreH5 : ((a_y - gy ) > 0)) (PreH6 : ((-10000) <= gx)) (PreH7 : (gx <= 10000)) (PreH8 : ((-10000) <= gy)) (PreH9 : (gy <= 10000)) (PreH10 : ((-10000) <= a_x)) (PreH11 : (a_x <= 10000)) (PreH12 : ((-10000) <= a_y)) (PreH13 : (a_y <= 10000)) (PreH14 : ((-10000) <= b_x)) (PreH15 : (b_x <= 10000)) (PreH16 : ((-10000) <= b_y)) (PreH17 : (b_y <= 10000)),
  ((( &( "bh" ) )) # Int  |-> 1)
  **  ((( &( "ah" ) )) # Int  |-> 1)
  **  ((( &( "db" ) )) # Int  |-> (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))
  **  ((( &( "da" ) )) # Int  |-> (((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ))
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ False ”
.

Definition cmp_polar_values_safety_wit_65 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) > 0)) (PreH2 : ((b_x - gx ) >= 0)) (PreH3 : ((b_y - gy ) = 0)) (PreH4 : ((b_y - gy ) <= 0)) (PreH5 : ((a_x - gx ) >= 0)) (PreH6 : ((a_y - gy ) = 0)) (PreH7 : ((a_y - gy ) <= 0)) (PreH8 : ((-10000) <= gx)) (PreH9 : (gx <= 10000)) (PreH10 : ((-10000) <= gy)) (PreH11 : (gy <= 10000)) (PreH12 : ((-10000) <= a_x)) (PreH13 : (a_x <= 10000)) (PreH14 : ((-10000) <= a_y)) (PreH15 : (a_y <= 10000)) (PreH16 : ((-10000) <= b_x)) (PreH17 : (b_x <= 10000)) (PreH18 : ((-10000) <= b_y)) (PreH19 : (b_y <= 10000)),
  ((( &( "bh" ) )) # Int  |-> 1)
  **  ((( &( "ah" ) )) # Int  |-> 1)
  **  ((( &( "db" ) )) # Int  |-> (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))
  **  ((( &( "da" ) )) # Int  |-> (((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ))
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ False ”
.

Definition cmp_polar_values_safety_wit_66 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) > 0)) (PreH2 : ((b_x - gx ) < 0)) (PreH3 : ((b_y - gy ) = 0)) (PreH4 : ((b_y - gy ) <= 0)) (PreH5 : ((a_x - gx ) < 0)) (PreH6 : ((a_y - gy ) = 0)) (PreH7 : ((a_y - gy ) <= 0)) (PreH8 : ((-10000) <= gx)) (PreH9 : (gx <= 10000)) (PreH10 : ((-10000) <= gy)) (PreH11 : (gy <= 10000)) (PreH12 : ((-10000) <= a_x)) (PreH13 : (a_x <= 10000)) (PreH14 : ((-10000) <= a_y)) (PreH15 : (a_y <= 10000)) (PreH16 : ((-10000) <= b_x)) (PreH17 : (b_x <= 10000)) (PreH18 : ((-10000) <= b_y)) (PreH19 : (b_y <= 10000)),
  ((( &( "bh" ) )) # Int  |-> 0)
  **  ((( &( "ah" ) )) # Int  |-> 0)
  **  ((( &( "db" ) )) # Int  |-> (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))
  **  ((( &( "da" ) )) # Int  |-> (((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ))
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ False ”
.

Definition cmp_polar_values_safety_wit_67 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) > 0)) (PreH2 : ((b_x - gx ) < 0)) (PreH3 : ((b_y - gy ) = 0)) (PreH4 : ((b_y - gy ) <= 0)) (PreH5 : ((a_y - gy ) <> 0)) (PreH6 : ((a_y - gy ) <= 0)) (PreH7 : ((-10000) <= gx)) (PreH8 : (gx <= 10000)) (PreH9 : ((-10000) <= gy)) (PreH10 : (gy <= 10000)) (PreH11 : ((-10000) <= a_x)) (PreH12 : (a_x <= 10000)) (PreH13 : ((-10000) <= a_y)) (PreH14 : (a_y <= 10000)) (PreH15 : ((-10000) <= b_x)) (PreH16 : (b_x <= 10000)) (PreH17 : ((-10000) <= b_y)) (PreH18 : (b_y <= 10000)),
  ((( &( "bh" ) )) # Int  |-> 0)
  **  ((( &( "ah" ) )) # Int  |-> 0)
  **  ((( &( "db" ) )) # Int  |-> (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))
  **  ((( &( "da" ) )) # Int  |-> (((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ))
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ False ”
.

Definition cmp_polar_values_safety_wit_68 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH2 : ((b_y - gy ) <> 0)) (PreH3 : ((b_y - gy ) <= 0)) (PreH4 : ((a_x - gx ) < 0)) (PreH5 : ((a_y - gy ) = 0)) (PreH6 : ((a_y - gy ) <= 0)) (PreH7 : ((-10000) <= gx)) (PreH8 : (gx <= 10000)) (PreH9 : ((-10000) <= gy)) (PreH10 : (gy <= 10000)) (PreH11 : ((-10000) <= a_x)) (PreH12 : (a_x <= 10000)) (PreH13 : ((-10000) <= a_y)) (PreH14 : (a_y <= 10000)) (PreH15 : ((-10000) <= b_x)) (PreH16 : (b_x <= 10000)) (PreH17 : ((-10000) <= b_y)) (PreH18 : (b_y <= 10000)),
  ((( &( "bh" ) )) # Int  |-> 0)
  **  ((( &( "ah" ) )) # Int  |-> 0)
  **  ((( &( "db" ) )) # Int  |-> (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))
  **  ((( &( "da" ) )) # Int  |-> (((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ))
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ False ”
.

Definition cmp_polar_values_safety_wit_69 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) > 0)) (PreH2 : ((b_y - gy ) <> 0)) (PreH3 : ((b_y - gy ) <= 0)) (PreH4 : ((a_y - gy ) <> 0)) (PreH5 : ((a_y - gy ) <= 0)) (PreH6 : ((-10000) <= gx)) (PreH7 : (gx <= 10000)) (PreH8 : ((-10000) <= gy)) (PreH9 : (gy <= 10000)) (PreH10 : ((-10000) <= a_x)) (PreH11 : (a_x <= 10000)) (PreH12 : ((-10000) <= a_y)) (PreH13 : (a_y <= 10000)) (PreH14 : ((-10000) <= b_x)) (PreH15 : (b_x <= 10000)) (PreH16 : ((-10000) <= b_y)) (PreH17 : (b_y <= 10000)),
  ((( &( "bh" ) )) # Int  |-> 0)
  **  ((( &( "ah" ) )) # Int  |-> 0)
  **  ((( &( "db" ) )) # Int  |-> (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))
  **  ((( &( "da" ) )) # Int  |-> (((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ))
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (1 <> (INT_MIN)) ”
.

Definition cmp_polar_values_safety_wit_70 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) > 0)) (PreH2 : ((b_y - gy ) <> 0)) (PreH3 : ((b_y - gy ) <= 0)) (PreH4 : ((a_x - gx ) < 0)) (PreH5 : ((a_y - gy ) = 0)) (PreH6 : ((a_y - gy ) <= 0)) (PreH7 : ((-10000) <= gx)) (PreH8 : (gx <= 10000)) (PreH9 : ((-10000) <= gy)) (PreH10 : (gy <= 10000)) (PreH11 : ((-10000) <= a_x)) (PreH12 : (a_x <= 10000)) (PreH13 : ((-10000) <= a_y)) (PreH14 : (a_y <= 10000)) (PreH15 : ((-10000) <= b_x)) (PreH16 : (b_x <= 10000)) (PreH17 : ((-10000) <= b_y)) (PreH18 : (b_y <= 10000)),
  ((( &( "bh" ) )) # Int  |-> 0)
  **  ((( &( "ah" ) )) # Int  |-> 0)
  **  ((( &( "db" ) )) # Int  |-> (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))
  **  ((( &( "da" ) )) # Int  |-> (((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ))
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (1 <> (INT_MIN)) ”
.

Definition cmp_polar_values_safety_wit_71 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) > 0)) (PreH2 : ((b_y - gy ) > 0)) (PreH3 : ((a_x - gx ) >= 0)) (PreH4 : ((a_y - gy ) = 0)) (PreH5 : ((a_y - gy ) <= 0)) (PreH6 : ((-10000) <= gx)) (PreH7 : (gx <= 10000)) (PreH8 : ((-10000) <= gy)) (PreH9 : (gy <= 10000)) (PreH10 : ((-10000) <= a_x)) (PreH11 : (a_x <= 10000)) (PreH12 : ((-10000) <= a_y)) (PreH13 : (a_y <= 10000)) (PreH14 : ((-10000) <= b_x)) (PreH15 : (b_x <= 10000)) (PreH16 : ((-10000) <= b_y)) (PreH17 : (b_y <= 10000)),
  ((( &( "bh" ) )) # Int  |-> 1)
  **  ((( &( "ah" ) )) # Int  |-> 1)
  **  ((( &( "db" ) )) # Int  |-> (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))
  **  ((( &( "da" ) )) # Int  |-> (((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ))
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (1 <> (INT_MIN)) ”
.

Definition cmp_polar_values_safety_wit_72 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) > 0)) (PreH2 : ((b_y - gy ) > 0)) (PreH3 : ((a_y - gy ) > 0)) (PreH4 : ((-10000) <= gx)) (PreH5 : (gx <= 10000)) (PreH6 : ((-10000) <= gy)) (PreH7 : (gy <= 10000)) (PreH8 : ((-10000) <= a_x)) (PreH9 : (a_x <= 10000)) (PreH10 : ((-10000) <= a_y)) (PreH11 : (a_y <= 10000)) (PreH12 : ((-10000) <= b_x)) (PreH13 : (b_x <= 10000)) (PreH14 : ((-10000) <= b_y)) (PreH15 : (b_y <= 10000)),
  ((( &( "bh" ) )) # Int  |-> 1)
  **  ((( &( "ah" ) )) # Int  |-> 1)
  **  ((( &( "db" ) )) # Int  |-> (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))
  **  ((( &( "da" ) )) # Int  |-> (((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ))
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (1 <> (INT_MIN)) ”
.

Definition cmp_polar_values_safety_wit_73 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) > 0)) (PreH2 : ((b_y - gy ) > 0)) (PreH3 : ((a_y - gy ) > 0)) (PreH4 : ((-10000) <= gx)) (PreH5 : (gx <= 10000)) (PreH6 : ((-10000) <= gy)) (PreH7 : (gy <= 10000)) (PreH8 : ((-10000) <= a_x)) (PreH9 : (a_x <= 10000)) (PreH10 : ((-10000) <= a_y)) (PreH11 : (a_y <= 10000)) (PreH12 : ((-10000) <= b_x)) (PreH13 : (b_x <= 10000)) (PreH14 : ((-10000) <= b_y)) (PreH15 : (b_y <= 10000)),
  ((( &( "bh" ) )) # Int  |-> 1)
  **  ((( &( "ah" ) )) # Int  |-> 1)
  **  ((( &( "db" ) )) # Int  |-> (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))
  **  ((( &( "da" ) )) # Int  |-> (((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ))
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cmp_polar_values_safety_wit_74 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) > 0)) (PreH2 : ((b_y - gy ) > 0)) (PreH3 : ((a_x - gx ) >= 0)) (PreH4 : ((a_y - gy ) = 0)) (PreH5 : ((a_y - gy ) <= 0)) (PreH6 : ((-10000) <= gx)) (PreH7 : (gx <= 10000)) (PreH8 : ((-10000) <= gy)) (PreH9 : (gy <= 10000)) (PreH10 : ((-10000) <= a_x)) (PreH11 : (a_x <= 10000)) (PreH12 : ((-10000) <= a_y)) (PreH13 : (a_y <= 10000)) (PreH14 : ((-10000) <= b_x)) (PreH15 : (b_x <= 10000)) (PreH16 : ((-10000) <= b_y)) (PreH17 : (b_y <= 10000)),
  ((( &( "bh" ) )) # Int  |-> 1)
  **  ((( &( "ah" ) )) # Int  |-> 1)
  **  ((( &( "db" ) )) # Int  |-> (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))
  **  ((( &( "da" ) )) # Int  |-> (((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ))
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cmp_polar_values_safety_wit_75 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) > 0)) (PreH2 : ((b_y - gy ) <> 0)) (PreH3 : ((b_y - gy ) <= 0)) (PreH4 : ((a_x - gx ) < 0)) (PreH5 : ((a_y - gy ) = 0)) (PreH6 : ((a_y - gy ) <= 0)) (PreH7 : ((-10000) <= gx)) (PreH8 : (gx <= 10000)) (PreH9 : ((-10000) <= gy)) (PreH10 : (gy <= 10000)) (PreH11 : ((-10000) <= a_x)) (PreH12 : (a_x <= 10000)) (PreH13 : ((-10000) <= a_y)) (PreH14 : (a_y <= 10000)) (PreH15 : ((-10000) <= b_x)) (PreH16 : (b_x <= 10000)) (PreH17 : ((-10000) <= b_y)) (PreH18 : (b_y <= 10000)),
  ((( &( "bh" ) )) # Int  |-> 0)
  **  ((( &( "ah" ) )) # Int  |-> 0)
  **  ((( &( "db" ) )) # Int  |-> (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))
  **  ((( &( "da" ) )) # Int  |-> (((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ))
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cmp_polar_values_safety_wit_76 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) > 0)) (PreH2 : ((b_y - gy ) <> 0)) (PreH3 : ((b_y - gy ) <= 0)) (PreH4 : ((a_y - gy ) <> 0)) (PreH5 : ((a_y - gy ) <= 0)) (PreH6 : ((-10000) <= gx)) (PreH7 : (gx <= 10000)) (PreH8 : ((-10000) <= gy)) (PreH9 : (gy <= 10000)) (PreH10 : ((-10000) <= a_x)) (PreH11 : (a_x <= 10000)) (PreH12 : ((-10000) <= a_y)) (PreH13 : (a_y <= 10000)) (PreH14 : ((-10000) <= b_x)) (PreH15 : (b_x <= 10000)) (PreH16 : ((-10000) <= b_y)) (PreH17 : (b_y <= 10000)),
  ((( &( "bh" ) )) # Int  |-> 0)
  **  ((( &( "ah" ) )) # Int  |-> 0)
  **  ((( &( "db" ) )) # Int  |-> (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))
  **  ((( &( "da" ) )) # Int  |-> (((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ))
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cmp_polar_values_safety_wit_77 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH2 : ((b_y - gy ) > 0)) (PreH3 : ((a_y - gy ) > 0)) (PreH4 : ((-10000) <= gx)) (PreH5 : (gx <= 10000)) (PreH6 : ((-10000) <= gy)) (PreH7 : (gy <= 10000)) (PreH8 : ((-10000) <= a_x)) (PreH9 : (a_x <= 10000)) (PreH10 : ((-10000) <= a_y)) (PreH11 : (a_y <= 10000)) (PreH12 : ((-10000) <= b_x)) (PreH13 : (b_x <= 10000)) (PreH14 : ((-10000) <= b_y)) (PreH15 : (b_y <= 10000)),
  ((( &( "bh" ) )) # Int  |-> 1)
  **  ((( &( "ah" ) )) # Int  |-> 1)
  **  ((( &( "db" ) )) # Int  |-> (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))
  **  ((( &( "da" ) )) # Int  |-> (((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ))
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition cmp_polar_values_safety_wit_78 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH2 : ((b_y - gy ) > 0)) (PreH3 : ((a_x - gx ) >= 0)) (PreH4 : ((a_y - gy ) = 0)) (PreH5 : ((a_y - gy ) <= 0)) (PreH6 : ((-10000) <= gx)) (PreH7 : (gx <= 10000)) (PreH8 : ((-10000) <= gy)) (PreH9 : (gy <= 10000)) (PreH10 : ((-10000) <= a_x)) (PreH11 : (a_x <= 10000)) (PreH12 : ((-10000) <= a_y)) (PreH13 : (a_y <= 10000)) (PreH14 : ((-10000) <= b_x)) (PreH15 : (b_x <= 10000)) (PreH16 : ((-10000) <= b_y)) (PreH17 : (b_y <= 10000)),
  ((( &( "bh" ) )) # Int  |-> 1)
  **  ((( &( "ah" ) )) # Int  |-> 1)
  **  ((( &( "db" ) )) # Int  |-> (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))
  **  ((( &( "da" ) )) # Int  |-> (((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ))
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition cmp_polar_values_safety_wit_79 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH2 : ((b_x - gx ) >= 0)) (PreH3 : ((b_y - gy ) = 0)) (PreH4 : ((b_y - gy ) <= 0)) (PreH5 : ((a_y - gy ) > 0)) (PreH6 : ((-10000) <= gx)) (PreH7 : (gx <= 10000)) (PreH8 : ((-10000) <= gy)) (PreH9 : (gy <= 10000)) (PreH10 : ((-10000) <= a_x)) (PreH11 : (a_x <= 10000)) (PreH12 : ((-10000) <= a_y)) (PreH13 : (a_y <= 10000)) (PreH14 : ((-10000) <= b_x)) (PreH15 : (b_x <= 10000)) (PreH16 : ((-10000) <= b_y)) (PreH17 : (b_y <= 10000)),
  ((( &( "bh" ) )) # Int  |-> 1)
  **  ((( &( "ah" ) )) # Int  |-> 1)
  **  ((( &( "db" ) )) # Int  |-> (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))
  **  ((( &( "da" ) )) # Int  |-> (((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ))
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition cmp_polar_values_safety_wit_80 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH2 : ((b_x - gx ) >= 0)) (PreH3 : ((b_y - gy ) = 0)) (PreH4 : ((b_y - gy ) <= 0)) (PreH5 : ((a_x - gx ) >= 0)) (PreH6 : ((a_y - gy ) = 0)) (PreH7 : ((a_y - gy ) <= 0)) (PreH8 : ((-10000) <= gx)) (PreH9 : (gx <= 10000)) (PreH10 : ((-10000) <= gy)) (PreH11 : (gy <= 10000)) (PreH12 : ((-10000) <= a_x)) (PreH13 : (a_x <= 10000)) (PreH14 : ((-10000) <= a_y)) (PreH15 : (a_y <= 10000)) (PreH16 : ((-10000) <= b_x)) (PreH17 : (b_x <= 10000)) (PreH18 : ((-10000) <= b_y)) (PreH19 : (b_y <= 10000)),
  ((( &( "bh" ) )) # Int  |-> 1)
  **  ((( &( "ah" ) )) # Int  |-> 1)
  **  ((( &( "db" ) )) # Int  |-> (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))
  **  ((( &( "da" ) )) # Int  |-> (((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ))
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition cmp_polar_values_safety_wit_81 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH2 : ((b_x - gx ) < 0)) (PreH3 : ((b_y - gy ) = 0)) (PreH4 : ((b_y - gy ) <= 0)) (PreH5 : ((a_x - gx ) < 0)) (PreH6 : ((a_y - gy ) = 0)) (PreH7 : ((a_y - gy ) <= 0)) (PreH8 : ((-10000) <= gx)) (PreH9 : (gx <= 10000)) (PreH10 : ((-10000) <= gy)) (PreH11 : (gy <= 10000)) (PreH12 : ((-10000) <= a_x)) (PreH13 : (a_x <= 10000)) (PreH14 : ((-10000) <= a_y)) (PreH15 : (a_y <= 10000)) (PreH16 : ((-10000) <= b_x)) (PreH17 : (b_x <= 10000)) (PreH18 : ((-10000) <= b_y)) (PreH19 : (b_y <= 10000)),
  ((( &( "bh" ) )) # Int  |-> 0)
  **  ((( &( "ah" ) )) # Int  |-> 0)
  **  ((( &( "db" ) )) # Int  |-> (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))
  **  ((( &( "da" ) )) # Int  |-> (((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ))
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition cmp_polar_values_safety_wit_82 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH2 : ((b_x - gx ) < 0)) (PreH3 : ((b_y - gy ) = 0)) (PreH4 : ((b_y - gy ) <= 0)) (PreH5 : ((a_y - gy ) <> 0)) (PreH6 : ((a_y - gy ) <= 0)) (PreH7 : ((-10000) <= gx)) (PreH8 : (gx <= 10000)) (PreH9 : ((-10000) <= gy)) (PreH10 : (gy <= 10000)) (PreH11 : ((-10000) <= a_x)) (PreH12 : (a_x <= 10000)) (PreH13 : ((-10000) <= a_y)) (PreH14 : (a_y <= 10000)) (PreH15 : ((-10000) <= b_x)) (PreH16 : (b_x <= 10000)) (PreH17 : ((-10000) <= b_y)) (PreH18 : (b_y <= 10000)),
  ((( &( "bh" ) )) # Int  |-> 0)
  **  ((( &( "ah" ) )) # Int  |-> 0)
  **  ((( &( "db" ) )) # Int  |-> (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))
  **  ((( &( "da" ) )) # Int  |-> (((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ))
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition cmp_polar_values_safety_wit_83 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH2 : ((b_y - gy ) <> 0)) (PreH3 : ((b_y - gy ) <= 0)) (PreH4 : ((a_y - gy ) <> 0)) (PreH5 : ((a_y - gy ) <= 0)) (PreH6 : ((-10000) <= gx)) (PreH7 : (gx <= 10000)) (PreH8 : ((-10000) <= gy)) (PreH9 : (gy <= 10000)) (PreH10 : ((-10000) <= a_x)) (PreH11 : (a_x <= 10000)) (PreH12 : ((-10000) <= a_y)) (PreH13 : (a_y <= 10000)) (PreH14 : ((-10000) <= b_x)) (PreH15 : (b_x <= 10000)) (PreH16 : ((-10000) <= b_y)) (PreH17 : (b_y <= 10000)),
  ((( &( "bh" ) )) # Int  |-> 0)
  **  ((( &( "ah" ) )) # Int  |-> 0)
  **  ((( &( "db" ) )) # Int  |-> (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))
  **  ((( &( "da" ) )) # Int  |-> (((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ))
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition cmp_polar_values_safety_wit_84 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) < 0)) (PreH2 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH3 : ((b_y - gy ) > 0)) (PreH4 : ((a_x - gx ) >= 0)) (PreH5 : ((a_y - gy ) = 0)) (PreH6 : ((a_y - gy ) <= 0)) (PreH7 : ((-10000) <= gx)) (PreH8 : (gx <= 10000)) (PreH9 : ((-10000) <= gy)) (PreH10 : (gy <= 10000)) (PreH11 : ((-10000) <= a_x)) (PreH12 : (a_x <= 10000)) (PreH13 : ((-10000) <= a_y)) (PreH14 : (a_y <= 10000)) (PreH15 : ((-10000) <= b_x)) (PreH16 : (b_x <= 10000)) (PreH17 : ((-10000) <= b_y)) (PreH18 : (b_y <= 10000)),
  ((( &( "bh" ) )) # Int  |-> 1)
  **  ((( &( "ah" ) )) # Int  |-> 1)
  **  ((( &( "db" ) )) # Int  |-> (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))
  **  ((( &( "da" ) )) # Int  |-> (((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ))
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ False ”
.

Definition cmp_polar_values_safety_wit_85 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) < 0)) (PreH2 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH3 : ((b_x - gx ) >= 0)) (PreH4 : ((b_y - gy ) = 0)) (PreH5 : ((b_y - gy ) <= 0)) (PreH6 : ((a_x - gx ) >= 0)) (PreH7 : ((a_y - gy ) = 0)) (PreH8 : ((a_y - gy ) <= 0)) (PreH9 : ((-10000) <= gx)) (PreH10 : (gx <= 10000)) (PreH11 : ((-10000) <= gy)) (PreH12 : (gy <= 10000)) (PreH13 : ((-10000) <= a_x)) (PreH14 : (a_x <= 10000)) (PreH15 : ((-10000) <= a_y)) (PreH16 : (a_y <= 10000)) (PreH17 : ((-10000) <= b_x)) (PreH18 : (b_x <= 10000)) (PreH19 : ((-10000) <= b_y)) (PreH20 : (b_y <= 10000)),
  ((( &( "bh" ) )) # Int  |-> 1)
  **  ((( &( "ah" ) )) # Int  |-> 1)
  **  ((( &( "db" ) )) # Int  |-> (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))
  **  ((( &( "da" ) )) # Int  |-> (((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ))
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ False ”
.

Definition cmp_polar_values_safety_wit_86 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) < 0)) (PreH2 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH3 : ((b_x - gx ) < 0)) (PreH4 : ((b_y - gy ) = 0)) (PreH5 : ((b_y - gy ) <= 0)) (PreH6 : ((a_x - gx ) < 0)) (PreH7 : ((a_y - gy ) = 0)) (PreH8 : ((a_y - gy ) <= 0)) (PreH9 : ((-10000) <= gx)) (PreH10 : (gx <= 10000)) (PreH11 : ((-10000) <= gy)) (PreH12 : (gy <= 10000)) (PreH13 : ((-10000) <= a_x)) (PreH14 : (a_x <= 10000)) (PreH15 : ((-10000) <= a_y)) (PreH16 : (a_y <= 10000)) (PreH17 : ((-10000) <= b_x)) (PreH18 : (b_x <= 10000)) (PreH19 : ((-10000) <= b_y)) (PreH20 : (b_y <= 10000)),
  ((( &( "bh" ) )) # Int  |-> 0)
  **  ((( &( "ah" ) )) # Int  |-> 0)
  **  ((( &( "db" ) )) # Int  |-> (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))
  **  ((( &( "da" ) )) # Int  |-> (((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ))
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ False ”
.

Definition cmp_polar_values_safety_wit_87 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH2 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH3 : ((b_x - gx ) < 0)) (PreH4 : ((b_y - gy ) = 0)) (PreH5 : ((b_y - gy ) <= 0)) (PreH6 : ((a_y - gy ) <> 0)) (PreH7 : ((a_y - gy ) <= 0)) (PreH8 : ((-10000) <= gx)) (PreH9 : (gx <= 10000)) (PreH10 : ((-10000) <= gy)) (PreH11 : (gy <= 10000)) (PreH12 : ((-10000) <= a_x)) (PreH13 : (a_x <= 10000)) (PreH14 : ((-10000) <= a_y)) (PreH15 : (a_y <= 10000)) (PreH16 : ((-10000) <= b_x)) (PreH17 : (b_x <= 10000)) (PreH18 : ((-10000) <= b_y)) (PreH19 : (b_y <= 10000)),
  ((( &( "bh" ) )) # Int  |-> 0)
  **  ((( &( "ah" ) )) # Int  |-> 0)
  **  ((( &( "db" ) )) # Int  |-> (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))
  **  ((( &( "da" ) )) # Int  |-> (((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ))
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ False ”
.

Definition cmp_polar_values_safety_wit_88 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) < 0)) (PreH2 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH3 : ((b_y - gy ) > 0)) (PreH4 : ((a_y - gy ) > 0)) (PreH5 : ((-10000) <= gx)) (PreH6 : (gx <= 10000)) (PreH7 : ((-10000) <= gy)) (PreH8 : (gy <= 10000)) (PreH9 : ((-10000) <= a_x)) (PreH10 : (a_x <= 10000)) (PreH11 : ((-10000) <= a_y)) (PreH12 : (a_y <= 10000)) (PreH13 : ((-10000) <= b_x)) (PreH14 : (b_x <= 10000)) (PreH15 : ((-10000) <= b_y)) (PreH16 : (b_y <= 10000)),
  ((( &( "bh" ) )) # Int  |-> 1)
  **  ((( &( "ah" ) )) # Int  |-> 1)
  **  ((( &( "db" ) )) # Int  |-> (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))
  **  ((( &( "da" ) )) # Int  |-> (((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ))
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cmp_polar_values_safety_wit_89 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) < 0)) (PreH2 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH3 : ((b_x - gx ) >= 0)) (PreH4 : ((b_y - gy ) = 0)) (PreH5 : ((b_y - gy ) <= 0)) (PreH6 : ((a_y - gy ) > 0)) (PreH7 : ((-10000) <= gx)) (PreH8 : (gx <= 10000)) (PreH9 : ((-10000) <= gy)) (PreH10 : (gy <= 10000)) (PreH11 : ((-10000) <= a_x)) (PreH12 : (a_x <= 10000)) (PreH13 : ((-10000) <= a_y)) (PreH14 : (a_y <= 10000)) (PreH15 : ((-10000) <= b_x)) (PreH16 : (b_x <= 10000)) (PreH17 : ((-10000) <= b_y)) (PreH18 : (b_y <= 10000)),
  ((( &( "bh" ) )) # Int  |-> 1)
  **  ((( &( "ah" ) )) # Int  |-> 1)
  **  ((( &( "db" ) )) # Int  |-> (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))
  **  ((( &( "da" ) )) # Int  |-> (((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ))
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cmp_polar_values_safety_wit_90 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) < 0)) (PreH2 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH3 : ((b_x - gx ) < 0)) (PreH4 : ((b_y - gy ) = 0)) (PreH5 : ((b_y - gy ) <= 0)) (PreH6 : ((a_y - gy ) <> 0)) (PreH7 : ((a_y - gy ) <= 0)) (PreH8 : ((-10000) <= gx)) (PreH9 : (gx <= 10000)) (PreH10 : ((-10000) <= gy)) (PreH11 : (gy <= 10000)) (PreH12 : ((-10000) <= a_x)) (PreH13 : (a_x <= 10000)) (PreH14 : ((-10000) <= a_y)) (PreH15 : (a_y <= 10000)) (PreH16 : ((-10000) <= b_x)) (PreH17 : (b_x <= 10000)) (PreH18 : ((-10000) <= b_y)) (PreH19 : (b_y <= 10000)),
  ((( &( "bh" ) )) # Int  |-> 0)
  **  ((( &( "ah" ) )) # Int  |-> 0)
  **  ((( &( "db" ) )) # Int  |-> (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))
  **  ((( &( "da" ) )) # Int  |-> (((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ))
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cmp_polar_values_safety_wit_91 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) < 0)) (PreH2 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH3 : ((b_y - gy ) <> 0)) (PreH4 : ((b_y - gy ) <= 0)) (PreH5 : ((a_y - gy ) <> 0)) (PreH6 : ((a_y - gy ) <= 0)) (PreH7 : ((-10000) <= gx)) (PreH8 : (gx <= 10000)) (PreH9 : ((-10000) <= gy)) (PreH10 : (gy <= 10000)) (PreH11 : ((-10000) <= a_x)) (PreH12 : (a_x <= 10000)) (PreH13 : ((-10000) <= a_y)) (PreH14 : (a_y <= 10000)) (PreH15 : ((-10000) <= b_x)) (PreH16 : (b_x <= 10000)) (PreH17 : ((-10000) <= b_y)) (PreH18 : (b_y <= 10000)),
  ((( &( "bh" ) )) # Int  |-> 0)
  **  ((( &( "ah" ) )) # Int  |-> 0)
  **  ((( &( "db" ) )) # Int  |-> (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))
  **  ((( &( "da" ) )) # Int  |-> (((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ))
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cmp_polar_values_safety_wit_92 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) < (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH2 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH3 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH4 : ((b_y - gy ) <> 0)) (PreH5 : ((b_y - gy ) <= 0)) (PreH6 : ((a_y - gy ) <> 0)) (PreH7 : ((a_y - gy ) <= 0)) (PreH8 : ((-10000) <= gx)) (PreH9 : (gx <= 10000)) (PreH10 : ((-10000) <= gy)) (PreH11 : (gy <= 10000)) (PreH12 : ((-10000) <= a_x)) (PreH13 : (a_x <= 10000)) (PreH14 : ((-10000) <= a_y)) (PreH15 : (a_y <= 10000)) (PreH16 : ((-10000) <= b_x)) (PreH17 : (b_x <= 10000)) (PreH18 : ((-10000) <= b_y)) (PreH19 : (b_y <= 10000)),
  ((( &( "bh" ) )) # Int  |-> 0)
  **  ((( &( "ah" ) )) # Int  |-> 0)
  **  ((( &( "db" ) )) # Int  |-> (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))
  **  ((( &( "da" ) )) # Int  |-> (((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ))
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (1 <> (INT_MIN)) ”
.

Definition cmp_polar_values_safety_wit_93 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) < (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH2 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH3 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH4 : ((b_x - gx ) < 0)) (PreH5 : ((b_y - gy ) = 0)) (PreH6 : ((b_y - gy ) <= 0)) (PreH7 : ((a_x - gx ) < 0)) (PreH8 : ((a_y - gy ) = 0)) (PreH9 : ((a_y - gy ) <= 0)) (PreH10 : ((-10000) <= gx)) (PreH11 : (gx <= 10000)) (PreH12 : ((-10000) <= gy)) (PreH13 : (gy <= 10000)) (PreH14 : ((-10000) <= a_x)) (PreH15 : (a_x <= 10000)) (PreH16 : ((-10000) <= a_y)) (PreH17 : (a_y <= 10000)) (PreH18 : ((-10000) <= b_x)) (PreH19 : (b_x <= 10000)) (PreH20 : ((-10000) <= b_y)) (PreH21 : (b_y <= 10000)),
  ((( &( "bh" ) )) # Int  |-> 0)
  **  ((( &( "ah" ) )) # Int  |-> 0)
  **  ((( &( "db" ) )) # Int  |-> (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))
  **  ((( &( "da" ) )) # Int  |-> (((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ))
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (1 <> (INT_MIN)) ”
.

Definition cmp_polar_values_safety_wit_94 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) < (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH2 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH3 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH4 : ((b_x - gx ) >= 0)) (PreH5 : ((b_y - gy ) = 0)) (PreH6 : ((b_y - gy ) <= 0)) (PreH7 : ((a_x - gx ) >= 0)) (PreH8 : ((a_y - gy ) = 0)) (PreH9 : ((a_y - gy ) <= 0)) (PreH10 : ((-10000) <= gx)) (PreH11 : (gx <= 10000)) (PreH12 : ((-10000) <= gy)) (PreH13 : (gy <= 10000)) (PreH14 : ((-10000) <= a_x)) (PreH15 : (a_x <= 10000)) (PreH16 : ((-10000) <= a_y)) (PreH17 : (a_y <= 10000)) (PreH18 : ((-10000) <= b_x)) (PreH19 : (b_x <= 10000)) (PreH20 : ((-10000) <= b_y)) (PreH21 : (b_y <= 10000)),
  ((( &( "bh" ) )) # Int  |-> 1)
  **  ((( &( "ah" ) )) # Int  |-> 1)
  **  ((( &( "db" ) )) # Int  |-> (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))
  **  ((( &( "da" ) )) # Int  |-> (((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ))
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (1 <> (INT_MIN)) ”
.

Definition cmp_polar_values_safety_wit_95 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) < (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH2 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH3 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH4 : ((b_x - gx ) >= 0)) (PreH5 : ((b_y - gy ) = 0)) (PreH6 : ((b_y - gy ) <= 0)) (PreH7 : ((a_y - gy ) > 0)) (PreH8 : ((-10000) <= gx)) (PreH9 : (gx <= 10000)) (PreH10 : ((-10000) <= gy)) (PreH11 : (gy <= 10000)) (PreH12 : ((-10000) <= a_x)) (PreH13 : (a_x <= 10000)) (PreH14 : ((-10000) <= a_y)) (PreH15 : (a_y <= 10000)) (PreH16 : ((-10000) <= b_x)) (PreH17 : (b_x <= 10000)) (PreH18 : ((-10000) <= b_y)) (PreH19 : (b_y <= 10000)),
  ((( &( "bh" ) )) # Int  |-> 1)
  **  ((( &( "ah" ) )) # Int  |-> 1)
  **  ((( &( "db" ) )) # Int  |-> (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))
  **  ((( &( "da" ) )) # Int  |-> (((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ))
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (1 <> (INT_MIN)) ”
.

Definition cmp_polar_values_safety_wit_96 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) < (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH2 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH3 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH4 : ((b_y - gy ) > 0)) (PreH5 : ((a_x - gx ) >= 0)) (PreH6 : ((a_y - gy ) = 0)) (PreH7 : ((a_y - gy ) <= 0)) (PreH8 : ((-10000) <= gx)) (PreH9 : (gx <= 10000)) (PreH10 : ((-10000) <= gy)) (PreH11 : (gy <= 10000)) (PreH12 : ((-10000) <= a_x)) (PreH13 : (a_x <= 10000)) (PreH14 : ((-10000) <= a_y)) (PreH15 : (a_y <= 10000)) (PreH16 : ((-10000) <= b_x)) (PreH17 : (b_x <= 10000)) (PreH18 : ((-10000) <= b_y)) (PreH19 : (b_y <= 10000)),
  ((( &( "bh" ) )) # Int  |-> 1)
  **  ((( &( "ah" ) )) # Int  |-> 1)
  **  ((( &( "db" ) )) # Int  |-> (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))
  **  ((( &( "da" ) )) # Int  |-> (((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ))
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (1 <> (INT_MIN)) ”
.

Definition cmp_polar_values_safety_wit_97 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) < (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH2 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH3 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH4 : ((b_y - gy ) > 0)) (PreH5 : ((a_y - gy ) > 0)) (PreH6 : ((-10000) <= gx)) (PreH7 : (gx <= 10000)) (PreH8 : ((-10000) <= gy)) (PreH9 : (gy <= 10000)) (PreH10 : ((-10000) <= a_x)) (PreH11 : (a_x <= 10000)) (PreH12 : ((-10000) <= a_y)) (PreH13 : (a_y <= 10000)) (PreH14 : ((-10000) <= b_x)) (PreH15 : (b_x <= 10000)) (PreH16 : ((-10000) <= b_y)) (PreH17 : (b_y <= 10000)),
  ((( &( "bh" ) )) # Int  |-> 1)
  **  ((( &( "ah" ) )) # Int  |-> 1)
  **  ((( &( "db" ) )) # Int  |-> (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))
  **  ((( &( "da" ) )) # Int  |-> (((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ))
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (1 <> (INT_MIN)) ”
.

Definition cmp_polar_values_safety_wit_98 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) < (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH2 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH3 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH4 : ((b_y - gy ) > 0)) (PreH5 : ((a_y - gy ) > 0)) (PreH6 : ((-10000) <= gx)) (PreH7 : (gx <= 10000)) (PreH8 : ((-10000) <= gy)) (PreH9 : (gy <= 10000)) (PreH10 : ((-10000) <= a_x)) (PreH11 : (a_x <= 10000)) (PreH12 : ((-10000) <= a_y)) (PreH13 : (a_y <= 10000)) (PreH14 : ((-10000) <= b_x)) (PreH15 : (b_x <= 10000)) (PreH16 : ((-10000) <= b_y)) (PreH17 : (b_y <= 10000)),
  ((( &( "bh" ) )) # Int  |-> 1)
  **  ((( &( "ah" ) )) # Int  |-> 1)
  **  ((( &( "db" ) )) # Int  |-> (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))
  **  ((( &( "da" ) )) # Int  |-> (((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ))
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cmp_polar_values_safety_wit_99 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) < (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH2 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH3 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH4 : ((b_y - gy ) > 0)) (PreH5 : ((a_x - gx ) >= 0)) (PreH6 : ((a_y - gy ) = 0)) (PreH7 : ((a_y - gy ) <= 0)) (PreH8 : ((-10000) <= gx)) (PreH9 : (gx <= 10000)) (PreH10 : ((-10000) <= gy)) (PreH11 : (gy <= 10000)) (PreH12 : ((-10000) <= a_x)) (PreH13 : (a_x <= 10000)) (PreH14 : ((-10000) <= a_y)) (PreH15 : (a_y <= 10000)) (PreH16 : ((-10000) <= b_x)) (PreH17 : (b_x <= 10000)) (PreH18 : ((-10000) <= b_y)) (PreH19 : (b_y <= 10000)),
  ((( &( "bh" ) )) # Int  |-> 1)
  **  ((( &( "ah" ) )) # Int  |-> 1)
  **  ((( &( "db" ) )) # Int  |-> (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))
  **  ((( &( "da" ) )) # Int  |-> (((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ))
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cmp_polar_values_safety_wit_100 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) < (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH2 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH3 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH4 : ((b_x - gx ) >= 0)) (PreH5 : ((b_y - gy ) = 0)) (PreH6 : ((b_y - gy ) <= 0)) (PreH7 : ((a_y - gy ) > 0)) (PreH8 : ((-10000) <= gx)) (PreH9 : (gx <= 10000)) (PreH10 : ((-10000) <= gy)) (PreH11 : (gy <= 10000)) (PreH12 : ((-10000) <= a_x)) (PreH13 : (a_x <= 10000)) (PreH14 : ((-10000) <= a_y)) (PreH15 : (a_y <= 10000)) (PreH16 : ((-10000) <= b_x)) (PreH17 : (b_x <= 10000)) (PreH18 : ((-10000) <= b_y)) (PreH19 : (b_y <= 10000)),
  ((( &( "bh" ) )) # Int  |-> 1)
  **  ((( &( "ah" ) )) # Int  |-> 1)
  **  ((( &( "db" ) )) # Int  |-> (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))
  **  ((( &( "da" ) )) # Int  |-> (((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ))
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cmp_polar_values_safety_wit_101 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) < (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH2 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH3 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH4 : ((b_x - gx ) >= 0)) (PreH5 : ((b_y - gy ) = 0)) (PreH6 : ((b_y - gy ) <= 0)) (PreH7 : ((a_x - gx ) >= 0)) (PreH8 : ((a_y - gy ) = 0)) (PreH9 : ((a_y - gy ) <= 0)) (PreH10 : ((-10000) <= gx)) (PreH11 : (gx <= 10000)) (PreH12 : ((-10000) <= gy)) (PreH13 : (gy <= 10000)) (PreH14 : ((-10000) <= a_x)) (PreH15 : (a_x <= 10000)) (PreH16 : ((-10000) <= a_y)) (PreH17 : (a_y <= 10000)) (PreH18 : ((-10000) <= b_x)) (PreH19 : (b_x <= 10000)) (PreH20 : ((-10000) <= b_y)) (PreH21 : (b_y <= 10000)),
  ((( &( "bh" ) )) # Int  |-> 1)
  **  ((( &( "ah" ) )) # Int  |-> 1)
  **  ((( &( "db" ) )) # Int  |-> (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))
  **  ((( &( "da" ) )) # Int  |-> (((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ))
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cmp_polar_values_safety_wit_102 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) < (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH2 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH3 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH4 : ((b_x - gx ) < 0)) (PreH5 : ((b_y - gy ) = 0)) (PreH6 : ((b_y - gy ) <= 0)) (PreH7 : ((a_x - gx ) < 0)) (PreH8 : ((a_y - gy ) = 0)) (PreH9 : ((a_y - gy ) <= 0)) (PreH10 : ((-10000) <= gx)) (PreH11 : (gx <= 10000)) (PreH12 : ((-10000) <= gy)) (PreH13 : (gy <= 10000)) (PreH14 : ((-10000) <= a_x)) (PreH15 : (a_x <= 10000)) (PreH16 : ((-10000) <= a_y)) (PreH17 : (a_y <= 10000)) (PreH18 : ((-10000) <= b_x)) (PreH19 : (b_x <= 10000)) (PreH20 : ((-10000) <= b_y)) (PreH21 : (b_y <= 10000)),
  ((( &( "bh" ) )) # Int  |-> 0)
  **  ((( &( "ah" ) )) # Int  |-> 0)
  **  ((( &( "db" ) )) # Int  |-> (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))
  **  ((( &( "da" ) )) # Int  |-> (((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ))
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cmp_polar_values_safety_wit_103 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) < (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH2 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH3 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH4 : ((b_y - gy ) <> 0)) (PreH5 : ((b_y - gy ) <= 0)) (PreH6 : ((a_y - gy ) <> 0)) (PreH7 : ((a_y - gy ) <= 0)) (PreH8 : ((-10000) <= gx)) (PreH9 : (gx <= 10000)) (PreH10 : ((-10000) <= gy)) (PreH11 : (gy <= 10000)) (PreH12 : ((-10000) <= a_x)) (PreH13 : (a_x <= 10000)) (PreH14 : ((-10000) <= a_y)) (PreH15 : (a_y <= 10000)) (PreH16 : ((-10000) <= b_x)) (PreH17 : (b_x <= 10000)) (PreH18 : ((-10000) <= b_y)) (PreH19 : (b_y <= 10000)),
  ((( &( "bh" ) )) # Int  |-> 0)
  **  ((( &( "ah" ) )) # Int  |-> 0)
  **  ((( &( "db" ) )) # Int  |-> (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))
  **  ((( &( "da" ) )) # Int  |-> (((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ))
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cmp_polar_values_safety_wit_104 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) > (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH2 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) >= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH3 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH4 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH5 : ((b_y - gy ) > 0)) (PreH6 : ((a_y - gy ) > 0)) (PreH7 : ((-10000) <= gx)) (PreH8 : (gx <= 10000)) (PreH9 : ((-10000) <= gy)) (PreH10 : (gy <= 10000)) (PreH11 : ((-10000) <= a_x)) (PreH12 : (a_x <= 10000)) (PreH13 : ((-10000) <= a_y)) (PreH14 : (a_y <= 10000)) (PreH15 : ((-10000) <= b_x)) (PreH16 : (b_x <= 10000)) (PreH17 : ((-10000) <= b_y)) (PreH18 : (b_y <= 10000)),
  ((( &( "bh" ) )) # Int  |-> 1)
  **  ((( &( "ah" ) )) # Int  |-> 1)
  **  ((( &( "db" ) )) # Int  |-> (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))
  **  ((( &( "da" ) )) # Int  |-> (((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ))
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cmp_polar_values_safety_wit_105 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) > (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH2 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) >= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH3 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH4 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH5 : ((b_y - gy ) > 0)) (PreH6 : ((a_x - gx ) >= 0)) (PreH7 : ((a_y - gy ) = 0)) (PreH8 : ((a_y - gy ) <= 0)) (PreH9 : ((-10000) <= gx)) (PreH10 : (gx <= 10000)) (PreH11 : ((-10000) <= gy)) (PreH12 : (gy <= 10000)) (PreH13 : ((-10000) <= a_x)) (PreH14 : (a_x <= 10000)) (PreH15 : ((-10000) <= a_y)) (PreH16 : (a_y <= 10000)) (PreH17 : ((-10000) <= b_x)) (PreH18 : (b_x <= 10000)) (PreH19 : ((-10000) <= b_y)) (PreH20 : (b_y <= 10000)),
  ((( &( "bh" ) )) # Int  |-> 1)
  **  ((( &( "ah" ) )) # Int  |-> 1)
  **  ((( &( "db" ) )) # Int  |-> (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))
  **  ((( &( "da" ) )) # Int  |-> (((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ))
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cmp_polar_values_safety_wit_106 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) > (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH2 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) >= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH3 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH4 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH5 : ((b_x - gx ) >= 0)) (PreH6 : ((b_y - gy ) = 0)) (PreH7 : ((b_y - gy ) <= 0)) (PreH8 : ((a_y - gy ) > 0)) (PreH9 : ((-10000) <= gx)) (PreH10 : (gx <= 10000)) (PreH11 : ((-10000) <= gy)) (PreH12 : (gy <= 10000)) (PreH13 : ((-10000) <= a_x)) (PreH14 : (a_x <= 10000)) (PreH15 : ((-10000) <= a_y)) (PreH16 : (a_y <= 10000)) (PreH17 : ((-10000) <= b_x)) (PreH18 : (b_x <= 10000)) (PreH19 : ((-10000) <= b_y)) (PreH20 : (b_y <= 10000)),
  ((( &( "bh" ) )) # Int  |-> 1)
  **  ((( &( "ah" ) )) # Int  |-> 1)
  **  ((( &( "db" ) )) # Int  |-> (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))
  **  ((( &( "da" ) )) # Int  |-> (((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ))
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cmp_polar_values_safety_wit_107 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) > (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH2 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) >= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH3 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH4 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH5 : ((b_x - gx ) >= 0)) (PreH6 : ((b_y - gy ) = 0)) (PreH7 : ((b_y - gy ) <= 0)) (PreH8 : ((a_x - gx ) >= 0)) (PreH9 : ((a_y - gy ) = 0)) (PreH10 : ((a_y - gy ) <= 0)) (PreH11 : ((-10000) <= gx)) (PreH12 : (gx <= 10000)) (PreH13 : ((-10000) <= gy)) (PreH14 : (gy <= 10000)) (PreH15 : ((-10000) <= a_x)) (PreH16 : (a_x <= 10000)) (PreH17 : ((-10000) <= a_y)) (PreH18 : (a_y <= 10000)) (PreH19 : ((-10000) <= b_x)) (PreH20 : (b_x <= 10000)) (PreH21 : ((-10000) <= b_y)) (PreH22 : (b_y <= 10000)),
  ((( &( "bh" ) )) # Int  |-> 1)
  **  ((( &( "ah" ) )) # Int  |-> 1)
  **  ((( &( "db" ) )) # Int  |-> (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))
  **  ((( &( "da" ) )) # Int  |-> (((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ))
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cmp_polar_values_safety_wit_108 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) > (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH2 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) >= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH3 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH4 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH5 : ((b_x - gx ) < 0)) (PreH6 : ((b_y - gy ) = 0)) (PreH7 : ((b_y - gy ) <= 0)) (PreH8 : ((a_x - gx ) < 0)) (PreH9 : ((a_y - gy ) = 0)) (PreH10 : ((a_y - gy ) <= 0)) (PreH11 : ((-10000) <= gx)) (PreH12 : (gx <= 10000)) (PreH13 : ((-10000) <= gy)) (PreH14 : (gy <= 10000)) (PreH15 : ((-10000) <= a_x)) (PreH16 : (a_x <= 10000)) (PreH17 : ((-10000) <= a_y)) (PreH18 : (a_y <= 10000)) (PreH19 : ((-10000) <= b_x)) (PreH20 : (b_x <= 10000)) (PreH21 : ((-10000) <= b_y)) (PreH22 : (b_y <= 10000)),
  ((( &( "bh" ) )) # Int  |-> 0)
  **  ((( &( "ah" ) )) # Int  |-> 0)
  **  ((( &( "db" ) )) # Int  |-> (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))
  **  ((( &( "da" ) )) # Int  |-> (((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ))
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cmp_polar_values_safety_wit_109 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) > (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH2 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) >= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH3 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH4 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH5 : ((b_y - gy ) <> 0)) (PreH6 : ((b_y - gy ) <= 0)) (PreH7 : ((a_y - gy ) <> 0)) (PreH8 : ((a_y - gy ) <= 0)) (PreH9 : ((-10000) <= gx)) (PreH10 : (gx <= 10000)) (PreH11 : ((-10000) <= gy)) (PreH12 : (gy <= 10000)) (PreH13 : ((-10000) <= a_x)) (PreH14 : (a_x <= 10000)) (PreH15 : ((-10000) <= a_y)) (PreH16 : (a_y <= 10000)) (PreH17 : ((-10000) <= b_x)) (PreH18 : (b_x <= 10000)) (PreH19 : ((-10000) <= b_y)) (PreH20 : (b_y <= 10000)),
  ((( &( "bh" ) )) # Int  |-> 0)
  **  ((( &( "ah" ) )) # Int  |-> 0)
  **  ((( &( "db" ) )) # Int  |-> (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))
  **  ((( &( "da" ) )) # Int  |-> (((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ))
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cmp_polar_values_safety_wit_110 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_x < b_x)) (PreH2 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) <= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH3 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) >= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH4 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH5 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH6 : ((b_y - gy ) <> 0)) (PreH7 : ((b_y - gy ) <= 0)) (PreH8 : ((a_y - gy ) <> 0)) (PreH9 : ((a_y - gy ) <= 0)) (PreH10 : ((-10000) <= gx)) (PreH11 : (gx <= 10000)) (PreH12 : ((-10000) <= gy)) (PreH13 : (gy <= 10000)) (PreH14 : ((-10000) <= a_x)) (PreH15 : (a_x <= 10000)) (PreH16 : ((-10000) <= a_y)) (PreH17 : (a_y <= 10000)) (PreH18 : ((-10000) <= b_x)) (PreH19 : (b_x <= 10000)) (PreH20 : ((-10000) <= b_y)) (PreH21 : (b_y <= 10000)),
  ((( &( "bh" ) )) # Int  |-> 0)
  **  ((( &( "ah" ) )) # Int  |-> 0)
  **  ((( &( "db" ) )) # Int  |-> (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))
  **  ((( &( "da" ) )) # Int  |-> (((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ))
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (1 <> (INT_MIN)) ”
.

Definition cmp_polar_values_safety_wit_111 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_x < b_x)) (PreH2 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) <= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH3 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) >= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH4 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH5 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH6 : ((b_x - gx ) < 0)) (PreH7 : ((b_y - gy ) = 0)) (PreH8 : ((b_y - gy ) <= 0)) (PreH9 : ((a_x - gx ) < 0)) (PreH10 : ((a_y - gy ) = 0)) (PreH11 : ((a_y - gy ) <= 0)) (PreH12 : ((-10000) <= gx)) (PreH13 : (gx <= 10000)) (PreH14 : ((-10000) <= gy)) (PreH15 : (gy <= 10000)) (PreH16 : ((-10000) <= a_x)) (PreH17 : (a_x <= 10000)) (PreH18 : ((-10000) <= a_y)) (PreH19 : (a_y <= 10000)) (PreH20 : ((-10000) <= b_x)) (PreH21 : (b_x <= 10000)) (PreH22 : ((-10000) <= b_y)) (PreH23 : (b_y <= 10000)),
  ((( &( "bh" ) )) # Int  |-> 0)
  **  ((( &( "ah" ) )) # Int  |-> 0)
  **  ((( &( "db" ) )) # Int  |-> (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))
  **  ((( &( "da" ) )) # Int  |-> (((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ))
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (1 <> (INT_MIN)) ”
.

Definition cmp_polar_values_safety_wit_112 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_x < b_x)) (PreH2 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) <= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH3 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) >= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH4 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH5 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH6 : ((b_x - gx ) >= 0)) (PreH7 : ((b_y - gy ) = 0)) (PreH8 : ((b_y - gy ) <= 0)) (PreH9 : ((a_x - gx ) >= 0)) (PreH10 : ((a_y - gy ) = 0)) (PreH11 : ((a_y - gy ) <= 0)) (PreH12 : ((-10000) <= gx)) (PreH13 : (gx <= 10000)) (PreH14 : ((-10000) <= gy)) (PreH15 : (gy <= 10000)) (PreH16 : ((-10000) <= a_x)) (PreH17 : (a_x <= 10000)) (PreH18 : ((-10000) <= a_y)) (PreH19 : (a_y <= 10000)) (PreH20 : ((-10000) <= b_x)) (PreH21 : (b_x <= 10000)) (PreH22 : ((-10000) <= b_y)) (PreH23 : (b_y <= 10000)),
  ((( &( "bh" ) )) # Int  |-> 1)
  **  ((( &( "ah" ) )) # Int  |-> 1)
  **  ((( &( "db" ) )) # Int  |-> (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))
  **  ((( &( "da" ) )) # Int  |-> (((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ))
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (1 <> (INT_MIN)) ”
.

Definition cmp_polar_values_safety_wit_113 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_x < b_x)) (PreH2 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) <= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH3 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) >= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH4 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH5 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH6 : ((b_x - gx ) >= 0)) (PreH7 : ((b_y - gy ) = 0)) (PreH8 : ((b_y - gy ) <= 0)) (PreH9 : ((a_y - gy ) > 0)) (PreH10 : ((-10000) <= gx)) (PreH11 : (gx <= 10000)) (PreH12 : ((-10000) <= gy)) (PreH13 : (gy <= 10000)) (PreH14 : ((-10000) <= a_x)) (PreH15 : (a_x <= 10000)) (PreH16 : ((-10000) <= a_y)) (PreH17 : (a_y <= 10000)) (PreH18 : ((-10000) <= b_x)) (PreH19 : (b_x <= 10000)) (PreH20 : ((-10000) <= b_y)) (PreH21 : (b_y <= 10000)),
  ((( &( "bh" ) )) # Int  |-> 1)
  **  ((( &( "ah" ) )) # Int  |-> 1)
  **  ((( &( "db" ) )) # Int  |-> (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))
  **  ((( &( "da" ) )) # Int  |-> (((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ))
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (1 <> (INT_MIN)) ”
.

Definition cmp_polar_values_safety_wit_114 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_x < b_x)) (PreH2 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) <= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH3 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) >= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH4 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH5 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH6 : ((b_y - gy ) > 0)) (PreH7 : ((a_x - gx ) >= 0)) (PreH8 : ((a_y - gy ) = 0)) (PreH9 : ((a_y - gy ) <= 0)) (PreH10 : ((-10000) <= gx)) (PreH11 : (gx <= 10000)) (PreH12 : ((-10000) <= gy)) (PreH13 : (gy <= 10000)) (PreH14 : ((-10000) <= a_x)) (PreH15 : (a_x <= 10000)) (PreH16 : ((-10000) <= a_y)) (PreH17 : (a_y <= 10000)) (PreH18 : ((-10000) <= b_x)) (PreH19 : (b_x <= 10000)) (PreH20 : ((-10000) <= b_y)) (PreH21 : (b_y <= 10000)),
  ((( &( "bh" ) )) # Int  |-> 1)
  **  ((( &( "ah" ) )) # Int  |-> 1)
  **  ((( &( "db" ) )) # Int  |-> (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))
  **  ((( &( "da" ) )) # Int  |-> (((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ))
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (1 <> (INT_MIN)) ”
.

Definition cmp_polar_values_safety_wit_115 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_x < b_x)) (PreH2 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) <= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH3 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) >= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH4 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH5 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH6 : ((b_y - gy ) > 0)) (PreH7 : ((a_y - gy ) > 0)) (PreH8 : ((-10000) <= gx)) (PreH9 : (gx <= 10000)) (PreH10 : ((-10000) <= gy)) (PreH11 : (gy <= 10000)) (PreH12 : ((-10000) <= a_x)) (PreH13 : (a_x <= 10000)) (PreH14 : ((-10000) <= a_y)) (PreH15 : (a_y <= 10000)) (PreH16 : ((-10000) <= b_x)) (PreH17 : (b_x <= 10000)) (PreH18 : ((-10000) <= b_y)) (PreH19 : (b_y <= 10000)),
  ((( &( "bh" ) )) # Int  |-> 1)
  **  ((( &( "ah" ) )) # Int  |-> 1)
  **  ((( &( "db" ) )) # Int  |-> (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))
  **  ((( &( "da" ) )) # Int  |-> (((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ))
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (1 <> (INT_MIN)) ”
.

Definition cmp_polar_values_safety_wit_116 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_x < b_x)) (PreH2 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) <= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH3 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) >= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH4 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH5 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH6 : ((b_y - gy ) > 0)) (PreH7 : ((a_y - gy ) > 0)) (PreH8 : ((-10000) <= gx)) (PreH9 : (gx <= 10000)) (PreH10 : ((-10000) <= gy)) (PreH11 : (gy <= 10000)) (PreH12 : ((-10000) <= a_x)) (PreH13 : (a_x <= 10000)) (PreH14 : ((-10000) <= a_y)) (PreH15 : (a_y <= 10000)) (PreH16 : ((-10000) <= b_x)) (PreH17 : (b_x <= 10000)) (PreH18 : ((-10000) <= b_y)) (PreH19 : (b_y <= 10000)),
  ((( &( "bh" ) )) # Int  |-> 1)
  **  ((( &( "ah" ) )) # Int  |-> 1)
  **  ((( &( "db" ) )) # Int  |-> (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))
  **  ((( &( "da" ) )) # Int  |-> (((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ))
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cmp_polar_values_safety_wit_117 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_x < b_x)) (PreH2 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) <= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH3 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) >= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH4 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH5 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH6 : ((b_y - gy ) > 0)) (PreH7 : ((a_x - gx ) >= 0)) (PreH8 : ((a_y - gy ) = 0)) (PreH9 : ((a_y - gy ) <= 0)) (PreH10 : ((-10000) <= gx)) (PreH11 : (gx <= 10000)) (PreH12 : ((-10000) <= gy)) (PreH13 : (gy <= 10000)) (PreH14 : ((-10000) <= a_x)) (PreH15 : (a_x <= 10000)) (PreH16 : ((-10000) <= a_y)) (PreH17 : (a_y <= 10000)) (PreH18 : ((-10000) <= b_x)) (PreH19 : (b_x <= 10000)) (PreH20 : ((-10000) <= b_y)) (PreH21 : (b_y <= 10000)),
  ((( &( "bh" ) )) # Int  |-> 1)
  **  ((( &( "ah" ) )) # Int  |-> 1)
  **  ((( &( "db" ) )) # Int  |-> (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))
  **  ((( &( "da" ) )) # Int  |-> (((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ))
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cmp_polar_values_safety_wit_118 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_x < b_x)) (PreH2 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) <= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH3 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) >= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH4 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH5 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH6 : ((b_x - gx ) >= 0)) (PreH7 : ((b_y - gy ) = 0)) (PreH8 : ((b_y - gy ) <= 0)) (PreH9 : ((a_y - gy ) > 0)) (PreH10 : ((-10000) <= gx)) (PreH11 : (gx <= 10000)) (PreH12 : ((-10000) <= gy)) (PreH13 : (gy <= 10000)) (PreH14 : ((-10000) <= a_x)) (PreH15 : (a_x <= 10000)) (PreH16 : ((-10000) <= a_y)) (PreH17 : (a_y <= 10000)) (PreH18 : ((-10000) <= b_x)) (PreH19 : (b_x <= 10000)) (PreH20 : ((-10000) <= b_y)) (PreH21 : (b_y <= 10000)),
  ((( &( "bh" ) )) # Int  |-> 1)
  **  ((( &( "ah" ) )) # Int  |-> 1)
  **  ((( &( "db" ) )) # Int  |-> (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))
  **  ((( &( "da" ) )) # Int  |-> (((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ))
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cmp_polar_values_safety_wit_119 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_x < b_x)) (PreH2 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) <= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH3 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) >= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH4 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH5 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH6 : ((b_x - gx ) >= 0)) (PreH7 : ((b_y - gy ) = 0)) (PreH8 : ((b_y - gy ) <= 0)) (PreH9 : ((a_x - gx ) >= 0)) (PreH10 : ((a_y - gy ) = 0)) (PreH11 : ((a_y - gy ) <= 0)) (PreH12 : ((-10000) <= gx)) (PreH13 : (gx <= 10000)) (PreH14 : ((-10000) <= gy)) (PreH15 : (gy <= 10000)) (PreH16 : ((-10000) <= a_x)) (PreH17 : (a_x <= 10000)) (PreH18 : ((-10000) <= a_y)) (PreH19 : (a_y <= 10000)) (PreH20 : ((-10000) <= b_x)) (PreH21 : (b_x <= 10000)) (PreH22 : ((-10000) <= b_y)) (PreH23 : (b_y <= 10000)),
  ((( &( "bh" ) )) # Int  |-> 1)
  **  ((( &( "ah" ) )) # Int  |-> 1)
  **  ((( &( "db" ) )) # Int  |-> (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))
  **  ((( &( "da" ) )) # Int  |-> (((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ))
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cmp_polar_values_safety_wit_120 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_x < b_x)) (PreH2 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) <= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH3 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) >= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH4 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH5 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH6 : ((b_x - gx ) < 0)) (PreH7 : ((b_y - gy ) = 0)) (PreH8 : ((b_y - gy ) <= 0)) (PreH9 : ((a_x - gx ) < 0)) (PreH10 : ((a_y - gy ) = 0)) (PreH11 : ((a_y - gy ) <= 0)) (PreH12 : ((-10000) <= gx)) (PreH13 : (gx <= 10000)) (PreH14 : ((-10000) <= gy)) (PreH15 : (gy <= 10000)) (PreH16 : ((-10000) <= a_x)) (PreH17 : (a_x <= 10000)) (PreH18 : ((-10000) <= a_y)) (PreH19 : (a_y <= 10000)) (PreH20 : ((-10000) <= b_x)) (PreH21 : (b_x <= 10000)) (PreH22 : ((-10000) <= b_y)) (PreH23 : (b_y <= 10000)),
  ((( &( "bh" ) )) # Int  |-> 0)
  **  ((( &( "ah" ) )) # Int  |-> 0)
  **  ((( &( "db" ) )) # Int  |-> (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))
  **  ((( &( "da" ) )) # Int  |-> (((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ))
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cmp_polar_values_safety_wit_121 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_x < b_x)) (PreH2 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) <= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH3 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) >= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH4 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH5 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH6 : ((b_y - gy ) <> 0)) (PreH7 : ((b_y - gy ) <= 0)) (PreH8 : ((a_y - gy ) <> 0)) (PreH9 : ((a_y - gy ) <= 0)) (PreH10 : ((-10000) <= gx)) (PreH11 : (gx <= 10000)) (PreH12 : ((-10000) <= gy)) (PreH13 : (gy <= 10000)) (PreH14 : ((-10000) <= a_x)) (PreH15 : (a_x <= 10000)) (PreH16 : ((-10000) <= a_y)) (PreH17 : (a_y <= 10000)) (PreH18 : ((-10000) <= b_x)) (PreH19 : (b_x <= 10000)) (PreH20 : ((-10000) <= b_y)) (PreH21 : (b_y <= 10000)),
  ((( &( "bh" ) )) # Int  |-> 0)
  **  ((( &( "ah" ) )) # Int  |-> 0)
  **  ((( &( "db" ) )) # Int  |-> (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))
  **  ((( &( "da" ) )) # Int  |-> (((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ))
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cmp_polar_values_safety_wit_122 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_x > b_x)) (PreH2 : (a_x >= b_x)) (PreH3 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) <= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH4 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) >= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH5 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH6 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH7 : ((b_y - gy ) > 0)) (PreH8 : ((a_y - gy ) > 0)) (PreH9 : ((-10000) <= gx)) (PreH10 : (gx <= 10000)) (PreH11 : ((-10000) <= gy)) (PreH12 : (gy <= 10000)) (PreH13 : ((-10000) <= a_x)) (PreH14 : (a_x <= 10000)) (PreH15 : ((-10000) <= a_y)) (PreH16 : (a_y <= 10000)) (PreH17 : ((-10000) <= b_x)) (PreH18 : (b_x <= 10000)) (PreH19 : ((-10000) <= b_y)) (PreH20 : (b_y <= 10000)),
  ((( &( "bh" ) )) # Int  |-> 1)
  **  ((( &( "ah" ) )) # Int  |-> 1)
  **  ((( &( "db" ) )) # Int  |-> (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))
  **  ((( &( "da" ) )) # Int  |-> (((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ))
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cmp_polar_values_safety_wit_123 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_x > b_x)) (PreH2 : (a_x >= b_x)) (PreH3 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) <= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH4 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) >= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH5 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH6 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH7 : ((b_y - gy ) > 0)) (PreH8 : ((a_x - gx ) >= 0)) (PreH9 : ((a_y - gy ) = 0)) (PreH10 : ((a_y - gy ) <= 0)) (PreH11 : ((-10000) <= gx)) (PreH12 : (gx <= 10000)) (PreH13 : ((-10000) <= gy)) (PreH14 : (gy <= 10000)) (PreH15 : ((-10000) <= a_x)) (PreH16 : (a_x <= 10000)) (PreH17 : ((-10000) <= a_y)) (PreH18 : (a_y <= 10000)) (PreH19 : ((-10000) <= b_x)) (PreH20 : (b_x <= 10000)) (PreH21 : ((-10000) <= b_y)) (PreH22 : (b_y <= 10000)),
  ((( &( "bh" ) )) # Int  |-> 1)
  **  ((( &( "ah" ) )) # Int  |-> 1)
  **  ((( &( "db" ) )) # Int  |-> (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))
  **  ((( &( "da" ) )) # Int  |-> (((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ))
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cmp_polar_values_safety_wit_124 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_x > b_x)) (PreH2 : (a_x >= b_x)) (PreH3 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) <= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH4 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) >= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH5 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH6 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH7 : ((b_x - gx ) >= 0)) (PreH8 : ((b_y - gy ) = 0)) (PreH9 : ((b_y - gy ) <= 0)) (PreH10 : ((a_y - gy ) > 0)) (PreH11 : ((-10000) <= gx)) (PreH12 : (gx <= 10000)) (PreH13 : ((-10000) <= gy)) (PreH14 : (gy <= 10000)) (PreH15 : ((-10000) <= a_x)) (PreH16 : (a_x <= 10000)) (PreH17 : ((-10000) <= a_y)) (PreH18 : (a_y <= 10000)) (PreH19 : ((-10000) <= b_x)) (PreH20 : (b_x <= 10000)) (PreH21 : ((-10000) <= b_y)) (PreH22 : (b_y <= 10000)),
  ((( &( "bh" ) )) # Int  |-> 1)
  **  ((( &( "ah" ) )) # Int  |-> 1)
  **  ((( &( "db" ) )) # Int  |-> (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))
  **  ((( &( "da" ) )) # Int  |-> (((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ))
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cmp_polar_values_safety_wit_125 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_x > b_x)) (PreH2 : (a_x >= b_x)) (PreH3 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) <= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH4 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) >= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH5 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH6 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH7 : ((b_x - gx ) >= 0)) (PreH8 : ((b_y - gy ) = 0)) (PreH9 : ((b_y - gy ) <= 0)) (PreH10 : ((a_x - gx ) >= 0)) (PreH11 : ((a_y - gy ) = 0)) (PreH12 : ((a_y - gy ) <= 0)) (PreH13 : ((-10000) <= gx)) (PreH14 : (gx <= 10000)) (PreH15 : ((-10000) <= gy)) (PreH16 : (gy <= 10000)) (PreH17 : ((-10000) <= a_x)) (PreH18 : (a_x <= 10000)) (PreH19 : ((-10000) <= a_y)) (PreH20 : (a_y <= 10000)) (PreH21 : ((-10000) <= b_x)) (PreH22 : (b_x <= 10000)) (PreH23 : ((-10000) <= b_y)) (PreH24 : (b_y <= 10000)),
  ((( &( "bh" ) )) # Int  |-> 1)
  **  ((( &( "ah" ) )) # Int  |-> 1)
  **  ((( &( "db" ) )) # Int  |-> (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))
  **  ((( &( "da" ) )) # Int  |-> (((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ))
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cmp_polar_values_safety_wit_126 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_x > b_x)) (PreH2 : (a_x >= b_x)) (PreH3 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) <= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH4 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) >= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH5 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH6 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH7 : ((b_x - gx ) < 0)) (PreH8 : ((b_y - gy ) = 0)) (PreH9 : ((b_y - gy ) <= 0)) (PreH10 : ((a_x - gx ) < 0)) (PreH11 : ((a_y - gy ) = 0)) (PreH12 : ((a_y - gy ) <= 0)) (PreH13 : ((-10000) <= gx)) (PreH14 : (gx <= 10000)) (PreH15 : ((-10000) <= gy)) (PreH16 : (gy <= 10000)) (PreH17 : ((-10000) <= a_x)) (PreH18 : (a_x <= 10000)) (PreH19 : ((-10000) <= a_y)) (PreH20 : (a_y <= 10000)) (PreH21 : ((-10000) <= b_x)) (PreH22 : (b_x <= 10000)) (PreH23 : ((-10000) <= b_y)) (PreH24 : (b_y <= 10000)),
  ((( &( "bh" ) )) # Int  |-> 0)
  **  ((( &( "ah" ) )) # Int  |-> 0)
  **  ((( &( "db" ) )) # Int  |-> (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))
  **  ((( &( "da" ) )) # Int  |-> (((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ))
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cmp_polar_values_safety_wit_127 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_x > b_x)) (PreH2 : (a_x >= b_x)) (PreH3 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) <= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH4 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) >= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH5 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH6 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH7 : ((b_y - gy ) <> 0)) (PreH8 : ((b_y - gy ) <= 0)) (PreH9 : ((a_y - gy ) <> 0)) (PreH10 : ((a_y - gy ) <= 0)) (PreH11 : ((-10000) <= gx)) (PreH12 : (gx <= 10000)) (PreH13 : ((-10000) <= gy)) (PreH14 : (gy <= 10000)) (PreH15 : ((-10000) <= a_x)) (PreH16 : (a_x <= 10000)) (PreH17 : ((-10000) <= a_y)) (PreH18 : (a_y <= 10000)) (PreH19 : ((-10000) <= b_x)) (PreH20 : (b_x <= 10000)) (PreH21 : ((-10000) <= b_y)) (PreH22 : (b_y <= 10000)),
  ((( &( "bh" ) )) # Int  |-> 0)
  **  ((( &( "ah" ) )) # Int  |-> 0)
  **  ((( &( "db" ) )) # Int  |-> (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))
  **  ((( &( "da" ) )) # Int  |-> (((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ))
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cmp_polar_values_safety_wit_128 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_y >= b_y)) (PreH2 : (a_x <= b_x)) (PreH3 : (a_x >= b_x)) (PreH4 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) <= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH5 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) >= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH6 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH7 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH8 : ((b_y - gy ) > 0)) (PreH9 : ((a_x - gx ) >= 0)) (PreH10 : ((a_y - gy ) = 0)) (PreH11 : ((a_y - gy ) <= 0)) (PreH12 : ((-10000) <= gx)) (PreH13 : (gx <= 10000)) (PreH14 : ((-10000) <= gy)) (PreH15 : (gy <= 10000)) (PreH16 : ((-10000) <= a_x)) (PreH17 : (a_x <= 10000)) (PreH18 : ((-10000) <= a_y)) (PreH19 : (a_y <= 10000)) (PreH20 : ((-10000) <= b_x)) (PreH21 : (b_x <= 10000)) (PreH22 : ((-10000) <= b_y)) (PreH23 : (b_y <= 10000)),
  ((( &( "bh" ) )) # Int  |-> 1)
  **  ((( &( "ah" ) )) # Int  |-> 1)
  **  ((( &( "db" ) )) # Int  |-> (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))
  **  ((( &( "da" ) )) # Int  |-> (((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ))
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ False ”
.

Definition cmp_polar_values_safety_wit_129 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_y < b_y)) (PreH2 : (a_x <= b_x)) (PreH3 : (a_x >= b_x)) (PreH4 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) <= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH5 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) >= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH6 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH7 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH8 : ((b_x - gx ) >= 0)) (PreH9 : ((b_y - gy ) = 0)) (PreH10 : ((b_y - gy ) <= 0)) (PreH11 : ((a_y - gy ) > 0)) (PreH12 : ((-10000) <= gx)) (PreH13 : (gx <= 10000)) (PreH14 : ((-10000) <= gy)) (PreH15 : (gy <= 10000)) (PreH16 : ((-10000) <= a_x)) (PreH17 : (a_x <= 10000)) (PreH18 : ((-10000) <= a_y)) (PreH19 : (a_y <= 10000)) (PreH20 : ((-10000) <= b_x)) (PreH21 : (b_x <= 10000)) (PreH22 : ((-10000) <= b_y)) (PreH23 : (b_y <= 10000)),
  ((( &( "bh" ) )) # Int  |-> 1)
  **  ((( &( "ah" ) )) # Int  |-> 1)
  **  ((( &( "db" ) )) # Int  |-> (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))
  **  ((( &( "da" ) )) # Int  |-> (((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ))
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ False ”
.

Definition cmp_polar_values_safety_wit_130 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_y < b_y)) (PreH2 : (a_x <= b_x)) (PreH3 : (a_x >= b_x)) (PreH4 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) <= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH5 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) >= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH6 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH7 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH8 : ((b_x - gx ) >= 0)) (PreH9 : ((b_y - gy ) = 0)) (PreH10 : ((b_y - gy ) <= 0)) (PreH11 : ((a_x - gx ) >= 0)) (PreH12 : ((a_y - gy ) = 0)) (PreH13 : ((a_y - gy ) <= 0)) (PreH14 : ((-10000) <= gx)) (PreH15 : (gx <= 10000)) (PreH16 : ((-10000) <= gy)) (PreH17 : (gy <= 10000)) (PreH18 : ((-10000) <= a_x)) (PreH19 : (a_x <= 10000)) (PreH20 : ((-10000) <= a_y)) (PreH21 : (a_y <= 10000)) (PreH22 : ((-10000) <= b_x)) (PreH23 : (b_x <= 10000)) (PreH24 : ((-10000) <= b_y)) (PreH25 : (b_y <= 10000)),
  ((( &( "bh" ) )) # Int  |-> 1)
  **  ((( &( "ah" ) )) # Int  |-> 1)
  **  ((( &( "db" ) )) # Int  |-> (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))
  **  ((( &( "da" ) )) # Int  |-> (((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ))
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ False ”
.

Definition cmp_polar_values_safety_wit_131 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_y < b_y)) (PreH2 : (a_x <= b_x)) (PreH3 : (a_x >= b_x)) (PreH4 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) <= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH5 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) >= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH6 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH7 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH8 : ((b_x - gx ) < 0)) (PreH9 : ((b_y - gy ) = 0)) (PreH10 : ((b_y - gy ) <= 0)) (PreH11 : ((a_x - gx ) < 0)) (PreH12 : ((a_y - gy ) = 0)) (PreH13 : ((a_y - gy ) <= 0)) (PreH14 : ((-10000) <= gx)) (PreH15 : (gx <= 10000)) (PreH16 : ((-10000) <= gy)) (PreH17 : (gy <= 10000)) (PreH18 : ((-10000) <= a_x)) (PreH19 : (a_x <= 10000)) (PreH20 : ((-10000) <= a_y)) (PreH21 : (a_y <= 10000)) (PreH22 : ((-10000) <= b_x)) (PreH23 : (b_x <= 10000)) (PreH24 : ((-10000) <= b_y)) (PreH25 : (b_y <= 10000)),
  ((( &( "bh" ) )) # Int  |-> 0)
  **  ((( &( "ah" ) )) # Int  |-> 0)
  **  ((( &( "db" ) )) # Int  |-> (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))
  **  ((( &( "da" ) )) # Int  |-> (((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ))
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ False ”
.

Definition cmp_polar_values_safety_wit_132 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_y < b_y)) (PreH2 : (a_x <= b_x)) (PreH3 : (a_x >= b_x)) (PreH4 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) <= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH5 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) >= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH6 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH7 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH8 : ((b_y - gy ) <> 0)) (PreH9 : ((b_y - gy ) <= 0)) (PreH10 : ((a_y - gy ) <> 0)) (PreH11 : ((a_y - gy ) <= 0)) (PreH12 : ((-10000) <= gx)) (PreH13 : (gx <= 10000)) (PreH14 : ((-10000) <= gy)) (PreH15 : (gy <= 10000)) (PreH16 : ((-10000) <= a_x)) (PreH17 : (a_x <= 10000)) (PreH18 : ((-10000) <= a_y)) (PreH19 : (a_y <= 10000)) (PreH20 : ((-10000) <= b_x)) (PreH21 : (b_x <= 10000)) (PreH22 : ((-10000) <= b_y)) (PreH23 : (b_y <= 10000)),
  ((( &( "bh" ) )) # Int  |-> 0)
  **  ((( &( "ah" ) )) # Int  |-> 0)
  **  ((( &( "db" ) )) # Int  |-> (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))
  **  ((( &( "da" ) )) # Int  |-> (((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ))
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (1 <> (INT_MIN)) ”
.

Definition cmp_polar_values_safety_wit_133 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_y < b_y)) (PreH2 : (a_x <= b_x)) (PreH3 : (a_x >= b_x)) (PreH4 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) <= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH5 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) >= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH6 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH7 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH8 : ((b_y - gy ) > 0)) (PreH9 : ((a_x - gx ) >= 0)) (PreH10 : ((a_y - gy ) = 0)) (PreH11 : ((a_y - gy ) <= 0)) (PreH12 : ((-10000) <= gx)) (PreH13 : (gx <= 10000)) (PreH14 : ((-10000) <= gy)) (PreH15 : (gy <= 10000)) (PreH16 : ((-10000) <= a_x)) (PreH17 : (a_x <= 10000)) (PreH18 : ((-10000) <= a_y)) (PreH19 : (a_y <= 10000)) (PreH20 : ((-10000) <= b_x)) (PreH21 : (b_x <= 10000)) (PreH22 : ((-10000) <= b_y)) (PreH23 : (b_y <= 10000)),
  ((( &( "bh" ) )) # Int  |-> 1)
  **  ((( &( "ah" ) )) # Int  |-> 1)
  **  ((( &( "db" ) )) # Int  |-> (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))
  **  ((( &( "da" ) )) # Int  |-> (((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ))
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (1 <> (INT_MIN)) ”
.

Definition cmp_polar_values_safety_wit_134 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_y < b_y)) (PreH2 : (a_x <= b_x)) (PreH3 : (a_x >= b_x)) (PreH4 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) <= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH5 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) >= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH6 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH7 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH8 : ((b_y - gy ) > 0)) (PreH9 : ((a_y - gy ) > 0)) (PreH10 : ((-10000) <= gx)) (PreH11 : (gx <= 10000)) (PreH12 : ((-10000) <= gy)) (PreH13 : (gy <= 10000)) (PreH14 : ((-10000) <= a_x)) (PreH15 : (a_x <= 10000)) (PreH16 : ((-10000) <= a_y)) (PreH17 : (a_y <= 10000)) (PreH18 : ((-10000) <= b_x)) (PreH19 : (b_x <= 10000)) (PreH20 : ((-10000) <= b_y)) (PreH21 : (b_y <= 10000)),
  ((( &( "bh" ) )) # Int  |-> 1)
  **  ((( &( "ah" ) )) # Int  |-> 1)
  **  ((( &( "db" ) )) # Int  |-> (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))
  **  ((( &( "da" ) )) # Int  |-> (((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ))
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (1 <> (INT_MIN)) ”
.

Definition cmp_polar_values_safety_wit_135 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_y < b_y)) (PreH2 : (a_x <= b_x)) (PreH3 : (a_x >= b_x)) (PreH4 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) <= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH5 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) >= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH6 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH7 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH8 : ((b_y - gy ) > 0)) (PreH9 : ((a_y - gy ) > 0)) (PreH10 : ((-10000) <= gx)) (PreH11 : (gx <= 10000)) (PreH12 : ((-10000) <= gy)) (PreH13 : (gy <= 10000)) (PreH14 : ((-10000) <= a_x)) (PreH15 : (a_x <= 10000)) (PreH16 : ((-10000) <= a_y)) (PreH17 : (a_y <= 10000)) (PreH18 : ((-10000) <= b_x)) (PreH19 : (b_x <= 10000)) (PreH20 : ((-10000) <= b_y)) (PreH21 : (b_y <= 10000)),
  ((( &( "bh" ) )) # Int  |-> 1)
  **  ((( &( "ah" ) )) # Int  |-> 1)
  **  ((( &( "db" ) )) # Int  |-> (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))
  **  ((( &( "da" ) )) # Int  |-> (((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ))
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cmp_polar_values_safety_wit_136 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_y < b_y)) (PreH2 : (a_x <= b_x)) (PreH3 : (a_x >= b_x)) (PreH4 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) <= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH5 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) >= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH6 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH7 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH8 : ((b_y - gy ) > 0)) (PreH9 : ((a_x - gx ) >= 0)) (PreH10 : ((a_y - gy ) = 0)) (PreH11 : ((a_y - gy ) <= 0)) (PreH12 : ((-10000) <= gx)) (PreH13 : (gx <= 10000)) (PreH14 : ((-10000) <= gy)) (PreH15 : (gy <= 10000)) (PreH16 : ((-10000) <= a_x)) (PreH17 : (a_x <= 10000)) (PreH18 : ((-10000) <= a_y)) (PreH19 : (a_y <= 10000)) (PreH20 : ((-10000) <= b_x)) (PreH21 : (b_x <= 10000)) (PreH22 : ((-10000) <= b_y)) (PreH23 : (b_y <= 10000)),
  ((( &( "bh" ) )) # Int  |-> 1)
  **  ((( &( "ah" ) )) # Int  |-> 1)
  **  ((( &( "db" ) )) # Int  |-> (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))
  **  ((( &( "da" ) )) # Int  |-> (((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ))
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cmp_polar_values_safety_wit_137 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_y < b_y)) (PreH2 : (a_x <= b_x)) (PreH3 : (a_x >= b_x)) (PreH4 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) <= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH5 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) >= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH6 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH7 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH8 : ((b_y - gy ) <> 0)) (PreH9 : ((b_y - gy ) <= 0)) (PreH10 : ((a_y - gy ) <> 0)) (PreH11 : ((a_y - gy ) <= 0)) (PreH12 : ((-10000) <= gx)) (PreH13 : (gx <= 10000)) (PreH14 : ((-10000) <= gy)) (PreH15 : (gy <= 10000)) (PreH16 : ((-10000) <= a_x)) (PreH17 : (a_x <= 10000)) (PreH18 : ((-10000) <= a_y)) (PreH19 : (a_y <= 10000)) (PreH20 : ((-10000) <= b_x)) (PreH21 : (b_x <= 10000)) (PreH22 : ((-10000) <= b_y)) (PreH23 : (b_y <= 10000)),
  ((( &( "bh" ) )) # Int  |-> 0)
  **  ((( &( "ah" ) )) # Int  |-> 0)
  **  ((( &( "db" ) )) # Int  |-> (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))
  **  ((( &( "da" ) )) # Int  |-> (((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ))
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cmp_polar_values_safety_wit_138 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_y <= b_y)) (PreH2 : (a_y >= b_y)) (PreH3 : (a_x <= b_x)) (PreH4 : (a_x >= b_x)) (PreH5 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) <= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH6 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) >= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH7 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH8 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH9 : ((b_x - gx ) >= 0)) (PreH10 : ((b_y - gy ) = 0)) (PreH11 : ((b_y - gy ) <= 0)) (PreH12 : ((a_y - gy ) > 0)) (PreH13 : ((-10000) <= gx)) (PreH14 : (gx <= 10000)) (PreH15 : ((-10000) <= gy)) (PreH16 : (gy <= 10000)) (PreH17 : ((-10000) <= a_x)) (PreH18 : (a_x <= 10000)) (PreH19 : ((-10000) <= a_y)) (PreH20 : (a_y <= 10000)) (PreH21 : ((-10000) <= b_x)) (PreH22 : (b_x <= 10000)) (PreH23 : ((-10000) <= b_y)) (PreH24 : (b_y <= 10000)),
  ((( &( "bh" ) )) # Int  |-> 1)
  **  ((( &( "ah" ) )) # Int  |-> 1)
  **  ((( &( "db" ) )) # Int  |-> (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))
  **  ((( &( "da" ) )) # Int  |-> (((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ))
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ False ”
.

Definition cmp_polar_values_safety_wit_139 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_y > b_y)) (PreH2 : (a_y >= b_y)) (PreH3 : (a_x <= b_x)) (PreH4 : (a_x >= b_x)) (PreH5 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) <= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH6 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) >= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH7 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH8 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH9 : ((b_x - gx ) >= 0)) (PreH10 : ((b_y - gy ) = 0)) (PreH11 : ((b_y - gy ) <= 0)) (PreH12 : ((a_x - gx ) >= 0)) (PreH13 : ((a_y - gy ) = 0)) (PreH14 : ((a_y - gy ) <= 0)) (PreH15 : ((-10000) <= gx)) (PreH16 : (gx <= 10000)) (PreH17 : ((-10000) <= gy)) (PreH18 : (gy <= 10000)) (PreH19 : ((-10000) <= a_x)) (PreH20 : (a_x <= 10000)) (PreH21 : ((-10000) <= a_y)) (PreH22 : (a_y <= 10000)) (PreH23 : ((-10000) <= b_x)) (PreH24 : (b_x <= 10000)) (PreH25 : ((-10000) <= b_y)) (PreH26 : (b_y <= 10000)),
  ((( &( "bh" ) )) # Int  |-> 1)
  **  ((( &( "ah" ) )) # Int  |-> 1)
  **  ((( &( "db" ) )) # Int  |-> (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))
  **  ((( &( "da" ) )) # Int  |-> (((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ))
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ False ”
.

Definition cmp_polar_values_safety_wit_140 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_y > b_y)) (PreH2 : (a_y >= b_y)) (PreH3 : (a_x <= b_x)) (PreH4 : (a_x >= b_x)) (PreH5 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) <= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH6 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) >= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH7 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH8 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH9 : ((b_x - gx ) < 0)) (PreH10 : ((b_y - gy ) = 0)) (PreH11 : ((b_y - gy ) <= 0)) (PreH12 : ((a_x - gx ) < 0)) (PreH13 : ((a_y - gy ) = 0)) (PreH14 : ((a_y - gy ) <= 0)) (PreH15 : ((-10000) <= gx)) (PreH16 : (gx <= 10000)) (PreH17 : ((-10000) <= gy)) (PreH18 : (gy <= 10000)) (PreH19 : ((-10000) <= a_x)) (PreH20 : (a_x <= 10000)) (PreH21 : ((-10000) <= a_y)) (PreH22 : (a_y <= 10000)) (PreH23 : ((-10000) <= b_x)) (PreH24 : (b_x <= 10000)) (PreH25 : ((-10000) <= b_y)) (PreH26 : (b_y <= 10000)),
  ((( &( "bh" ) )) # Int  |-> 0)
  **  ((( &( "ah" ) )) # Int  |-> 0)
  **  ((( &( "db" ) )) # Int  |-> (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))
  **  ((( &( "da" ) )) # Int  |-> (((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ))
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ False ”
.

Definition cmp_polar_values_safety_wit_141 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_y > b_y)) (PreH2 : (a_y >= b_y)) (PreH3 : (a_x <= b_x)) (PreH4 : (a_x >= b_x)) (PreH5 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) <= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH6 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) >= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH7 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH8 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH9 : ((b_y - gy ) > 0)) (PreH10 : ((a_y - gy ) > 0)) (PreH11 : ((-10000) <= gx)) (PreH12 : (gx <= 10000)) (PreH13 : ((-10000) <= gy)) (PreH14 : (gy <= 10000)) (PreH15 : ((-10000) <= a_x)) (PreH16 : (a_x <= 10000)) (PreH17 : ((-10000) <= a_y)) (PreH18 : (a_y <= 10000)) (PreH19 : ((-10000) <= b_x)) (PreH20 : (b_x <= 10000)) (PreH21 : ((-10000) <= b_y)) (PreH22 : (b_y <= 10000)),
  ((( &( "bh" ) )) # Int  |-> 1)
  **  ((( &( "ah" ) )) # Int  |-> 1)
  **  ((( &( "db" ) )) # Int  |-> (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))
  **  ((( &( "da" ) )) # Int  |-> (((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ))
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cmp_polar_values_safety_wit_142 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_y > b_y)) (PreH2 : (a_y >= b_y)) (PreH3 : (a_x <= b_x)) (PreH4 : (a_x >= b_x)) (PreH5 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) <= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH6 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) >= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH7 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH8 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH9 : ((b_x - gx ) >= 0)) (PreH10 : ((b_y - gy ) = 0)) (PreH11 : ((b_y - gy ) <= 0)) (PreH12 : ((a_y - gy ) > 0)) (PreH13 : ((-10000) <= gx)) (PreH14 : (gx <= 10000)) (PreH15 : ((-10000) <= gy)) (PreH16 : (gy <= 10000)) (PreH17 : ((-10000) <= a_x)) (PreH18 : (a_x <= 10000)) (PreH19 : ((-10000) <= a_y)) (PreH20 : (a_y <= 10000)) (PreH21 : ((-10000) <= b_x)) (PreH22 : (b_x <= 10000)) (PreH23 : ((-10000) <= b_y)) (PreH24 : (b_y <= 10000)),
  ((( &( "bh" ) )) # Int  |-> 1)
  **  ((( &( "ah" ) )) # Int  |-> 1)
  **  ((( &( "db" ) )) # Int  |-> (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))
  **  ((( &( "da" ) )) # Int  |-> (((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ))
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cmp_polar_values_safety_wit_143 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_y > b_y)) (PreH2 : (a_y >= b_y)) (PreH3 : (a_x <= b_x)) (PreH4 : (a_x >= b_x)) (PreH5 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) <= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH6 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) >= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH7 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH8 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH9 : ((b_y - gy ) <> 0)) (PreH10 : ((b_y - gy ) <= 0)) (PreH11 : ((a_y - gy ) <> 0)) (PreH12 : ((a_y - gy ) <= 0)) (PreH13 : ((-10000) <= gx)) (PreH14 : (gx <= 10000)) (PreH15 : ((-10000) <= gy)) (PreH16 : (gy <= 10000)) (PreH17 : ((-10000) <= a_x)) (PreH18 : (a_x <= 10000)) (PreH19 : ((-10000) <= a_y)) (PreH20 : (a_y <= 10000)) (PreH21 : ((-10000) <= b_x)) (PreH22 : (b_x <= 10000)) (PreH23 : ((-10000) <= b_y)) (PreH24 : (b_y <= 10000)),
  ((( &( "bh" ) )) # Int  |-> 0)
  **  ((( &( "ah" ) )) # Int  |-> 0)
  **  ((( &( "db" ) )) # Int  |-> (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))
  **  ((( &( "da" ) )) # Int  |-> (((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ))
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cmp_polar_values_safety_wit_144 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_y <= b_y)) (PreH2 : (a_y >= b_y)) (PreH3 : (a_x <= b_x)) (PreH4 : (a_x >= b_x)) (PreH5 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) <= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH6 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) >= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH7 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH8 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH9 : ((b_y - gy ) > 0)) (PreH10 : ((a_y - gy ) > 0)) (PreH11 : ((-10000) <= gx)) (PreH12 : (gx <= 10000)) (PreH13 : ((-10000) <= gy)) (PreH14 : (gy <= 10000)) (PreH15 : ((-10000) <= a_x)) (PreH16 : (a_x <= 10000)) (PreH17 : ((-10000) <= a_y)) (PreH18 : (a_y <= 10000)) (PreH19 : ((-10000) <= b_x)) (PreH20 : (b_x <= 10000)) (PreH21 : ((-10000) <= b_y)) (PreH22 : (b_y <= 10000)),
  ((( &( "bh" ) )) # Int  |-> 1)
  **  ((( &( "ah" ) )) # Int  |-> 1)
  **  ((( &( "db" ) )) # Int  |-> (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))
  **  ((( &( "da" ) )) # Int  |-> (((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ))
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition cmp_polar_values_safety_wit_145 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_y <= b_y)) (PreH2 : (a_y >= b_y)) (PreH3 : (a_x <= b_x)) (PreH4 : (a_x >= b_x)) (PreH5 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) <= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH6 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) >= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH7 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH8 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH9 : ((b_x - gx ) >= 0)) (PreH10 : ((b_y - gy ) = 0)) (PreH11 : ((b_y - gy ) <= 0)) (PreH12 : ((a_x - gx ) >= 0)) (PreH13 : ((a_y - gy ) = 0)) (PreH14 : ((a_y - gy ) <= 0)) (PreH15 : ((-10000) <= gx)) (PreH16 : (gx <= 10000)) (PreH17 : ((-10000) <= gy)) (PreH18 : (gy <= 10000)) (PreH19 : ((-10000) <= a_x)) (PreH20 : (a_x <= 10000)) (PreH21 : ((-10000) <= a_y)) (PreH22 : (a_y <= 10000)) (PreH23 : ((-10000) <= b_x)) (PreH24 : (b_x <= 10000)) (PreH25 : ((-10000) <= b_y)) (PreH26 : (b_y <= 10000)),
  ((( &( "bh" ) )) # Int  |-> 1)
  **  ((( &( "ah" ) )) # Int  |-> 1)
  **  ((( &( "db" ) )) # Int  |-> (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))
  **  ((( &( "da" ) )) # Int  |-> (((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ))
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition cmp_polar_values_safety_wit_146 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_y <= b_y)) (PreH2 : (a_y >= b_y)) (PreH3 : (a_x <= b_x)) (PreH4 : (a_x >= b_x)) (PreH5 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) <= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH6 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) >= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH7 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH8 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH9 : ((b_x - gx ) < 0)) (PreH10 : ((b_y - gy ) = 0)) (PreH11 : ((b_y - gy ) <= 0)) (PreH12 : ((a_x - gx ) < 0)) (PreH13 : ((a_y - gy ) = 0)) (PreH14 : ((a_y - gy ) <= 0)) (PreH15 : ((-10000) <= gx)) (PreH16 : (gx <= 10000)) (PreH17 : ((-10000) <= gy)) (PreH18 : (gy <= 10000)) (PreH19 : ((-10000) <= a_x)) (PreH20 : (a_x <= 10000)) (PreH21 : ((-10000) <= a_y)) (PreH22 : (a_y <= 10000)) (PreH23 : ((-10000) <= b_x)) (PreH24 : (b_x <= 10000)) (PreH25 : ((-10000) <= b_y)) (PreH26 : (b_y <= 10000)),
  ((( &( "bh" ) )) # Int  |-> 0)
  **  ((( &( "ah" ) )) # Int  |-> 0)
  **  ((( &( "db" ) )) # Int  |-> (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))
  **  ((( &( "da" ) )) # Int  |-> (((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ))
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition cmp_polar_values_safety_wit_147 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_y <= b_y)) (PreH2 : (a_y >= b_y)) (PreH3 : (a_x <= b_x)) (PreH4 : (a_x >= b_x)) (PreH5 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) <= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH6 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) >= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH7 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH8 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH9 : ((b_y - gy ) <> 0)) (PreH10 : ((b_y - gy ) <= 0)) (PreH11 : ((a_y - gy ) <> 0)) (PreH12 : ((a_y - gy ) <= 0)) (PreH13 : ((-10000) <= gx)) (PreH14 : (gx <= 10000)) (PreH15 : ((-10000) <= gy)) (PreH16 : (gy <= 10000)) (PreH17 : ((-10000) <= a_x)) (PreH18 : (a_x <= 10000)) (PreH19 : ((-10000) <= a_y)) (PreH20 : (a_y <= 10000)) (PreH21 : ((-10000) <= b_x)) (PreH22 : (b_x <= 10000)) (PreH23 : ((-10000) <= b_y)) (PreH24 : (b_y <= 10000)),
  ((( &( "bh" ) )) # Int  |-> 0)
  **  ((( &( "ah" ) )) # Int  |-> 0)
  **  ((( &( "db" ) )) # Int  |-> (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))
  **  ((( &( "da" ) )) # Int  |-> (((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ))
  **  ((( &( "cr" ) )) # Int  |-> (((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ))
  **  ((( &( "bdy" ) )) # Int  |-> (b_y - gy ))
  **  ((( &( "bdx" ) )) # Int  |-> (b_x - gx ))
  **  ((( &( "ady" ) )) # Int  |-> (a_y - gy ))
  **  ((( &( "adx" ) )) # Int  |-> (a_x - gx ))
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition cmp_polar_values_return_wit_1 :=
(
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_y <= b_y)) (PreH2 : (a_y >= b_y)) (PreH3 : (a_x <= b_x)) (PreH4 : (a_x >= b_x)) (PreH5 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) <= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH6 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) >= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH7 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH8 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH9 : ((b_y - gy ) > 0)) (PreH10 : ((a_y - gy ) > 0)) (PreH11 : ((-10000) <= gx)) (PreH12 : (gx <= 10000)) (PreH13 : ((-10000) <= gy)) (PreH14 : (gy <= 10000)) (PreH15 : ((-10000) <= a_x)) (PreH16 : (a_x <= 10000)) (PreH17 : ((-10000) <= a_y)) (PreH18 : (a_y <= 10000)) (PreH19 : ((-10000) <= b_x)) (PreH20 : (b_x <= 10000)) (PreH21 : ((-10000) <= b_y)) (PreH22 : (b_y <= 10000)),
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 0 ) ”
  &&  emp
) \/
(
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_y <= b_y)) (PreH2 : (a_y >= b_y)) (PreH3 : (a_x <= b_x)) (PreH4 : (a_x >= b_x)) (PreH5 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) <= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH6 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) >= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH7 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH8 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH9 : ((b_y - gy ) > 0)) (PreH10 : ((a_y - gy ) > 0)) (PreH11 : ((-10000) <= gx)) (PreH12 : (gx <= 10000)) (PreH13 : ((-10000) <= gy)) (PreH14 : (gy <= 10000)) (PreH15 : ((-10000) <= a_x)) (PreH16 : (a_x <= 10000)) (PreH17 : ((-10000) <= a_y)) (PreH18 : (a_y <= 10000)) (PreH19 : ((-10000) <= b_x)) (PreH20 : (b_x <= 10000)) (PreH21 : ((-10000) <= b_y)) (PreH22 : (b_y <= 10000)),
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 0 ) ”
  &&  emp
).

Definition cmp_polar_values_return_wit_1_split_goal_1 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_y <= b_y)) (PreH2 : (a_y >= b_y)) (PreH3 : (a_x <= b_x)) (PreH4 : (a_x >= b_x)) (PreH5 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) <= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH6 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) >= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH7 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH8 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH9 : ((b_y - gy ) > 0)) (PreH10 : ((a_y - gy ) > 0)) (PreH11 : ((-10000) <= gx)) (PreH12 : (gx <= 10000)) (PreH13 : ((-10000) <= gy)) (PreH14 : (gy <= 10000)) (PreH15 : ((-10000) <= a_x)) (PreH16 : (a_x <= 10000)) (PreH17 : ((-10000) <= a_y)) (PreH18 : (a_y <= 10000)) (PreH19 : ((-10000) <= b_x)) (PreH20 : (b_x <= 10000)) (PreH21 : ((-10000) <= b_y)) (PreH22 : (b_y <= 10000)),
  (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 0 )
.

Definition cmp_polar_values_return_wit_2 :=
(
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_y <= b_y)) (PreH2 : (a_y >= b_y)) (PreH3 : (a_x <= b_x)) (PreH4 : (a_x >= b_x)) (PreH5 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) <= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH6 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) >= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH7 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH8 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH9 : ((b_x - gx ) >= 0)) (PreH10 : ((b_y - gy ) = 0)) (PreH11 : ((b_y - gy ) <= 0)) (PreH12 : ((a_x - gx ) >= 0)) (PreH13 : ((a_y - gy ) = 0)) (PreH14 : ((a_y - gy ) <= 0)) (PreH15 : ((-10000) <= gx)) (PreH16 : (gx <= 10000)) (PreH17 : ((-10000) <= gy)) (PreH18 : (gy <= 10000)) (PreH19 : ((-10000) <= a_x)) (PreH20 : (a_x <= 10000)) (PreH21 : ((-10000) <= a_y)) (PreH22 : (a_y <= 10000)) (PreH23 : ((-10000) <= b_x)) (PreH24 : (b_x <= 10000)) (PreH25 : ((-10000) <= b_y)) (PreH26 : (b_y <= 10000)),
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 0 ) ”
  &&  emp
) \/
(
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_y <= b_y)) (PreH2 : (a_y >= b_y)) (PreH3 : (a_x <= b_x)) (PreH4 : (a_x >= b_x)) (PreH5 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) <= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH6 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) >= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH7 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH8 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH9 : ((b_x - gx ) >= 0)) (PreH10 : ((b_y - gy ) = 0)) (PreH11 : ((b_y - gy ) <= 0)) (PreH12 : ((a_x - gx ) >= 0)) (PreH13 : ((a_y - gy ) = 0)) (PreH14 : ((a_y - gy ) <= 0)) (PreH15 : ((-10000) <= gx)) (PreH16 : (gx <= 10000)) (PreH17 : ((-10000) <= gy)) (PreH18 : (gy <= 10000)) (PreH19 : ((-10000) <= a_x)) (PreH20 : (a_x <= 10000)) (PreH21 : ((-10000) <= a_y)) (PreH22 : (a_y <= 10000)) (PreH23 : ((-10000) <= b_x)) (PreH24 : (b_x <= 10000)) (PreH25 : ((-10000) <= b_y)) (PreH26 : (b_y <= 10000)),
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 0 ) ”
  &&  emp
).

Definition cmp_polar_values_return_wit_2_split_goal_1 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_y <= b_y)) (PreH2 : (a_y >= b_y)) (PreH3 : (a_x <= b_x)) (PreH4 : (a_x >= b_x)) (PreH5 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) <= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH6 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) >= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH7 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH8 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH9 : ((b_x - gx ) >= 0)) (PreH10 : ((b_y - gy ) = 0)) (PreH11 : ((b_y - gy ) <= 0)) (PreH12 : ((a_x - gx ) >= 0)) (PreH13 : ((a_y - gy ) = 0)) (PreH14 : ((a_y - gy ) <= 0)) (PreH15 : ((-10000) <= gx)) (PreH16 : (gx <= 10000)) (PreH17 : ((-10000) <= gy)) (PreH18 : (gy <= 10000)) (PreH19 : ((-10000) <= a_x)) (PreH20 : (a_x <= 10000)) (PreH21 : ((-10000) <= a_y)) (PreH22 : (a_y <= 10000)) (PreH23 : ((-10000) <= b_x)) (PreH24 : (b_x <= 10000)) (PreH25 : ((-10000) <= b_y)) (PreH26 : (b_y <= 10000)),
  (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 0 )
.

Definition cmp_polar_values_return_wit_3 :=
(
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_y <= b_y)) (PreH2 : (a_y >= b_y)) (PreH3 : (a_x <= b_x)) (PreH4 : (a_x >= b_x)) (PreH5 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) <= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH6 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) >= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH7 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH8 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH9 : ((b_x - gx ) < 0)) (PreH10 : ((b_y - gy ) = 0)) (PreH11 : ((b_y - gy ) <= 0)) (PreH12 : ((a_x - gx ) < 0)) (PreH13 : ((a_y - gy ) = 0)) (PreH14 : ((a_y - gy ) <= 0)) (PreH15 : ((-10000) <= gx)) (PreH16 : (gx <= 10000)) (PreH17 : ((-10000) <= gy)) (PreH18 : (gy <= 10000)) (PreH19 : ((-10000) <= a_x)) (PreH20 : (a_x <= 10000)) (PreH21 : ((-10000) <= a_y)) (PreH22 : (a_y <= 10000)) (PreH23 : ((-10000) <= b_x)) (PreH24 : (b_x <= 10000)) (PreH25 : ((-10000) <= b_y)) (PreH26 : (b_y <= 10000)),
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 0 ) ”
  &&  emp
) \/
(
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_y <= b_y)) (PreH2 : (a_y >= b_y)) (PreH3 : (a_x <= b_x)) (PreH4 : (a_x >= b_x)) (PreH5 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) <= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH6 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) >= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH7 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH8 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH9 : ((b_x - gx ) < 0)) (PreH10 : ((b_y - gy ) = 0)) (PreH11 : ((b_y - gy ) <= 0)) (PreH12 : ((a_x - gx ) < 0)) (PreH13 : ((a_y - gy ) = 0)) (PreH14 : ((a_y - gy ) <= 0)) (PreH15 : ((-10000) <= gx)) (PreH16 : (gx <= 10000)) (PreH17 : ((-10000) <= gy)) (PreH18 : (gy <= 10000)) (PreH19 : ((-10000) <= a_x)) (PreH20 : (a_x <= 10000)) (PreH21 : ((-10000) <= a_y)) (PreH22 : (a_y <= 10000)) (PreH23 : ((-10000) <= b_x)) (PreH24 : (b_x <= 10000)) (PreH25 : ((-10000) <= b_y)) (PreH26 : (b_y <= 10000)),
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 0 ) ”
  &&  emp
).

Definition cmp_polar_values_return_wit_3_split_goal_1 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_y <= b_y)) (PreH2 : (a_y >= b_y)) (PreH3 : (a_x <= b_x)) (PreH4 : (a_x >= b_x)) (PreH5 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) <= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH6 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) >= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH7 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH8 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH9 : ((b_x - gx ) < 0)) (PreH10 : ((b_y - gy ) = 0)) (PreH11 : ((b_y - gy ) <= 0)) (PreH12 : ((a_x - gx ) < 0)) (PreH13 : ((a_y - gy ) = 0)) (PreH14 : ((a_y - gy ) <= 0)) (PreH15 : ((-10000) <= gx)) (PreH16 : (gx <= 10000)) (PreH17 : ((-10000) <= gy)) (PreH18 : (gy <= 10000)) (PreH19 : ((-10000) <= a_x)) (PreH20 : (a_x <= 10000)) (PreH21 : ((-10000) <= a_y)) (PreH22 : (a_y <= 10000)) (PreH23 : ((-10000) <= b_x)) (PreH24 : (b_x <= 10000)) (PreH25 : ((-10000) <= b_y)) (PreH26 : (b_y <= 10000)),
  (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 0 )
.

Definition cmp_polar_values_return_wit_4 :=
(
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_y <= b_y)) (PreH2 : (a_y >= b_y)) (PreH3 : (a_x <= b_x)) (PreH4 : (a_x >= b_x)) (PreH5 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) <= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH6 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) >= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH7 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH8 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH9 : ((b_y - gy ) <> 0)) (PreH10 : ((b_y - gy ) <= 0)) (PreH11 : ((a_y - gy ) <> 0)) (PreH12 : ((a_y - gy ) <= 0)) (PreH13 : ((-10000) <= gx)) (PreH14 : (gx <= 10000)) (PreH15 : ((-10000) <= gy)) (PreH16 : (gy <= 10000)) (PreH17 : ((-10000) <= a_x)) (PreH18 : (a_x <= 10000)) (PreH19 : ((-10000) <= a_y)) (PreH20 : (a_y <= 10000)) (PreH21 : ((-10000) <= b_x)) (PreH22 : (b_x <= 10000)) (PreH23 : ((-10000) <= b_y)) (PreH24 : (b_y <= 10000)),
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 0 ) ”
  &&  emp
) \/
(
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_y <= b_y)) (PreH2 : (a_y >= b_y)) (PreH3 : (a_x <= b_x)) (PreH4 : (a_x >= b_x)) (PreH5 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) <= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH6 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) >= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH7 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH8 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH9 : ((b_y - gy ) <> 0)) (PreH10 : ((b_y - gy ) <= 0)) (PreH11 : ((a_y - gy ) <> 0)) (PreH12 : ((a_y - gy ) <= 0)) (PreH13 : ((-10000) <= gx)) (PreH14 : (gx <= 10000)) (PreH15 : ((-10000) <= gy)) (PreH16 : (gy <= 10000)) (PreH17 : ((-10000) <= a_x)) (PreH18 : (a_x <= 10000)) (PreH19 : ((-10000) <= a_y)) (PreH20 : (a_y <= 10000)) (PreH21 : ((-10000) <= b_x)) (PreH22 : (b_x <= 10000)) (PreH23 : ((-10000) <= b_y)) (PreH24 : (b_y <= 10000)),
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 0 ) ”
  &&  emp
).

Definition cmp_polar_values_return_wit_4_split_goal_1 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_y <= b_y)) (PreH2 : (a_y >= b_y)) (PreH3 : (a_x <= b_x)) (PreH4 : (a_x >= b_x)) (PreH5 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) <= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH6 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) >= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH7 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH8 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH9 : ((b_y - gy ) <> 0)) (PreH10 : ((b_y - gy ) <= 0)) (PreH11 : ((a_y - gy ) <> 0)) (PreH12 : ((a_y - gy ) <= 0)) (PreH13 : ((-10000) <= gx)) (PreH14 : (gx <= 10000)) (PreH15 : ((-10000) <= gy)) (PreH16 : (gy <= 10000)) (PreH17 : ((-10000) <= a_x)) (PreH18 : (a_x <= 10000)) (PreH19 : ((-10000) <= a_y)) (PreH20 : (a_y <= 10000)) (PreH21 : ((-10000) <= b_x)) (PreH22 : (b_x <= 10000)) (PreH23 : ((-10000) <= b_y)) (PreH24 : (b_y <= 10000)),
  (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 0 )
.

Definition cmp_polar_values_return_wit_5 :=
(
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_y > b_y)) (PreH2 : (a_y >= b_y)) (PreH3 : (a_x <= b_x)) (PreH4 : (a_x >= b_x)) (PreH5 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) <= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH6 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) >= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH7 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH8 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH9 : ((b_y - gy ) > 0)) (PreH10 : ((a_y - gy ) > 0)) (PreH11 : ((-10000) <= gx)) (PreH12 : (gx <= 10000)) (PreH13 : ((-10000) <= gy)) (PreH14 : (gy <= 10000)) (PreH15 : ((-10000) <= a_x)) (PreH16 : (a_x <= 10000)) (PreH17 : ((-10000) <= a_y)) (PreH18 : (a_y <= 10000)) (PreH19 : ((-10000) <= b_x)) (PreH20 : (b_x <= 10000)) (PreH21 : ((-10000) <= b_y)) (PreH22 : (b_y <= 10000)),
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 1 ) ”
  &&  emp
) \/
(
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_y > b_y)) (PreH2 : (a_y >= b_y)) (PreH3 : (a_x <= b_x)) (PreH4 : (a_x >= b_x)) (PreH5 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) <= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH6 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) >= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH7 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH8 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH9 : ((b_y - gy ) > 0)) (PreH10 : ((a_y - gy ) > 0)) (PreH11 : ((-10000) <= gx)) (PreH12 : (gx <= 10000)) (PreH13 : ((-10000) <= gy)) (PreH14 : (gy <= 10000)) (PreH15 : ((-10000) <= a_x)) (PreH16 : (a_x <= 10000)) (PreH17 : ((-10000) <= a_y)) (PreH18 : (a_y <= 10000)) (PreH19 : ((-10000) <= b_x)) (PreH20 : (b_x <= 10000)) (PreH21 : ((-10000) <= b_y)) (PreH22 : (b_y <= 10000)),
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 1 ) ”
  &&  emp
).

Definition cmp_polar_values_return_wit_5_split_goal_1 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_y > b_y)) (PreH2 : (a_y >= b_y)) (PreH3 : (a_x <= b_x)) (PreH4 : (a_x >= b_x)) (PreH5 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) <= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH6 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) >= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH7 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH8 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH9 : ((b_y - gy ) > 0)) (PreH10 : ((a_y - gy ) > 0)) (PreH11 : ((-10000) <= gx)) (PreH12 : (gx <= 10000)) (PreH13 : ((-10000) <= gy)) (PreH14 : (gy <= 10000)) (PreH15 : ((-10000) <= a_x)) (PreH16 : (a_x <= 10000)) (PreH17 : ((-10000) <= a_y)) (PreH18 : (a_y <= 10000)) (PreH19 : ((-10000) <= b_x)) (PreH20 : (b_x <= 10000)) (PreH21 : ((-10000) <= b_y)) (PreH22 : (b_y <= 10000)),
  (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 1 )
.

Definition cmp_polar_values_return_wit_6 :=
(
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_y > b_y)) (PreH2 : (a_y >= b_y)) (PreH3 : (a_x <= b_x)) (PreH4 : (a_x >= b_x)) (PreH5 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) <= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH6 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) >= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH7 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH8 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH9 : ((b_x - gx ) >= 0)) (PreH10 : ((b_y - gy ) = 0)) (PreH11 : ((b_y - gy ) <= 0)) (PreH12 : ((a_y - gy ) > 0)) (PreH13 : ((-10000) <= gx)) (PreH14 : (gx <= 10000)) (PreH15 : ((-10000) <= gy)) (PreH16 : (gy <= 10000)) (PreH17 : ((-10000) <= a_x)) (PreH18 : (a_x <= 10000)) (PreH19 : ((-10000) <= a_y)) (PreH20 : (a_y <= 10000)) (PreH21 : ((-10000) <= b_x)) (PreH22 : (b_x <= 10000)) (PreH23 : ((-10000) <= b_y)) (PreH24 : (b_y <= 10000)),
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 1 ) ”
  &&  emp
) \/
(
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_y > b_y)) (PreH2 : (a_y >= b_y)) (PreH3 : (a_x <= b_x)) (PreH4 : (a_x >= b_x)) (PreH5 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) <= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH6 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) >= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH7 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH8 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH9 : ((b_x - gx ) >= 0)) (PreH10 : ((b_y - gy ) = 0)) (PreH11 : ((b_y - gy ) <= 0)) (PreH12 : ((a_y - gy ) > 0)) (PreH13 : ((-10000) <= gx)) (PreH14 : (gx <= 10000)) (PreH15 : ((-10000) <= gy)) (PreH16 : (gy <= 10000)) (PreH17 : ((-10000) <= a_x)) (PreH18 : (a_x <= 10000)) (PreH19 : ((-10000) <= a_y)) (PreH20 : (a_y <= 10000)) (PreH21 : ((-10000) <= b_x)) (PreH22 : (b_x <= 10000)) (PreH23 : ((-10000) <= b_y)) (PreH24 : (b_y <= 10000)),
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 1 ) ”
  &&  emp
).

Definition cmp_polar_values_return_wit_6_split_goal_1 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_y > b_y)) (PreH2 : (a_y >= b_y)) (PreH3 : (a_x <= b_x)) (PreH4 : (a_x >= b_x)) (PreH5 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) <= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH6 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) >= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH7 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH8 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH9 : ((b_x - gx ) >= 0)) (PreH10 : ((b_y - gy ) = 0)) (PreH11 : ((b_y - gy ) <= 0)) (PreH12 : ((a_y - gy ) > 0)) (PreH13 : ((-10000) <= gx)) (PreH14 : (gx <= 10000)) (PreH15 : ((-10000) <= gy)) (PreH16 : (gy <= 10000)) (PreH17 : ((-10000) <= a_x)) (PreH18 : (a_x <= 10000)) (PreH19 : ((-10000) <= a_y)) (PreH20 : (a_y <= 10000)) (PreH21 : ((-10000) <= b_x)) (PreH22 : (b_x <= 10000)) (PreH23 : ((-10000) <= b_y)) (PreH24 : (b_y <= 10000)),
  (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 1 )
.

Definition cmp_polar_values_return_wit_7 :=
(
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_y > b_y)) (PreH2 : (a_y >= b_y)) (PreH3 : (a_x <= b_x)) (PreH4 : (a_x >= b_x)) (PreH5 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) <= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH6 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) >= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH7 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH8 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH9 : ((b_y - gy ) <> 0)) (PreH10 : ((b_y - gy ) <= 0)) (PreH11 : ((a_y - gy ) <> 0)) (PreH12 : ((a_y - gy ) <= 0)) (PreH13 : ((-10000) <= gx)) (PreH14 : (gx <= 10000)) (PreH15 : ((-10000) <= gy)) (PreH16 : (gy <= 10000)) (PreH17 : ((-10000) <= a_x)) (PreH18 : (a_x <= 10000)) (PreH19 : ((-10000) <= a_y)) (PreH20 : (a_y <= 10000)) (PreH21 : ((-10000) <= b_x)) (PreH22 : (b_x <= 10000)) (PreH23 : ((-10000) <= b_y)) (PreH24 : (b_y <= 10000)),
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 1 ) ”
  &&  emp
) \/
(
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_y > b_y)) (PreH2 : (a_y >= b_y)) (PreH3 : (a_x <= b_x)) (PreH4 : (a_x >= b_x)) (PreH5 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) <= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH6 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) >= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH7 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH8 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH9 : ((b_y - gy ) <> 0)) (PreH10 : ((b_y - gy ) <= 0)) (PreH11 : ((a_y - gy ) <> 0)) (PreH12 : ((a_y - gy ) <= 0)) (PreH13 : ((-10000) <= gx)) (PreH14 : (gx <= 10000)) (PreH15 : ((-10000) <= gy)) (PreH16 : (gy <= 10000)) (PreH17 : ((-10000) <= a_x)) (PreH18 : (a_x <= 10000)) (PreH19 : ((-10000) <= a_y)) (PreH20 : (a_y <= 10000)) (PreH21 : ((-10000) <= b_x)) (PreH22 : (b_x <= 10000)) (PreH23 : ((-10000) <= b_y)) (PreH24 : (b_y <= 10000)),
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 1 ) ”
  &&  emp
).

Definition cmp_polar_values_return_wit_7_split_goal_1 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_y > b_y)) (PreH2 : (a_y >= b_y)) (PreH3 : (a_x <= b_x)) (PreH4 : (a_x >= b_x)) (PreH5 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) <= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH6 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) >= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH7 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH8 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH9 : ((b_y - gy ) <> 0)) (PreH10 : ((b_y - gy ) <= 0)) (PreH11 : ((a_y - gy ) <> 0)) (PreH12 : ((a_y - gy ) <= 0)) (PreH13 : ((-10000) <= gx)) (PreH14 : (gx <= 10000)) (PreH15 : ((-10000) <= gy)) (PreH16 : (gy <= 10000)) (PreH17 : ((-10000) <= a_x)) (PreH18 : (a_x <= 10000)) (PreH19 : ((-10000) <= a_y)) (PreH20 : (a_y <= 10000)) (PreH21 : ((-10000) <= b_x)) (PreH22 : (b_x <= 10000)) (PreH23 : ((-10000) <= b_y)) (PreH24 : (b_y <= 10000)),
  (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 1 )
.

Definition cmp_polar_values_return_wit_8 :=
(
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_y < b_y)) (PreH2 : (a_x <= b_x)) (PreH3 : (a_x >= b_x)) (PreH4 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) <= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH5 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) >= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH6 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH7 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH8 : ((b_y - gy ) > 0)) (PreH9 : ((a_y - gy ) > 0)) (PreH10 : ((-10000) <= gx)) (PreH11 : (gx <= 10000)) (PreH12 : ((-10000) <= gy)) (PreH13 : (gy <= 10000)) (PreH14 : ((-10000) <= a_x)) (PreH15 : (a_x <= 10000)) (PreH16 : ((-10000) <= a_y)) (PreH17 : (a_y <= 10000)) (PreH18 : ((-10000) <= b_x)) (PreH19 : (b_x <= 10000)) (PreH20 : ((-10000) <= b_y)) (PreH21 : (b_y <= 10000)),
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (-1) ) ”
  &&  emp
) \/
(
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_y < b_y)) (PreH2 : (a_x <= b_x)) (PreH3 : (a_x >= b_x)) (PreH4 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) <= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH5 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) >= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH6 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH7 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH8 : ((b_y - gy ) > 0)) (PreH9 : ((a_y - gy ) > 0)) (PreH10 : ((-10000) <= gx)) (PreH11 : (gx <= 10000)) (PreH12 : ((-10000) <= gy)) (PreH13 : (gy <= 10000)) (PreH14 : ((-10000) <= a_x)) (PreH15 : (a_x <= 10000)) (PreH16 : ((-10000) <= a_y)) (PreH17 : (a_y <= 10000)) (PreH18 : ((-10000) <= b_x)) (PreH19 : (b_x <= 10000)) (PreH20 : ((-10000) <= b_y)) (PreH21 : (b_y <= 10000)),
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (-1) ) ”
  &&  emp
).

Definition cmp_polar_values_return_wit_8_split_goal_1 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_y < b_y)) (PreH2 : (a_x <= b_x)) (PreH3 : (a_x >= b_x)) (PreH4 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) <= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH5 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) >= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH6 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH7 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH8 : ((b_y - gy ) > 0)) (PreH9 : ((a_y - gy ) > 0)) (PreH10 : ((-10000) <= gx)) (PreH11 : (gx <= 10000)) (PreH12 : ((-10000) <= gy)) (PreH13 : (gy <= 10000)) (PreH14 : ((-10000) <= a_x)) (PreH15 : (a_x <= 10000)) (PreH16 : ((-10000) <= a_y)) (PreH17 : (a_y <= 10000)) (PreH18 : ((-10000) <= b_x)) (PreH19 : (b_x <= 10000)) (PreH20 : ((-10000) <= b_y)) (PreH21 : (b_y <= 10000)),
  (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (-1) )
.

Definition cmp_polar_values_return_wit_9 :=
(
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_y < b_y)) (PreH2 : (a_x <= b_x)) (PreH3 : (a_x >= b_x)) (PreH4 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) <= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH5 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) >= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH6 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH7 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH8 : ((b_y - gy ) > 0)) (PreH9 : ((a_x - gx ) >= 0)) (PreH10 : ((a_y - gy ) = 0)) (PreH11 : ((a_y - gy ) <= 0)) (PreH12 : ((-10000) <= gx)) (PreH13 : (gx <= 10000)) (PreH14 : ((-10000) <= gy)) (PreH15 : (gy <= 10000)) (PreH16 : ((-10000) <= a_x)) (PreH17 : (a_x <= 10000)) (PreH18 : ((-10000) <= a_y)) (PreH19 : (a_y <= 10000)) (PreH20 : ((-10000) <= b_x)) (PreH21 : (b_x <= 10000)) (PreH22 : ((-10000) <= b_y)) (PreH23 : (b_y <= 10000)),
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (-1) ) ”
  &&  emp
) \/
(
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_y < b_y)) (PreH2 : (a_x <= b_x)) (PreH3 : (a_x >= b_x)) (PreH4 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) <= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH5 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) >= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH6 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH7 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH8 : ((b_y - gy ) > 0)) (PreH9 : ((a_x - gx ) >= 0)) (PreH10 : ((a_y - gy ) = 0)) (PreH11 : ((a_y - gy ) <= 0)) (PreH12 : ((-10000) <= gx)) (PreH13 : (gx <= 10000)) (PreH14 : ((-10000) <= gy)) (PreH15 : (gy <= 10000)) (PreH16 : ((-10000) <= a_x)) (PreH17 : (a_x <= 10000)) (PreH18 : ((-10000) <= a_y)) (PreH19 : (a_y <= 10000)) (PreH20 : ((-10000) <= b_x)) (PreH21 : (b_x <= 10000)) (PreH22 : ((-10000) <= b_y)) (PreH23 : (b_y <= 10000)),
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (-1) ) ”
  &&  emp
).

Definition cmp_polar_values_return_wit_9_split_goal_1 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_y < b_y)) (PreH2 : (a_x <= b_x)) (PreH3 : (a_x >= b_x)) (PreH4 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) <= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH5 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) >= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH6 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH7 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH8 : ((b_y - gy ) > 0)) (PreH9 : ((a_x - gx ) >= 0)) (PreH10 : ((a_y - gy ) = 0)) (PreH11 : ((a_y - gy ) <= 0)) (PreH12 : ((-10000) <= gx)) (PreH13 : (gx <= 10000)) (PreH14 : ((-10000) <= gy)) (PreH15 : (gy <= 10000)) (PreH16 : ((-10000) <= a_x)) (PreH17 : (a_x <= 10000)) (PreH18 : ((-10000) <= a_y)) (PreH19 : (a_y <= 10000)) (PreH20 : ((-10000) <= b_x)) (PreH21 : (b_x <= 10000)) (PreH22 : ((-10000) <= b_y)) (PreH23 : (b_y <= 10000)),
  (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (-1) )
.

Definition cmp_polar_values_return_wit_10 :=
(
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_y < b_y)) (PreH2 : (a_x <= b_x)) (PreH3 : (a_x >= b_x)) (PreH4 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) <= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH5 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) >= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH6 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH7 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH8 : ((b_y - gy ) <> 0)) (PreH9 : ((b_y - gy ) <= 0)) (PreH10 : ((a_y - gy ) <> 0)) (PreH11 : ((a_y - gy ) <= 0)) (PreH12 : ((-10000) <= gx)) (PreH13 : (gx <= 10000)) (PreH14 : ((-10000) <= gy)) (PreH15 : (gy <= 10000)) (PreH16 : ((-10000) <= a_x)) (PreH17 : (a_x <= 10000)) (PreH18 : ((-10000) <= a_y)) (PreH19 : (a_y <= 10000)) (PreH20 : ((-10000) <= b_x)) (PreH21 : (b_x <= 10000)) (PreH22 : ((-10000) <= b_y)) (PreH23 : (b_y <= 10000)),
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (-1) ) ”
  &&  emp
) \/
(
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_y < b_y)) (PreH2 : (a_x <= b_x)) (PreH3 : (a_x >= b_x)) (PreH4 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) <= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH5 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) >= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH6 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH7 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH8 : ((b_y - gy ) <> 0)) (PreH9 : ((b_y - gy ) <= 0)) (PreH10 : ((a_y - gy ) <> 0)) (PreH11 : ((a_y - gy ) <= 0)) (PreH12 : ((-10000) <= gx)) (PreH13 : (gx <= 10000)) (PreH14 : ((-10000) <= gy)) (PreH15 : (gy <= 10000)) (PreH16 : ((-10000) <= a_x)) (PreH17 : (a_x <= 10000)) (PreH18 : ((-10000) <= a_y)) (PreH19 : (a_y <= 10000)) (PreH20 : ((-10000) <= b_x)) (PreH21 : (b_x <= 10000)) (PreH22 : ((-10000) <= b_y)) (PreH23 : (b_y <= 10000)),
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (-1) ) ”
  &&  emp
).

Definition cmp_polar_values_return_wit_10_split_goal_1 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_y < b_y)) (PreH2 : (a_x <= b_x)) (PreH3 : (a_x >= b_x)) (PreH4 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) <= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH5 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) >= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH6 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH7 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH8 : ((b_y - gy ) <> 0)) (PreH9 : ((b_y - gy ) <= 0)) (PreH10 : ((a_y - gy ) <> 0)) (PreH11 : ((a_y - gy ) <= 0)) (PreH12 : ((-10000) <= gx)) (PreH13 : (gx <= 10000)) (PreH14 : ((-10000) <= gy)) (PreH15 : (gy <= 10000)) (PreH16 : ((-10000) <= a_x)) (PreH17 : (a_x <= 10000)) (PreH18 : ((-10000) <= a_y)) (PreH19 : (a_y <= 10000)) (PreH20 : ((-10000) <= b_x)) (PreH21 : (b_x <= 10000)) (PreH22 : ((-10000) <= b_y)) (PreH23 : (b_y <= 10000)),
  (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (-1) )
.

Definition cmp_polar_values_return_wit_11 :=
(
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_x > b_x)) (PreH2 : (a_x >= b_x)) (PreH3 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) <= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH4 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) >= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH5 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH6 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH7 : ((b_y - gy ) > 0)) (PreH8 : ((a_y - gy ) > 0)) (PreH9 : ((-10000) <= gx)) (PreH10 : (gx <= 10000)) (PreH11 : ((-10000) <= gy)) (PreH12 : (gy <= 10000)) (PreH13 : ((-10000) <= a_x)) (PreH14 : (a_x <= 10000)) (PreH15 : ((-10000) <= a_y)) (PreH16 : (a_y <= 10000)) (PreH17 : ((-10000) <= b_x)) (PreH18 : (b_x <= 10000)) (PreH19 : ((-10000) <= b_y)) (PreH20 : (b_y <= 10000)),
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 1 ) ”
  &&  emp
) \/
(
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_x > b_x)) (PreH2 : (a_x >= b_x)) (PreH3 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) <= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH4 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) >= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH5 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH6 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH7 : ((b_y - gy ) > 0)) (PreH8 : ((a_y - gy ) > 0)) (PreH9 : ((-10000) <= gx)) (PreH10 : (gx <= 10000)) (PreH11 : ((-10000) <= gy)) (PreH12 : (gy <= 10000)) (PreH13 : ((-10000) <= a_x)) (PreH14 : (a_x <= 10000)) (PreH15 : ((-10000) <= a_y)) (PreH16 : (a_y <= 10000)) (PreH17 : ((-10000) <= b_x)) (PreH18 : (b_x <= 10000)) (PreH19 : ((-10000) <= b_y)) (PreH20 : (b_y <= 10000)),
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 1 ) ”
  &&  emp
).

Definition cmp_polar_values_return_wit_11_split_goal_1 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_x > b_x)) (PreH2 : (a_x >= b_x)) (PreH3 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) <= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH4 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) >= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH5 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH6 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH7 : ((b_y - gy ) > 0)) (PreH8 : ((a_y - gy ) > 0)) (PreH9 : ((-10000) <= gx)) (PreH10 : (gx <= 10000)) (PreH11 : ((-10000) <= gy)) (PreH12 : (gy <= 10000)) (PreH13 : ((-10000) <= a_x)) (PreH14 : (a_x <= 10000)) (PreH15 : ((-10000) <= a_y)) (PreH16 : (a_y <= 10000)) (PreH17 : ((-10000) <= b_x)) (PreH18 : (b_x <= 10000)) (PreH19 : ((-10000) <= b_y)) (PreH20 : (b_y <= 10000)),
  (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 1 )
.

Definition cmp_polar_values_return_wit_12 :=
(
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_x > b_x)) (PreH2 : (a_x >= b_x)) (PreH3 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) <= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH4 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) >= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH5 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH6 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH7 : ((b_y - gy ) > 0)) (PreH8 : ((a_x - gx ) >= 0)) (PreH9 : ((a_y - gy ) = 0)) (PreH10 : ((a_y - gy ) <= 0)) (PreH11 : ((-10000) <= gx)) (PreH12 : (gx <= 10000)) (PreH13 : ((-10000) <= gy)) (PreH14 : (gy <= 10000)) (PreH15 : ((-10000) <= a_x)) (PreH16 : (a_x <= 10000)) (PreH17 : ((-10000) <= a_y)) (PreH18 : (a_y <= 10000)) (PreH19 : ((-10000) <= b_x)) (PreH20 : (b_x <= 10000)) (PreH21 : ((-10000) <= b_y)) (PreH22 : (b_y <= 10000)),
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 1 ) ”
  &&  emp
) \/
(
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_x > b_x)) (PreH2 : (a_x >= b_x)) (PreH3 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) <= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH4 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) >= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH5 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH6 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH7 : ((b_y - gy ) > 0)) (PreH8 : ((a_x - gx ) >= 0)) (PreH9 : ((a_y - gy ) = 0)) (PreH10 : ((a_y - gy ) <= 0)) (PreH11 : ((-10000) <= gx)) (PreH12 : (gx <= 10000)) (PreH13 : ((-10000) <= gy)) (PreH14 : (gy <= 10000)) (PreH15 : ((-10000) <= a_x)) (PreH16 : (a_x <= 10000)) (PreH17 : ((-10000) <= a_y)) (PreH18 : (a_y <= 10000)) (PreH19 : ((-10000) <= b_x)) (PreH20 : (b_x <= 10000)) (PreH21 : ((-10000) <= b_y)) (PreH22 : (b_y <= 10000)),
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 1 ) ”
  &&  emp
).

Definition cmp_polar_values_return_wit_12_split_goal_1 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_x > b_x)) (PreH2 : (a_x >= b_x)) (PreH3 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) <= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH4 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) >= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH5 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH6 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH7 : ((b_y - gy ) > 0)) (PreH8 : ((a_x - gx ) >= 0)) (PreH9 : ((a_y - gy ) = 0)) (PreH10 : ((a_y - gy ) <= 0)) (PreH11 : ((-10000) <= gx)) (PreH12 : (gx <= 10000)) (PreH13 : ((-10000) <= gy)) (PreH14 : (gy <= 10000)) (PreH15 : ((-10000) <= a_x)) (PreH16 : (a_x <= 10000)) (PreH17 : ((-10000) <= a_y)) (PreH18 : (a_y <= 10000)) (PreH19 : ((-10000) <= b_x)) (PreH20 : (b_x <= 10000)) (PreH21 : ((-10000) <= b_y)) (PreH22 : (b_y <= 10000)),
  (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 1 )
.

Definition cmp_polar_values_return_wit_13 :=
(
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_x > b_x)) (PreH2 : (a_x >= b_x)) (PreH3 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) <= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH4 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) >= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH5 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH6 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH7 : ((b_x - gx ) >= 0)) (PreH8 : ((b_y - gy ) = 0)) (PreH9 : ((b_y - gy ) <= 0)) (PreH10 : ((a_y - gy ) > 0)) (PreH11 : ((-10000) <= gx)) (PreH12 : (gx <= 10000)) (PreH13 : ((-10000) <= gy)) (PreH14 : (gy <= 10000)) (PreH15 : ((-10000) <= a_x)) (PreH16 : (a_x <= 10000)) (PreH17 : ((-10000) <= a_y)) (PreH18 : (a_y <= 10000)) (PreH19 : ((-10000) <= b_x)) (PreH20 : (b_x <= 10000)) (PreH21 : ((-10000) <= b_y)) (PreH22 : (b_y <= 10000)),
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 1 ) ”
  &&  emp
) \/
(
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_x > b_x)) (PreH2 : (a_x >= b_x)) (PreH3 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) <= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH4 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) >= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH5 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH6 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH7 : ((b_x - gx ) >= 0)) (PreH8 : ((b_y - gy ) = 0)) (PreH9 : ((b_y - gy ) <= 0)) (PreH10 : ((a_y - gy ) > 0)) (PreH11 : ((-10000) <= gx)) (PreH12 : (gx <= 10000)) (PreH13 : ((-10000) <= gy)) (PreH14 : (gy <= 10000)) (PreH15 : ((-10000) <= a_x)) (PreH16 : (a_x <= 10000)) (PreH17 : ((-10000) <= a_y)) (PreH18 : (a_y <= 10000)) (PreH19 : ((-10000) <= b_x)) (PreH20 : (b_x <= 10000)) (PreH21 : ((-10000) <= b_y)) (PreH22 : (b_y <= 10000)),
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 1 ) ”
  &&  emp
).

Definition cmp_polar_values_return_wit_13_split_goal_1 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_x > b_x)) (PreH2 : (a_x >= b_x)) (PreH3 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) <= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH4 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) >= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH5 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH6 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH7 : ((b_x - gx ) >= 0)) (PreH8 : ((b_y - gy ) = 0)) (PreH9 : ((b_y - gy ) <= 0)) (PreH10 : ((a_y - gy ) > 0)) (PreH11 : ((-10000) <= gx)) (PreH12 : (gx <= 10000)) (PreH13 : ((-10000) <= gy)) (PreH14 : (gy <= 10000)) (PreH15 : ((-10000) <= a_x)) (PreH16 : (a_x <= 10000)) (PreH17 : ((-10000) <= a_y)) (PreH18 : (a_y <= 10000)) (PreH19 : ((-10000) <= b_x)) (PreH20 : (b_x <= 10000)) (PreH21 : ((-10000) <= b_y)) (PreH22 : (b_y <= 10000)),
  (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 1 )
.

Definition cmp_polar_values_return_wit_14 :=
(
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_x > b_x)) (PreH2 : (a_x >= b_x)) (PreH3 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) <= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH4 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) >= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH5 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH6 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH7 : ((b_x - gx ) >= 0)) (PreH8 : ((b_y - gy ) = 0)) (PreH9 : ((b_y - gy ) <= 0)) (PreH10 : ((a_x - gx ) >= 0)) (PreH11 : ((a_y - gy ) = 0)) (PreH12 : ((a_y - gy ) <= 0)) (PreH13 : ((-10000) <= gx)) (PreH14 : (gx <= 10000)) (PreH15 : ((-10000) <= gy)) (PreH16 : (gy <= 10000)) (PreH17 : ((-10000) <= a_x)) (PreH18 : (a_x <= 10000)) (PreH19 : ((-10000) <= a_y)) (PreH20 : (a_y <= 10000)) (PreH21 : ((-10000) <= b_x)) (PreH22 : (b_x <= 10000)) (PreH23 : ((-10000) <= b_y)) (PreH24 : (b_y <= 10000)),
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 1 ) ”
  &&  emp
) \/
(
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_x > b_x)) (PreH2 : (a_x >= b_x)) (PreH3 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) <= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH4 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) >= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH5 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH6 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH7 : ((b_x - gx ) >= 0)) (PreH8 : ((b_y - gy ) = 0)) (PreH9 : ((b_y - gy ) <= 0)) (PreH10 : ((a_x - gx ) >= 0)) (PreH11 : ((a_y - gy ) = 0)) (PreH12 : ((a_y - gy ) <= 0)) (PreH13 : ((-10000) <= gx)) (PreH14 : (gx <= 10000)) (PreH15 : ((-10000) <= gy)) (PreH16 : (gy <= 10000)) (PreH17 : ((-10000) <= a_x)) (PreH18 : (a_x <= 10000)) (PreH19 : ((-10000) <= a_y)) (PreH20 : (a_y <= 10000)) (PreH21 : ((-10000) <= b_x)) (PreH22 : (b_x <= 10000)) (PreH23 : ((-10000) <= b_y)) (PreH24 : (b_y <= 10000)),
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 1 ) ”
  &&  emp
).

Definition cmp_polar_values_return_wit_14_split_goal_1 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_x > b_x)) (PreH2 : (a_x >= b_x)) (PreH3 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) <= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH4 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) >= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH5 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH6 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH7 : ((b_x - gx ) >= 0)) (PreH8 : ((b_y - gy ) = 0)) (PreH9 : ((b_y - gy ) <= 0)) (PreH10 : ((a_x - gx ) >= 0)) (PreH11 : ((a_y - gy ) = 0)) (PreH12 : ((a_y - gy ) <= 0)) (PreH13 : ((-10000) <= gx)) (PreH14 : (gx <= 10000)) (PreH15 : ((-10000) <= gy)) (PreH16 : (gy <= 10000)) (PreH17 : ((-10000) <= a_x)) (PreH18 : (a_x <= 10000)) (PreH19 : ((-10000) <= a_y)) (PreH20 : (a_y <= 10000)) (PreH21 : ((-10000) <= b_x)) (PreH22 : (b_x <= 10000)) (PreH23 : ((-10000) <= b_y)) (PreH24 : (b_y <= 10000)),
  (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 1 )
.

Definition cmp_polar_values_return_wit_15 :=
(
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_x > b_x)) (PreH2 : (a_x >= b_x)) (PreH3 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) <= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH4 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) >= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH5 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH6 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH7 : ((b_x - gx ) < 0)) (PreH8 : ((b_y - gy ) = 0)) (PreH9 : ((b_y - gy ) <= 0)) (PreH10 : ((a_x - gx ) < 0)) (PreH11 : ((a_y - gy ) = 0)) (PreH12 : ((a_y - gy ) <= 0)) (PreH13 : ((-10000) <= gx)) (PreH14 : (gx <= 10000)) (PreH15 : ((-10000) <= gy)) (PreH16 : (gy <= 10000)) (PreH17 : ((-10000) <= a_x)) (PreH18 : (a_x <= 10000)) (PreH19 : ((-10000) <= a_y)) (PreH20 : (a_y <= 10000)) (PreH21 : ((-10000) <= b_x)) (PreH22 : (b_x <= 10000)) (PreH23 : ((-10000) <= b_y)) (PreH24 : (b_y <= 10000)),
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 1 ) ”
  &&  emp
) \/
(
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_x > b_x)) (PreH2 : (a_x >= b_x)) (PreH3 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) <= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH4 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) >= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH5 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH6 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH7 : ((b_x - gx ) < 0)) (PreH8 : ((b_y - gy ) = 0)) (PreH9 : ((b_y - gy ) <= 0)) (PreH10 : ((a_x - gx ) < 0)) (PreH11 : ((a_y - gy ) = 0)) (PreH12 : ((a_y - gy ) <= 0)) (PreH13 : ((-10000) <= gx)) (PreH14 : (gx <= 10000)) (PreH15 : ((-10000) <= gy)) (PreH16 : (gy <= 10000)) (PreH17 : ((-10000) <= a_x)) (PreH18 : (a_x <= 10000)) (PreH19 : ((-10000) <= a_y)) (PreH20 : (a_y <= 10000)) (PreH21 : ((-10000) <= b_x)) (PreH22 : (b_x <= 10000)) (PreH23 : ((-10000) <= b_y)) (PreH24 : (b_y <= 10000)),
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 1 ) ”
  &&  emp
).

Definition cmp_polar_values_return_wit_15_split_goal_1 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_x > b_x)) (PreH2 : (a_x >= b_x)) (PreH3 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) <= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH4 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) >= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH5 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH6 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH7 : ((b_x - gx ) < 0)) (PreH8 : ((b_y - gy ) = 0)) (PreH9 : ((b_y - gy ) <= 0)) (PreH10 : ((a_x - gx ) < 0)) (PreH11 : ((a_y - gy ) = 0)) (PreH12 : ((a_y - gy ) <= 0)) (PreH13 : ((-10000) <= gx)) (PreH14 : (gx <= 10000)) (PreH15 : ((-10000) <= gy)) (PreH16 : (gy <= 10000)) (PreH17 : ((-10000) <= a_x)) (PreH18 : (a_x <= 10000)) (PreH19 : ((-10000) <= a_y)) (PreH20 : (a_y <= 10000)) (PreH21 : ((-10000) <= b_x)) (PreH22 : (b_x <= 10000)) (PreH23 : ((-10000) <= b_y)) (PreH24 : (b_y <= 10000)),
  (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 1 )
.

Definition cmp_polar_values_return_wit_16 :=
(
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_x > b_x)) (PreH2 : (a_x >= b_x)) (PreH3 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) <= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH4 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) >= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH5 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH6 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH7 : ((b_y - gy ) <> 0)) (PreH8 : ((b_y - gy ) <= 0)) (PreH9 : ((a_y - gy ) <> 0)) (PreH10 : ((a_y - gy ) <= 0)) (PreH11 : ((-10000) <= gx)) (PreH12 : (gx <= 10000)) (PreH13 : ((-10000) <= gy)) (PreH14 : (gy <= 10000)) (PreH15 : ((-10000) <= a_x)) (PreH16 : (a_x <= 10000)) (PreH17 : ((-10000) <= a_y)) (PreH18 : (a_y <= 10000)) (PreH19 : ((-10000) <= b_x)) (PreH20 : (b_x <= 10000)) (PreH21 : ((-10000) <= b_y)) (PreH22 : (b_y <= 10000)),
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 1 ) ”
  &&  emp
) \/
(
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_x > b_x)) (PreH2 : (a_x >= b_x)) (PreH3 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) <= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH4 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) >= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH5 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH6 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH7 : ((b_y - gy ) <> 0)) (PreH8 : ((b_y - gy ) <= 0)) (PreH9 : ((a_y - gy ) <> 0)) (PreH10 : ((a_y - gy ) <= 0)) (PreH11 : ((-10000) <= gx)) (PreH12 : (gx <= 10000)) (PreH13 : ((-10000) <= gy)) (PreH14 : (gy <= 10000)) (PreH15 : ((-10000) <= a_x)) (PreH16 : (a_x <= 10000)) (PreH17 : ((-10000) <= a_y)) (PreH18 : (a_y <= 10000)) (PreH19 : ((-10000) <= b_x)) (PreH20 : (b_x <= 10000)) (PreH21 : ((-10000) <= b_y)) (PreH22 : (b_y <= 10000)),
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 1 ) ”
  &&  emp
).

Definition cmp_polar_values_return_wit_16_split_goal_1 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_x > b_x)) (PreH2 : (a_x >= b_x)) (PreH3 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) <= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH4 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) >= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH5 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH6 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH7 : ((b_y - gy ) <> 0)) (PreH8 : ((b_y - gy ) <= 0)) (PreH9 : ((a_y - gy ) <> 0)) (PreH10 : ((a_y - gy ) <= 0)) (PreH11 : ((-10000) <= gx)) (PreH12 : (gx <= 10000)) (PreH13 : ((-10000) <= gy)) (PreH14 : (gy <= 10000)) (PreH15 : ((-10000) <= a_x)) (PreH16 : (a_x <= 10000)) (PreH17 : ((-10000) <= a_y)) (PreH18 : (a_y <= 10000)) (PreH19 : ((-10000) <= b_x)) (PreH20 : (b_x <= 10000)) (PreH21 : ((-10000) <= b_y)) (PreH22 : (b_y <= 10000)),
  (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 1 )
.

Definition cmp_polar_values_return_wit_17 :=
(
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_x < b_x)) (PreH2 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) <= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH3 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) >= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH4 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH5 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH6 : ((b_y - gy ) > 0)) (PreH7 : ((a_y - gy ) > 0)) (PreH8 : ((-10000) <= gx)) (PreH9 : (gx <= 10000)) (PreH10 : ((-10000) <= gy)) (PreH11 : (gy <= 10000)) (PreH12 : ((-10000) <= a_x)) (PreH13 : (a_x <= 10000)) (PreH14 : ((-10000) <= a_y)) (PreH15 : (a_y <= 10000)) (PreH16 : ((-10000) <= b_x)) (PreH17 : (b_x <= 10000)) (PreH18 : ((-10000) <= b_y)) (PreH19 : (b_y <= 10000)),
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (-1) ) ”
  &&  emp
) \/
(
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_x < b_x)) (PreH2 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) <= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH3 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) >= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH4 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH5 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH6 : ((b_y - gy ) > 0)) (PreH7 : ((a_y - gy ) > 0)) (PreH8 : ((-10000) <= gx)) (PreH9 : (gx <= 10000)) (PreH10 : ((-10000) <= gy)) (PreH11 : (gy <= 10000)) (PreH12 : ((-10000) <= a_x)) (PreH13 : (a_x <= 10000)) (PreH14 : ((-10000) <= a_y)) (PreH15 : (a_y <= 10000)) (PreH16 : ((-10000) <= b_x)) (PreH17 : (b_x <= 10000)) (PreH18 : ((-10000) <= b_y)) (PreH19 : (b_y <= 10000)),
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (-1) ) ”
  &&  emp
).

Definition cmp_polar_values_return_wit_17_split_goal_1 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_x < b_x)) (PreH2 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) <= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH3 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) >= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH4 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH5 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH6 : ((b_y - gy ) > 0)) (PreH7 : ((a_y - gy ) > 0)) (PreH8 : ((-10000) <= gx)) (PreH9 : (gx <= 10000)) (PreH10 : ((-10000) <= gy)) (PreH11 : (gy <= 10000)) (PreH12 : ((-10000) <= a_x)) (PreH13 : (a_x <= 10000)) (PreH14 : ((-10000) <= a_y)) (PreH15 : (a_y <= 10000)) (PreH16 : ((-10000) <= b_x)) (PreH17 : (b_x <= 10000)) (PreH18 : ((-10000) <= b_y)) (PreH19 : (b_y <= 10000)),
  (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (-1) )
.

Definition cmp_polar_values_return_wit_18 :=
(
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_x < b_x)) (PreH2 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) <= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH3 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) >= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH4 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH5 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH6 : ((b_y - gy ) > 0)) (PreH7 : ((a_x - gx ) >= 0)) (PreH8 : ((a_y - gy ) = 0)) (PreH9 : ((a_y - gy ) <= 0)) (PreH10 : ((-10000) <= gx)) (PreH11 : (gx <= 10000)) (PreH12 : ((-10000) <= gy)) (PreH13 : (gy <= 10000)) (PreH14 : ((-10000) <= a_x)) (PreH15 : (a_x <= 10000)) (PreH16 : ((-10000) <= a_y)) (PreH17 : (a_y <= 10000)) (PreH18 : ((-10000) <= b_x)) (PreH19 : (b_x <= 10000)) (PreH20 : ((-10000) <= b_y)) (PreH21 : (b_y <= 10000)),
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (-1) ) ”
  &&  emp
) \/
(
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_x < b_x)) (PreH2 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) <= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH3 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) >= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH4 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH5 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH6 : ((b_y - gy ) > 0)) (PreH7 : ((a_x - gx ) >= 0)) (PreH8 : ((a_y - gy ) = 0)) (PreH9 : ((a_y - gy ) <= 0)) (PreH10 : ((-10000) <= gx)) (PreH11 : (gx <= 10000)) (PreH12 : ((-10000) <= gy)) (PreH13 : (gy <= 10000)) (PreH14 : ((-10000) <= a_x)) (PreH15 : (a_x <= 10000)) (PreH16 : ((-10000) <= a_y)) (PreH17 : (a_y <= 10000)) (PreH18 : ((-10000) <= b_x)) (PreH19 : (b_x <= 10000)) (PreH20 : ((-10000) <= b_y)) (PreH21 : (b_y <= 10000)),
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (-1) ) ”
  &&  emp
).

Definition cmp_polar_values_return_wit_18_split_goal_1 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_x < b_x)) (PreH2 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) <= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH3 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) >= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH4 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH5 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH6 : ((b_y - gy ) > 0)) (PreH7 : ((a_x - gx ) >= 0)) (PreH8 : ((a_y - gy ) = 0)) (PreH9 : ((a_y - gy ) <= 0)) (PreH10 : ((-10000) <= gx)) (PreH11 : (gx <= 10000)) (PreH12 : ((-10000) <= gy)) (PreH13 : (gy <= 10000)) (PreH14 : ((-10000) <= a_x)) (PreH15 : (a_x <= 10000)) (PreH16 : ((-10000) <= a_y)) (PreH17 : (a_y <= 10000)) (PreH18 : ((-10000) <= b_x)) (PreH19 : (b_x <= 10000)) (PreH20 : ((-10000) <= b_y)) (PreH21 : (b_y <= 10000)),
  (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (-1) )
.

Definition cmp_polar_values_return_wit_19 :=
(
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_x < b_x)) (PreH2 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) <= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH3 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) >= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH4 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH5 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH6 : ((b_x - gx ) >= 0)) (PreH7 : ((b_y - gy ) = 0)) (PreH8 : ((b_y - gy ) <= 0)) (PreH9 : ((a_y - gy ) > 0)) (PreH10 : ((-10000) <= gx)) (PreH11 : (gx <= 10000)) (PreH12 : ((-10000) <= gy)) (PreH13 : (gy <= 10000)) (PreH14 : ((-10000) <= a_x)) (PreH15 : (a_x <= 10000)) (PreH16 : ((-10000) <= a_y)) (PreH17 : (a_y <= 10000)) (PreH18 : ((-10000) <= b_x)) (PreH19 : (b_x <= 10000)) (PreH20 : ((-10000) <= b_y)) (PreH21 : (b_y <= 10000)),
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (-1) ) ”
  &&  emp
) \/
(
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_x < b_x)) (PreH2 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) <= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH3 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) >= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH4 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH5 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH6 : ((b_x - gx ) >= 0)) (PreH7 : ((b_y - gy ) = 0)) (PreH8 : ((b_y - gy ) <= 0)) (PreH9 : ((a_y - gy ) > 0)) (PreH10 : ((-10000) <= gx)) (PreH11 : (gx <= 10000)) (PreH12 : ((-10000) <= gy)) (PreH13 : (gy <= 10000)) (PreH14 : ((-10000) <= a_x)) (PreH15 : (a_x <= 10000)) (PreH16 : ((-10000) <= a_y)) (PreH17 : (a_y <= 10000)) (PreH18 : ((-10000) <= b_x)) (PreH19 : (b_x <= 10000)) (PreH20 : ((-10000) <= b_y)) (PreH21 : (b_y <= 10000)),
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (-1) ) ”
  &&  emp
).

Definition cmp_polar_values_return_wit_19_split_goal_1 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_x < b_x)) (PreH2 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) <= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH3 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) >= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH4 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH5 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH6 : ((b_x - gx ) >= 0)) (PreH7 : ((b_y - gy ) = 0)) (PreH8 : ((b_y - gy ) <= 0)) (PreH9 : ((a_y - gy ) > 0)) (PreH10 : ((-10000) <= gx)) (PreH11 : (gx <= 10000)) (PreH12 : ((-10000) <= gy)) (PreH13 : (gy <= 10000)) (PreH14 : ((-10000) <= a_x)) (PreH15 : (a_x <= 10000)) (PreH16 : ((-10000) <= a_y)) (PreH17 : (a_y <= 10000)) (PreH18 : ((-10000) <= b_x)) (PreH19 : (b_x <= 10000)) (PreH20 : ((-10000) <= b_y)) (PreH21 : (b_y <= 10000)),
  (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (-1) )
.

Definition cmp_polar_values_return_wit_20 :=
(
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_x < b_x)) (PreH2 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) <= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH3 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) >= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH4 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH5 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH6 : ((b_x - gx ) >= 0)) (PreH7 : ((b_y - gy ) = 0)) (PreH8 : ((b_y - gy ) <= 0)) (PreH9 : ((a_x - gx ) >= 0)) (PreH10 : ((a_y - gy ) = 0)) (PreH11 : ((a_y - gy ) <= 0)) (PreH12 : ((-10000) <= gx)) (PreH13 : (gx <= 10000)) (PreH14 : ((-10000) <= gy)) (PreH15 : (gy <= 10000)) (PreH16 : ((-10000) <= a_x)) (PreH17 : (a_x <= 10000)) (PreH18 : ((-10000) <= a_y)) (PreH19 : (a_y <= 10000)) (PreH20 : ((-10000) <= b_x)) (PreH21 : (b_x <= 10000)) (PreH22 : ((-10000) <= b_y)) (PreH23 : (b_y <= 10000)),
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (-1) ) ”
  &&  emp
) \/
(
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_x < b_x)) (PreH2 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) <= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH3 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) >= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH4 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH5 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH6 : ((b_x - gx ) >= 0)) (PreH7 : ((b_y - gy ) = 0)) (PreH8 : ((b_y - gy ) <= 0)) (PreH9 : ((a_x - gx ) >= 0)) (PreH10 : ((a_y - gy ) = 0)) (PreH11 : ((a_y - gy ) <= 0)) (PreH12 : ((-10000) <= gx)) (PreH13 : (gx <= 10000)) (PreH14 : ((-10000) <= gy)) (PreH15 : (gy <= 10000)) (PreH16 : ((-10000) <= a_x)) (PreH17 : (a_x <= 10000)) (PreH18 : ((-10000) <= a_y)) (PreH19 : (a_y <= 10000)) (PreH20 : ((-10000) <= b_x)) (PreH21 : (b_x <= 10000)) (PreH22 : ((-10000) <= b_y)) (PreH23 : (b_y <= 10000)),
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (-1) ) ”
  &&  emp
).

Definition cmp_polar_values_return_wit_20_split_goal_1 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_x < b_x)) (PreH2 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) <= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH3 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) >= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH4 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH5 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH6 : ((b_x - gx ) >= 0)) (PreH7 : ((b_y - gy ) = 0)) (PreH8 : ((b_y - gy ) <= 0)) (PreH9 : ((a_x - gx ) >= 0)) (PreH10 : ((a_y - gy ) = 0)) (PreH11 : ((a_y - gy ) <= 0)) (PreH12 : ((-10000) <= gx)) (PreH13 : (gx <= 10000)) (PreH14 : ((-10000) <= gy)) (PreH15 : (gy <= 10000)) (PreH16 : ((-10000) <= a_x)) (PreH17 : (a_x <= 10000)) (PreH18 : ((-10000) <= a_y)) (PreH19 : (a_y <= 10000)) (PreH20 : ((-10000) <= b_x)) (PreH21 : (b_x <= 10000)) (PreH22 : ((-10000) <= b_y)) (PreH23 : (b_y <= 10000)),
  (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (-1) )
.

Definition cmp_polar_values_return_wit_21 :=
(
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_x < b_x)) (PreH2 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) <= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH3 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) >= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH4 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH5 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH6 : ((b_x - gx ) < 0)) (PreH7 : ((b_y - gy ) = 0)) (PreH8 : ((b_y - gy ) <= 0)) (PreH9 : ((a_x - gx ) < 0)) (PreH10 : ((a_y - gy ) = 0)) (PreH11 : ((a_y - gy ) <= 0)) (PreH12 : ((-10000) <= gx)) (PreH13 : (gx <= 10000)) (PreH14 : ((-10000) <= gy)) (PreH15 : (gy <= 10000)) (PreH16 : ((-10000) <= a_x)) (PreH17 : (a_x <= 10000)) (PreH18 : ((-10000) <= a_y)) (PreH19 : (a_y <= 10000)) (PreH20 : ((-10000) <= b_x)) (PreH21 : (b_x <= 10000)) (PreH22 : ((-10000) <= b_y)) (PreH23 : (b_y <= 10000)),
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (-1) ) ”
  &&  emp
) \/
(
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_x < b_x)) (PreH2 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) <= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH3 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) >= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH4 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH5 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH6 : ((b_x - gx ) < 0)) (PreH7 : ((b_y - gy ) = 0)) (PreH8 : ((b_y - gy ) <= 0)) (PreH9 : ((a_x - gx ) < 0)) (PreH10 : ((a_y - gy ) = 0)) (PreH11 : ((a_y - gy ) <= 0)) (PreH12 : ((-10000) <= gx)) (PreH13 : (gx <= 10000)) (PreH14 : ((-10000) <= gy)) (PreH15 : (gy <= 10000)) (PreH16 : ((-10000) <= a_x)) (PreH17 : (a_x <= 10000)) (PreH18 : ((-10000) <= a_y)) (PreH19 : (a_y <= 10000)) (PreH20 : ((-10000) <= b_x)) (PreH21 : (b_x <= 10000)) (PreH22 : ((-10000) <= b_y)) (PreH23 : (b_y <= 10000)),
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (-1) ) ”
  &&  emp
).

Definition cmp_polar_values_return_wit_21_split_goal_1 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_x < b_x)) (PreH2 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) <= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH3 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) >= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH4 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH5 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH6 : ((b_x - gx ) < 0)) (PreH7 : ((b_y - gy ) = 0)) (PreH8 : ((b_y - gy ) <= 0)) (PreH9 : ((a_x - gx ) < 0)) (PreH10 : ((a_y - gy ) = 0)) (PreH11 : ((a_y - gy ) <= 0)) (PreH12 : ((-10000) <= gx)) (PreH13 : (gx <= 10000)) (PreH14 : ((-10000) <= gy)) (PreH15 : (gy <= 10000)) (PreH16 : ((-10000) <= a_x)) (PreH17 : (a_x <= 10000)) (PreH18 : ((-10000) <= a_y)) (PreH19 : (a_y <= 10000)) (PreH20 : ((-10000) <= b_x)) (PreH21 : (b_x <= 10000)) (PreH22 : ((-10000) <= b_y)) (PreH23 : (b_y <= 10000)),
  (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (-1) )
.

Definition cmp_polar_values_return_wit_22 :=
(
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_x < b_x)) (PreH2 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) <= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH3 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) >= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH4 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH5 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH6 : ((b_y - gy ) <> 0)) (PreH7 : ((b_y - gy ) <= 0)) (PreH8 : ((a_y - gy ) <> 0)) (PreH9 : ((a_y - gy ) <= 0)) (PreH10 : ((-10000) <= gx)) (PreH11 : (gx <= 10000)) (PreH12 : ((-10000) <= gy)) (PreH13 : (gy <= 10000)) (PreH14 : ((-10000) <= a_x)) (PreH15 : (a_x <= 10000)) (PreH16 : ((-10000) <= a_y)) (PreH17 : (a_y <= 10000)) (PreH18 : ((-10000) <= b_x)) (PreH19 : (b_x <= 10000)) (PreH20 : ((-10000) <= b_y)) (PreH21 : (b_y <= 10000)),
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (-1) ) ”
  &&  emp
) \/
(
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_x < b_x)) (PreH2 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) <= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH3 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) >= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH4 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH5 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH6 : ((b_y - gy ) <> 0)) (PreH7 : ((b_y - gy ) <= 0)) (PreH8 : ((a_y - gy ) <> 0)) (PreH9 : ((a_y - gy ) <= 0)) (PreH10 : ((-10000) <= gx)) (PreH11 : (gx <= 10000)) (PreH12 : ((-10000) <= gy)) (PreH13 : (gy <= 10000)) (PreH14 : ((-10000) <= a_x)) (PreH15 : (a_x <= 10000)) (PreH16 : ((-10000) <= a_y)) (PreH17 : (a_y <= 10000)) (PreH18 : ((-10000) <= b_x)) (PreH19 : (b_x <= 10000)) (PreH20 : ((-10000) <= b_y)) (PreH21 : (b_y <= 10000)),
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (-1) ) ”
  &&  emp
).

Definition cmp_polar_values_return_wit_22_split_goal_1 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_x < b_x)) (PreH2 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) <= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH3 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) >= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH4 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH5 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH6 : ((b_y - gy ) <> 0)) (PreH7 : ((b_y - gy ) <= 0)) (PreH8 : ((a_y - gy ) <> 0)) (PreH9 : ((a_y - gy ) <= 0)) (PreH10 : ((-10000) <= gx)) (PreH11 : (gx <= 10000)) (PreH12 : ((-10000) <= gy)) (PreH13 : (gy <= 10000)) (PreH14 : ((-10000) <= a_x)) (PreH15 : (a_x <= 10000)) (PreH16 : ((-10000) <= a_y)) (PreH17 : (a_y <= 10000)) (PreH18 : ((-10000) <= b_x)) (PreH19 : (b_x <= 10000)) (PreH20 : ((-10000) <= b_y)) (PreH21 : (b_y <= 10000)),
  (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (-1) )
.

Definition cmp_polar_values_return_wit_23 :=
(
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) > (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH2 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) >= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH3 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH4 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH5 : ((b_y - gy ) > 0)) (PreH6 : ((a_y - gy ) > 0)) (PreH7 : ((-10000) <= gx)) (PreH8 : (gx <= 10000)) (PreH9 : ((-10000) <= gy)) (PreH10 : (gy <= 10000)) (PreH11 : ((-10000) <= a_x)) (PreH12 : (a_x <= 10000)) (PreH13 : ((-10000) <= a_y)) (PreH14 : (a_y <= 10000)) (PreH15 : ((-10000) <= b_x)) (PreH16 : (b_x <= 10000)) (PreH17 : ((-10000) <= b_y)) (PreH18 : (b_y <= 10000)),
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 1 ) ”
  &&  emp
) \/
(
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) > (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH2 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) >= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH3 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH4 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH5 : ((b_y - gy ) > 0)) (PreH6 : ((a_y - gy ) > 0)) (PreH7 : ((-10000) <= gx)) (PreH8 : (gx <= 10000)) (PreH9 : ((-10000) <= gy)) (PreH10 : (gy <= 10000)) (PreH11 : ((-10000) <= a_x)) (PreH12 : (a_x <= 10000)) (PreH13 : ((-10000) <= a_y)) (PreH14 : (a_y <= 10000)) (PreH15 : ((-10000) <= b_x)) (PreH16 : (b_x <= 10000)) (PreH17 : ((-10000) <= b_y)) (PreH18 : (b_y <= 10000)),
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 1 ) ”
  &&  emp
).

Definition cmp_polar_values_return_wit_23_split_goal_1 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) > (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH2 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) >= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH3 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH4 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH5 : ((b_y - gy ) > 0)) (PreH6 : ((a_y - gy ) > 0)) (PreH7 : ((-10000) <= gx)) (PreH8 : (gx <= 10000)) (PreH9 : ((-10000) <= gy)) (PreH10 : (gy <= 10000)) (PreH11 : ((-10000) <= a_x)) (PreH12 : (a_x <= 10000)) (PreH13 : ((-10000) <= a_y)) (PreH14 : (a_y <= 10000)) (PreH15 : ((-10000) <= b_x)) (PreH16 : (b_x <= 10000)) (PreH17 : ((-10000) <= b_y)) (PreH18 : (b_y <= 10000)),
  (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 1 )
.

Definition cmp_polar_values_return_wit_24 :=
(
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) > (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH2 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) >= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH3 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH4 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH5 : ((b_y - gy ) > 0)) (PreH6 : ((a_x - gx ) >= 0)) (PreH7 : ((a_y - gy ) = 0)) (PreH8 : ((a_y - gy ) <= 0)) (PreH9 : ((-10000) <= gx)) (PreH10 : (gx <= 10000)) (PreH11 : ((-10000) <= gy)) (PreH12 : (gy <= 10000)) (PreH13 : ((-10000) <= a_x)) (PreH14 : (a_x <= 10000)) (PreH15 : ((-10000) <= a_y)) (PreH16 : (a_y <= 10000)) (PreH17 : ((-10000) <= b_x)) (PreH18 : (b_x <= 10000)) (PreH19 : ((-10000) <= b_y)) (PreH20 : (b_y <= 10000)),
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 1 ) ”
  &&  emp
) \/
(
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) > (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH2 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) >= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH3 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH4 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH5 : ((b_y - gy ) > 0)) (PreH6 : ((a_x - gx ) >= 0)) (PreH7 : ((a_y - gy ) = 0)) (PreH8 : ((a_y - gy ) <= 0)) (PreH9 : ((-10000) <= gx)) (PreH10 : (gx <= 10000)) (PreH11 : ((-10000) <= gy)) (PreH12 : (gy <= 10000)) (PreH13 : ((-10000) <= a_x)) (PreH14 : (a_x <= 10000)) (PreH15 : ((-10000) <= a_y)) (PreH16 : (a_y <= 10000)) (PreH17 : ((-10000) <= b_x)) (PreH18 : (b_x <= 10000)) (PreH19 : ((-10000) <= b_y)) (PreH20 : (b_y <= 10000)),
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 1 ) ”
  &&  emp
).

Definition cmp_polar_values_return_wit_24_split_goal_1 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) > (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH2 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) >= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH3 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH4 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH5 : ((b_y - gy ) > 0)) (PreH6 : ((a_x - gx ) >= 0)) (PreH7 : ((a_y - gy ) = 0)) (PreH8 : ((a_y - gy ) <= 0)) (PreH9 : ((-10000) <= gx)) (PreH10 : (gx <= 10000)) (PreH11 : ((-10000) <= gy)) (PreH12 : (gy <= 10000)) (PreH13 : ((-10000) <= a_x)) (PreH14 : (a_x <= 10000)) (PreH15 : ((-10000) <= a_y)) (PreH16 : (a_y <= 10000)) (PreH17 : ((-10000) <= b_x)) (PreH18 : (b_x <= 10000)) (PreH19 : ((-10000) <= b_y)) (PreH20 : (b_y <= 10000)),
  (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 1 )
.

Definition cmp_polar_values_return_wit_25 :=
(
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) > (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH2 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) >= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH3 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH4 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH5 : ((b_x - gx ) >= 0)) (PreH6 : ((b_y - gy ) = 0)) (PreH7 : ((b_y - gy ) <= 0)) (PreH8 : ((a_y - gy ) > 0)) (PreH9 : ((-10000) <= gx)) (PreH10 : (gx <= 10000)) (PreH11 : ((-10000) <= gy)) (PreH12 : (gy <= 10000)) (PreH13 : ((-10000) <= a_x)) (PreH14 : (a_x <= 10000)) (PreH15 : ((-10000) <= a_y)) (PreH16 : (a_y <= 10000)) (PreH17 : ((-10000) <= b_x)) (PreH18 : (b_x <= 10000)) (PreH19 : ((-10000) <= b_y)) (PreH20 : (b_y <= 10000)),
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 1 ) ”
  &&  emp
) \/
(
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) > (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH2 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) >= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH3 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH4 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH5 : ((b_x - gx ) >= 0)) (PreH6 : ((b_y - gy ) = 0)) (PreH7 : ((b_y - gy ) <= 0)) (PreH8 : ((a_y - gy ) > 0)) (PreH9 : ((-10000) <= gx)) (PreH10 : (gx <= 10000)) (PreH11 : ((-10000) <= gy)) (PreH12 : (gy <= 10000)) (PreH13 : ((-10000) <= a_x)) (PreH14 : (a_x <= 10000)) (PreH15 : ((-10000) <= a_y)) (PreH16 : (a_y <= 10000)) (PreH17 : ((-10000) <= b_x)) (PreH18 : (b_x <= 10000)) (PreH19 : ((-10000) <= b_y)) (PreH20 : (b_y <= 10000)),
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 1 ) ”
  &&  emp
).

Definition cmp_polar_values_return_wit_25_split_goal_1 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) > (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH2 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) >= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH3 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH4 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH5 : ((b_x - gx ) >= 0)) (PreH6 : ((b_y - gy ) = 0)) (PreH7 : ((b_y - gy ) <= 0)) (PreH8 : ((a_y - gy ) > 0)) (PreH9 : ((-10000) <= gx)) (PreH10 : (gx <= 10000)) (PreH11 : ((-10000) <= gy)) (PreH12 : (gy <= 10000)) (PreH13 : ((-10000) <= a_x)) (PreH14 : (a_x <= 10000)) (PreH15 : ((-10000) <= a_y)) (PreH16 : (a_y <= 10000)) (PreH17 : ((-10000) <= b_x)) (PreH18 : (b_x <= 10000)) (PreH19 : ((-10000) <= b_y)) (PreH20 : (b_y <= 10000)),
  (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 1 )
.

Definition cmp_polar_values_return_wit_26 :=
(
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) > (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH2 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) >= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH3 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH4 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH5 : ((b_x - gx ) >= 0)) (PreH6 : ((b_y - gy ) = 0)) (PreH7 : ((b_y - gy ) <= 0)) (PreH8 : ((a_x - gx ) >= 0)) (PreH9 : ((a_y - gy ) = 0)) (PreH10 : ((a_y - gy ) <= 0)) (PreH11 : ((-10000) <= gx)) (PreH12 : (gx <= 10000)) (PreH13 : ((-10000) <= gy)) (PreH14 : (gy <= 10000)) (PreH15 : ((-10000) <= a_x)) (PreH16 : (a_x <= 10000)) (PreH17 : ((-10000) <= a_y)) (PreH18 : (a_y <= 10000)) (PreH19 : ((-10000) <= b_x)) (PreH20 : (b_x <= 10000)) (PreH21 : ((-10000) <= b_y)) (PreH22 : (b_y <= 10000)),
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 1 ) ”
  &&  emp
) \/
(
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) > (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH2 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) >= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH3 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH4 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH5 : ((b_x - gx ) >= 0)) (PreH6 : ((b_y - gy ) = 0)) (PreH7 : ((b_y - gy ) <= 0)) (PreH8 : ((a_x - gx ) >= 0)) (PreH9 : ((a_y - gy ) = 0)) (PreH10 : ((a_y - gy ) <= 0)) (PreH11 : ((-10000) <= gx)) (PreH12 : (gx <= 10000)) (PreH13 : ((-10000) <= gy)) (PreH14 : (gy <= 10000)) (PreH15 : ((-10000) <= a_x)) (PreH16 : (a_x <= 10000)) (PreH17 : ((-10000) <= a_y)) (PreH18 : (a_y <= 10000)) (PreH19 : ((-10000) <= b_x)) (PreH20 : (b_x <= 10000)) (PreH21 : ((-10000) <= b_y)) (PreH22 : (b_y <= 10000)),
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 1 ) ”
  &&  emp
).

Definition cmp_polar_values_return_wit_26_split_goal_1 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) > (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH2 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) >= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH3 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH4 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH5 : ((b_x - gx ) >= 0)) (PreH6 : ((b_y - gy ) = 0)) (PreH7 : ((b_y - gy ) <= 0)) (PreH8 : ((a_x - gx ) >= 0)) (PreH9 : ((a_y - gy ) = 0)) (PreH10 : ((a_y - gy ) <= 0)) (PreH11 : ((-10000) <= gx)) (PreH12 : (gx <= 10000)) (PreH13 : ((-10000) <= gy)) (PreH14 : (gy <= 10000)) (PreH15 : ((-10000) <= a_x)) (PreH16 : (a_x <= 10000)) (PreH17 : ((-10000) <= a_y)) (PreH18 : (a_y <= 10000)) (PreH19 : ((-10000) <= b_x)) (PreH20 : (b_x <= 10000)) (PreH21 : ((-10000) <= b_y)) (PreH22 : (b_y <= 10000)),
  (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 1 )
.

Definition cmp_polar_values_return_wit_27 :=
(
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) > (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH2 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) >= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH3 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH4 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH5 : ((b_x - gx ) < 0)) (PreH6 : ((b_y - gy ) = 0)) (PreH7 : ((b_y - gy ) <= 0)) (PreH8 : ((a_x - gx ) < 0)) (PreH9 : ((a_y - gy ) = 0)) (PreH10 : ((a_y - gy ) <= 0)) (PreH11 : ((-10000) <= gx)) (PreH12 : (gx <= 10000)) (PreH13 : ((-10000) <= gy)) (PreH14 : (gy <= 10000)) (PreH15 : ((-10000) <= a_x)) (PreH16 : (a_x <= 10000)) (PreH17 : ((-10000) <= a_y)) (PreH18 : (a_y <= 10000)) (PreH19 : ((-10000) <= b_x)) (PreH20 : (b_x <= 10000)) (PreH21 : ((-10000) <= b_y)) (PreH22 : (b_y <= 10000)),
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 1 ) ”
  &&  emp
) \/
(
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) > (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH2 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) >= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH3 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH4 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH5 : ((b_x - gx ) < 0)) (PreH6 : ((b_y - gy ) = 0)) (PreH7 : ((b_y - gy ) <= 0)) (PreH8 : ((a_x - gx ) < 0)) (PreH9 : ((a_y - gy ) = 0)) (PreH10 : ((a_y - gy ) <= 0)) (PreH11 : ((-10000) <= gx)) (PreH12 : (gx <= 10000)) (PreH13 : ((-10000) <= gy)) (PreH14 : (gy <= 10000)) (PreH15 : ((-10000) <= a_x)) (PreH16 : (a_x <= 10000)) (PreH17 : ((-10000) <= a_y)) (PreH18 : (a_y <= 10000)) (PreH19 : ((-10000) <= b_x)) (PreH20 : (b_x <= 10000)) (PreH21 : ((-10000) <= b_y)) (PreH22 : (b_y <= 10000)),
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 1 ) ”
  &&  emp
).

Definition cmp_polar_values_return_wit_27_split_goal_1 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) > (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH2 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) >= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH3 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH4 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH5 : ((b_x - gx ) < 0)) (PreH6 : ((b_y - gy ) = 0)) (PreH7 : ((b_y - gy ) <= 0)) (PreH8 : ((a_x - gx ) < 0)) (PreH9 : ((a_y - gy ) = 0)) (PreH10 : ((a_y - gy ) <= 0)) (PreH11 : ((-10000) <= gx)) (PreH12 : (gx <= 10000)) (PreH13 : ((-10000) <= gy)) (PreH14 : (gy <= 10000)) (PreH15 : ((-10000) <= a_x)) (PreH16 : (a_x <= 10000)) (PreH17 : ((-10000) <= a_y)) (PreH18 : (a_y <= 10000)) (PreH19 : ((-10000) <= b_x)) (PreH20 : (b_x <= 10000)) (PreH21 : ((-10000) <= b_y)) (PreH22 : (b_y <= 10000)),
  (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 1 )
.

Definition cmp_polar_values_return_wit_28 :=
(
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) > (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH2 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) >= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH3 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH4 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH5 : ((b_y - gy ) <> 0)) (PreH6 : ((b_y - gy ) <= 0)) (PreH7 : ((a_y - gy ) <> 0)) (PreH8 : ((a_y - gy ) <= 0)) (PreH9 : ((-10000) <= gx)) (PreH10 : (gx <= 10000)) (PreH11 : ((-10000) <= gy)) (PreH12 : (gy <= 10000)) (PreH13 : ((-10000) <= a_x)) (PreH14 : (a_x <= 10000)) (PreH15 : ((-10000) <= a_y)) (PreH16 : (a_y <= 10000)) (PreH17 : ((-10000) <= b_x)) (PreH18 : (b_x <= 10000)) (PreH19 : ((-10000) <= b_y)) (PreH20 : (b_y <= 10000)),
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 1 ) ”
  &&  emp
) \/
(
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) > (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH2 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) >= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH3 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH4 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH5 : ((b_y - gy ) <> 0)) (PreH6 : ((b_y - gy ) <= 0)) (PreH7 : ((a_y - gy ) <> 0)) (PreH8 : ((a_y - gy ) <= 0)) (PreH9 : ((-10000) <= gx)) (PreH10 : (gx <= 10000)) (PreH11 : ((-10000) <= gy)) (PreH12 : (gy <= 10000)) (PreH13 : ((-10000) <= a_x)) (PreH14 : (a_x <= 10000)) (PreH15 : ((-10000) <= a_y)) (PreH16 : (a_y <= 10000)) (PreH17 : ((-10000) <= b_x)) (PreH18 : (b_x <= 10000)) (PreH19 : ((-10000) <= b_y)) (PreH20 : (b_y <= 10000)),
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 1 ) ”
  &&  emp
).

Definition cmp_polar_values_return_wit_28_split_goal_1 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) > (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH2 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) >= (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH3 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH4 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH5 : ((b_y - gy ) <> 0)) (PreH6 : ((b_y - gy ) <= 0)) (PreH7 : ((a_y - gy ) <> 0)) (PreH8 : ((a_y - gy ) <= 0)) (PreH9 : ((-10000) <= gx)) (PreH10 : (gx <= 10000)) (PreH11 : ((-10000) <= gy)) (PreH12 : (gy <= 10000)) (PreH13 : ((-10000) <= a_x)) (PreH14 : (a_x <= 10000)) (PreH15 : ((-10000) <= a_y)) (PreH16 : (a_y <= 10000)) (PreH17 : ((-10000) <= b_x)) (PreH18 : (b_x <= 10000)) (PreH19 : ((-10000) <= b_y)) (PreH20 : (b_y <= 10000)),
  (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 1 )
.

Definition cmp_polar_values_return_wit_29 :=
(
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) < (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH2 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH3 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH4 : ((b_y - gy ) > 0)) (PreH5 : ((a_y - gy ) > 0)) (PreH6 : ((-10000) <= gx)) (PreH7 : (gx <= 10000)) (PreH8 : ((-10000) <= gy)) (PreH9 : (gy <= 10000)) (PreH10 : ((-10000) <= a_x)) (PreH11 : (a_x <= 10000)) (PreH12 : ((-10000) <= a_y)) (PreH13 : (a_y <= 10000)) (PreH14 : ((-10000) <= b_x)) (PreH15 : (b_x <= 10000)) (PreH16 : ((-10000) <= b_y)) (PreH17 : (b_y <= 10000)),
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (-1) ) ”
  &&  emp
) \/
(
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) < (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH2 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH3 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH4 : ((b_y - gy ) > 0)) (PreH5 : ((a_y - gy ) > 0)) (PreH6 : ((-10000) <= gx)) (PreH7 : (gx <= 10000)) (PreH8 : ((-10000) <= gy)) (PreH9 : (gy <= 10000)) (PreH10 : ((-10000) <= a_x)) (PreH11 : (a_x <= 10000)) (PreH12 : ((-10000) <= a_y)) (PreH13 : (a_y <= 10000)) (PreH14 : ((-10000) <= b_x)) (PreH15 : (b_x <= 10000)) (PreH16 : ((-10000) <= b_y)) (PreH17 : (b_y <= 10000)),
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (-1) ) ”
  &&  emp
).

Definition cmp_polar_values_return_wit_29_split_goal_1 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) < (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH2 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH3 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH4 : ((b_y - gy ) > 0)) (PreH5 : ((a_y - gy ) > 0)) (PreH6 : ((-10000) <= gx)) (PreH7 : (gx <= 10000)) (PreH8 : ((-10000) <= gy)) (PreH9 : (gy <= 10000)) (PreH10 : ((-10000) <= a_x)) (PreH11 : (a_x <= 10000)) (PreH12 : ((-10000) <= a_y)) (PreH13 : (a_y <= 10000)) (PreH14 : ((-10000) <= b_x)) (PreH15 : (b_x <= 10000)) (PreH16 : ((-10000) <= b_y)) (PreH17 : (b_y <= 10000)),
  (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (-1) )
.

Definition cmp_polar_values_return_wit_30 :=
(
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) < (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH2 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH3 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH4 : ((b_y - gy ) > 0)) (PreH5 : ((a_x - gx ) >= 0)) (PreH6 : ((a_y - gy ) = 0)) (PreH7 : ((a_y - gy ) <= 0)) (PreH8 : ((-10000) <= gx)) (PreH9 : (gx <= 10000)) (PreH10 : ((-10000) <= gy)) (PreH11 : (gy <= 10000)) (PreH12 : ((-10000) <= a_x)) (PreH13 : (a_x <= 10000)) (PreH14 : ((-10000) <= a_y)) (PreH15 : (a_y <= 10000)) (PreH16 : ((-10000) <= b_x)) (PreH17 : (b_x <= 10000)) (PreH18 : ((-10000) <= b_y)) (PreH19 : (b_y <= 10000)),
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (-1) ) ”
  &&  emp
) \/
(
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) < (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH2 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH3 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH4 : ((b_y - gy ) > 0)) (PreH5 : ((a_x - gx ) >= 0)) (PreH6 : ((a_y - gy ) = 0)) (PreH7 : ((a_y - gy ) <= 0)) (PreH8 : ((-10000) <= gx)) (PreH9 : (gx <= 10000)) (PreH10 : ((-10000) <= gy)) (PreH11 : (gy <= 10000)) (PreH12 : ((-10000) <= a_x)) (PreH13 : (a_x <= 10000)) (PreH14 : ((-10000) <= a_y)) (PreH15 : (a_y <= 10000)) (PreH16 : ((-10000) <= b_x)) (PreH17 : (b_x <= 10000)) (PreH18 : ((-10000) <= b_y)) (PreH19 : (b_y <= 10000)),
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (-1) ) ”
  &&  emp
).

Definition cmp_polar_values_return_wit_30_split_goal_1 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) < (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH2 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH3 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH4 : ((b_y - gy ) > 0)) (PreH5 : ((a_x - gx ) >= 0)) (PreH6 : ((a_y - gy ) = 0)) (PreH7 : ((a_y - gy ) <= 0)) (PreH8 : ((-10000) <= gx)) (PreH9 : (gx <= 10000)) (PreH10 : ((-10000) <= gy)) (PreH11 : (gy <= 10000)) (PreH12 : ((-10000) <= a_x)) (PreH13 : (a_x <= 10000)) (PreH14 : ((-10000) <= a_y)) (PreH15 : (a_y <= 10000)) (PreH16 : ((-10000) <= b_x)) (PreH17 : (b_x <= 10000)) (PreH18 : ((-10000) <= b_y)) (PreH19 : (b_y <= 10000)),
  (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (-1) )
.

Definition cmp_polar_values_return_wit_31 :=
(
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) < (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH2 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH3 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH4 : ((b_x - gx ) >= 0)) (PreH5 : ((b_y - gy ) = 0)) (PreH6 : ((b_y - gy ) <= 0)) (PreH7 : ((a_y - gy ) > 0)) (PreH8 : ((-10000) <= gx)) (PreH9 : (gx <= 10000)) (PreH10 : ((-10000) <= gy)) (PreH11 : (gy <= 10000)) (PreH12 : ((-10000) <= a_x)) (PreH13 : (a_x <= 10000)) (PreH14 : ((-10000) <= a_y)) (PreH15 : (a_y <= 10000)) (PreH16 : ((-10000) <= b_x)) (PreH17 : (b_x <= 10000)) (PreH18 : ((-10000) <= b_y)) (PreH19 : (b_y <= 10000)),
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (-1) ) ”
  &&  emp
) \/
(
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) < (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH2 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH3 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH4 : ((b_x - gx ) >= 0)) (PreH5 : ((b_y - gy ) = 0)) (PreH6 : ((b_y - gy ) <= 0)) (PreH7 : ((a_y - gy ) > 0)) (PreH8 : ((-10000) <= gx)) (PreH9 : (gx <= 10000)) (PreH10 : ((-10000) <= gy)) (PreH11 : (gy <= 10000)) (PreH12 : ((-10000) <= a_x)) (PreH13 : (a_x <= 10000)) (PreH14 : ((-10000) <= a_y)) (PreH15 : (a_y <= 10000)) (PreH16 : ((-10000) <= b_x)) (PreH17 : (b_x <= 10000)) (PreH18 : ((-10000) <= b_y)) (PreH19 : (b_y <= 10000)),
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (-1) ) ”
  &&  emp
).

Definition cmp_polar_values_return_wit_31_split_goal_1 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) < (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH2 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH3 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH4 : ((b_x - gx ) >= 0)) (PreH5 : ((b_y - gy ) = 0)) (PreH6 : ((b_y - gy ) <= 0)) (PreH7 : ((a_y - gy ) > 0)) (PreH8 : ((-10000) <= gx)) (PreH9 : (gx <= 10000)) (PreH10 : ((-10000) <= gy)) (PreH11 : (gy <= 10000)) (PreH12 : ((-10000) <= a_x)) (PreH13 : (a_x <= 10000)) (PreH14 : ((-10000) <= a_y)) (PreH15 : (a_y <= 10000)) (PreH16 : ((-10000) <= b_x)) (PreH17 : (b_x <= 10000)) (PreH18 : ((-10000) <= b_y)) (PreH19 : (b_y <= 10000)),
  (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (-1) )
.

Definition cmp_polar_values_return_wit_32 :=
(
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) < (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH2 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH3 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH4 : ((b_x - gx ) >= 0)) (PreH5 : ((b_y - gy ) = 0)) (PreH6 : ((b_y - gy ) <= 0)) (PreH7 : ((a_x - gx ) >= 0)) (PreH8 : ((a_y - gy ) = 0)) (PreH9 : ((a_y - gy ) <= 0)) (PreH10 : ((-10000) <= gx)) (PreH11 : (gx <= 10000)) (PreH12 : ((-10000) <= gy)) (PreH13 : (gy <= 10000)) (PreH14 : ((-10000) <= a_x)) (PreH15 : (a_x <= 10000)) (PreH16 : ((-10000) <= a_y)) (PreH17 : (a_y <= 10000)) (PreH18 : ((-10000) <= b_x)) (PreH19 : (b_x <= 10000)) (PreH20 : ((-10000) <= b_y)) (PreH21 : (b_y <= 10000)),
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (-1) ) ”
  &&  emp
) \/
(
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) < (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH2 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH3 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH4 : ((b_x - gx ) >= 0)) (PreH5 : ((b_y - gy ) = 0)) (PreH6 : ((b_y - gy ) <= 0)) (PreH7 : ((a_x - gx ) >= 0)) (PreH8 : ((a_y - gy ) = 0)) (PreH9 : ((a_y - gy ) <= 0)) (PreH10 : ((-10000) <= gx)) (PreH11 : (gx <= 10000)) (PreH12 : ((-10000) <= gy)) (PreH13 : (gy <= 10000)) (PreH14 : ((-10000) <= a_x)) (PreH15 : (a_x <= 10000)) (PreH16 : ((-10000) <= a_y)) (PreH17 : (a_y <= 10000)) (PreH18 : ((-10000) <= b_x)) (PreH19 : (b_x <= 10000)) (PreH20 : ((-10000) <= b_y)) (PreH21 : (b_y <= 10000)),
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (-1) ) ”
  &&  emp
).

Definition cmp_polar_values_return_wit_32_split_goal_1 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) < (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH2 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH3 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH4 : ((b_x - gx ) >= 0)) (PreH5 : ((b_y - gy ) = 0)) (PreH6 : ((b_y - gy ) <= 0)) (PreH7 : ((a_x - gx ) >= 0)) (PreH8 : ((a_y - gy ) = 0)) (PreH9 : ((a_y - gy ) <= 0)) (PreH10 : ((-10000) <= gx)) (PreH11 : (gx <= 10000)) (PreH12 : ((-10000) <= gy)) (PreH13 : (gy <= 10000)) (PreH14 : ((-10000) <= a_x)) (PreH15 : (a_x <= 10000)) (PreH16 : ((-10000) <= a_y)) (PreH17 : (a_y <= 10000)) (PreH18 : ((-10000) <= b_x)) (PreH19 : (b_x <= 10000)) (PreH20 : ((-10000) <= b_y)) (PreH21 : (b_y <= 10000)),
  (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (-1) )
.

Definition cmp_polar_values_return_wit_33 :=
(
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) < (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH2 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH3 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH4 : ((b_x - gx ) < 0)) (PreH5 : ((b_y - gy ) = 0)) (PreH6 : ((b_y - gy ) <= 0)) (PreH7 : ((a_x - gx ) < 0)) (PreH8 : ((a_y - gy ) = 0)) (PreH9 : ((a_y - gy ) <= 0)) (PreH10 : ((-10000) <= gx)) (PreH11 : (gx <= 10000)) (PreH12 : ((-10000) <= gy)) (PreH13 : (gy <= 10000)) (PreH14 : ((-10000) <= a_x)) (PreH15 : (a_x <= 10000)) (PreH16 : ((-10000) <= a_y)) (PreH17 : (a_y <= 10000)) (PreH18 : ((-10000) <= b_x)) (PreH19 : (b_x <= 10000)) (PreH20 : ((-10000) <= b_y)) (PreH21 : (b_y <= 10000)),
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (-1) ) ”
  &&  emp
) \/
(
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) < (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH2 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH3 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH4 : ((b_x - gx ) < 0)) (PreH5 : ((b_y - gy ) = 0)) (PreH6 : ((b_y - gy ) <= 0)) (PreH7 : ((a_x - gx ) < 0)) (PreH8 : ((a_y - gy ) = 0)) (PreH9 : ((a_y - gy ) <= 0)) (PreH10 : ((-10000) <= gx)) (PreH11 : (gx <= 10000)) (PreH12 : ((-10000) <= gy)) (PreH13 : (gy <= 10000)) (PreH14 : ((-10000) <= a_x)) (PreH15 : (a_x <= 10000)) (PreH16 : ((-10000) <= a_y)) (PreH17 : (a_y <= 10000)) (PreH18 : ((-10000) <= b_x)) (PreH19 : (b_x <= 10000)) (PreH20 : ((-10000) <= b_y)) (PreH21 : (b_y <= 10000)),
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (-1) ) ”
  &&  emp
).

Definition cmp_polar_values_return_wit_33_split_goal_1 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) < (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH2 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH3 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH4 : ((b_x - gx ) < 0)) (PreH5 : ((b_y - gy ) = 0)) (PreH6 : ((b_y - gy ) <= 0)) (PreH7 : ((a_x - gx ) < 0)) (PreH8 : ((a_y - gy ) = 0)) (PreH9 : ((a_y - gy ) <= 0)) (PreH10 : ((-10000) <= gx)) (PreH11 : (gx <= 10000)) (PreH12 : ((-10000) <= gy)) (PreH13 : (gy <= 10000)) (PreH14 : ((-10000) <= a_x)) (PreH15 : (a_x <= 10000)) (PreH16 : ((-10000) <= a_y)) (PreH17 : (a_y <= 10000)) (PreH18 : ((-10000) <= b_x)) (PreH19 : (b_x <= 10000)) (PreH20 : ((-10000) <= b_y)) (PreH21 : (b_y <= 10000)),
  (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (-1) )
.

Definition cmp_polar_values_return_wit_34 :=
(
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) < (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH2 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH3 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH4 : ((b_y - gy ) <> 0)) (PreH5 : ((b_y - gy ) <= 0)) (PreH6 : ((a_y - gy ) <> 0)) (PreH7 : ((a_y - gy ) <= 0)) (PreH8 : ((-10000) <= gx)) (PreH9 : (gx <= 10000)) (PreH10 : ((-10000) <= gy)) (PreH11 : (gy <= 10000)) (PreH12 : ((-10000) <= a_x)) (PreH13 : (a_x <= 10000)) (PreH14 : ((-10000) <= a_y)) (PreH15 : (a_y <= 10000)) (PreH16 : ((-10000) <= b_x)) (PreH17 : (b_x <= 10000)) (PreH18 : ((-10000) <= b_y)) (PreH19 : (b_y <= 10000)),
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (-1) ) ”
  &&  emp
) \/
(
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) < (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH2 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH3 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH4 : ((b_y - gy ) <> 0)) (PreH5 : ((b_y - gy ) <= 0)) (PreH6 : ((a_y - gy ) <> 0)) (PreH7 : ((a_y - gy ) <= 0)) (PreH8 : ((-10000) <= gx)) (PreH9 : (gx <= 10000)) (PreH10 : ((-10000) <= gy)) (PreH11 : (gy <= 10000)) (PreH12 : ((-10000) <= a_x)) (PreH13 : (a_x <= 10000)) (PreH14 : ((-10000) <= a_y)) (PreH15 : (a_y <= 10000)) (PreH16 : ((-10000) <= b_x)) (PreH17 : (b_x <= 10000)) (PreH18 : ((-10000) <= b_y)) (PreH19 : (b_y <= 10000)),
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (-1) ) ”
  &&  emp
).

Definition cmp_polar_values_return_wit_34_split_goal_1 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((((a_x - gx ) * (a_x - gx ) ) + ((a_y - gy ) * (a_y - gy ) ) ) < (((b_x - gx ) * (b_x - gx ) ) + ((b_y - gy ) * (b_y - gy ) ) ))) (PreH2 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) >= 0)) (PreH3 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH4 : ((b_y - gy ) <> 0)) (PreH5 : ((b_y - gy ) <= 0)) (PreH6 : ((a_y - gy ) <> 0)) (PreH7 : ((a_y - gy ) <= 0)) (PreH8 : ((-10000) <= gx)) (PreH9 : (gx <= 10000)) (PreH10 : ((-10000) <= gy)) (PreH11 : (gy <= 10000)) (PreH12 : ((-10000) <= a_x)) (PreH13 : (a_x <= 10000)) (PreH14 : ((-10000) <= a_y)) (PreH15 : (a_y <= 10000)) (PreH16 : ((-10000) <= b_x)) (PreH17 : (b_x <= 10000)) (PreH18 : ((-10000) <= b_y)) (PreH19 : (b_y <= 10000)),
  (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (-1) )
.

Definition cmp_polar_values_return_wit_35 :=
(
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) < 0)) (PreH2 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH3 : ((b_y - gy ) > 0)) (PreH4 : ((a_y - gy ) > 0)) (PreH5 : ((-10000) <= gx)) (PreH6 : (gx <= 10000)) (PreH7 : ((-10000) <= gy)) (PreH8 : (gy <= 10000)) (PreH9 : ((-10000) <= a_x)) (PreH10 : (a_x <= 10000)) (PreH11 : ((-10000) <= a_y)) (PreH12 : (a_y <= 10000)) (PreH13 : ((-10000) <= b_x)) (PreH14 : (b_x <= 10000)) (PreH15 : ((-10000) <= b_y)) (PreH16 : (b_y <= 10000)),
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 1 ) ”
  &&  emp
) \/
(
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) < 0)) (PreH2 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH3 : ((b_y - gy ) > 0)) (PreH4 : ((a_y - gy ) > 0)) (PreH5 : ((-10000) <= gx)) (PreH6 : (gx <= 10000)) (PreH7 : ((-10000) <= gy)) (PreH8 : (gy <= 10000)) (PreH9 : ((-10000) <= a_x)) (PreH10 : (a_x <= 10000)) (PreH11 : ((-10000) <= a_y)) (PreH12 : (a_y <= 10000)) (PreH13 : ((-10000) <= b_x)) (PreH14 : (b_x <= 10000)) (PreH15 : ((-10000) <= b_y)) (PreH16 : (b_y <= 10000)),
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 1 ) ”
  &&  emp
).

Definition cmp_polar_values_return_wit_35_split_goal_1 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) < 0)) (PreH2 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH3 : ((b_y - gy ) > 0)) (PreH4 : ((a_y - gy ) > 0)) (PreH5 : ((-10000) <= gx)) (PreH6 : (gx <= 10000)) (PreH7 : ((-10000) <= gy)) (PreH8 : (gy <= 10000)) (PreH9 : ((-10000) <= a_x)) (PreH10 : (a_x <= 10000)) (PreH11 : ((-10000) <= a_y)) (PreH12 : (a_y <= 10000)) (PreH13 : ((-10000) <= b_x)) (PreH14 : (b_x <= 10000)) (PreH15 : ((-10000) <= b_y)) (PreH16 : (b_y <= 10000)),
  (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 1 )
.

Definition cmp_polar_values_return_wit_36 :=
(
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) < 0)) (PreH2 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH3 : ((b_x - gx ) >= 0)) (PreH4 : ((b_y - gy ) = 0)) (PreH5 : ((b_y - gy ) <= 0)) (PreH6 : ((a_y - gy ) > 0)) (PreH7 : ((-10000) <= gx)) (PreH8 : (gx <= 10000)) (PreH9 : ((-10000) <= gy)) (PreH10 : (gy <= 10000)) (PreH11 : ((-10000) <= a_x)) (PreH12 : (a_x <= 10000)) (PreH13 : ((-10000) <= a_y)) (PreH14 : (a_y <= 10000)) (PreH15 : ((-10000) <= b_x)) (PreH16 : (b_x <= 10000)) (PreH17 : ((-10000) <= b_y)) (PreH18 : (b_y <= 10000)),
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 1 ) ”
  &&  emp
) \/
(
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) < 0)) (PreH2 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH3 : ((b_x - gx ) >= 0)) (PreH4 : ((b_y - gy ) = 0)) (PreH5 : ((b_y - gy ) <= 0)) (PreH6 : ((a_y - gy ) > 0)) (PreH7 : ((-10000) <= gx)) (PreH8 : (gx <= 10000)) (PreH9 : ((-10000) <= gy)) (PreH10 : (gy <= 10000)) (PreH11 : ((-10000) <= a_x)) (PreH12 : (a_x <= 10000)) (PreH13 : ((-10000) <= a_y)) (PreH14 : (a_y <= 10000)) (PreH15 : ((-10000) <= b_x)) (PreH16 : (b_x <= 10000)) (PreH17 : ((-10000) <= b_y)) (PreH18 : (b_y <= 10000)),
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 1 ) ”
  &&  emp
).

Definition cmp_polar_values_return_wit_36_split_goal_1 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) < 0)) (PreH2 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH3 : ((b_x - gx ) >= 0)) (PreH4 : ((b_y - gy ) = 0)) (PreH5 : ((b_y - gy ) <= 0)) (PreH6 : ((a_y - gy ) > 0)) (PreH7 : ((-10000) <= gx)) (PreH8 : (gx <= 10000)) (PreH9 : ((-10000) <= gy)) (PreH10 : (gy <= 10000)) (PreH11 : ((-10000) <= a_x)) (PreH12 : (a_x <= 10000)) (PreH13 : ((-10000) <= a_y)) (PreH14 : (a_y <= 10000)) (PreH15 : ((-10000) <= b_x)) (PreH16 : (b_x <= 10000)) (PreH17 : ((-10000) <= b_y)) (PreH18 : (b_y <= 10000)),
  (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 1 )
.

Definition cmp_polar_values_return_wit_37 :=
(
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) < 0)) (PreH2 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH3 : ((b_x - gx ) < 0)) (PreH4 : ((b_y - gy ) = 0)) (PreH5 : ((b_y - gy ) <= 0)) (PreH6 : ((a_y - gy ) <> 0)) (PreH7 : ((a_y - gy ) <= 0)) (PreH8 : ((-10000) <= gx)) (PreH9 : (gx <= 10000)) (PreH10 : ((-10000) <= gy)) (PreH11 : (gy <= 10000)) (PreH12 : ((-10000) <= a_x)) (PreH13 : (a_x <= 10000)) (PreH14 : ((-10000) <= a_y)) (PreH15 : (a_y <= 10000)) (PreH16 : ((-10000) <= b_x)) (PreH17 : (b_x <= 10000)) (PreH18 : ((-10000) <= b_y)) (PreH19 : (b_y <= 10000)),
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 1 ) ”
  &&  emp
) \/
(
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) < 0)) (PreH2 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH3 : ((b_x - gx ) < 0)) (PreH4 : ((b_y - gy ) = 0)) (PreH5 : ((b_y - gy ) <= 0)) (PreH6 : ((a_y - gy ) <> 0)) (PreH7 : ((a_y - gy ) <= 0)) (PreH8 : ((-10000) <= gx)) (PreH9 : (gx <= 10000)) (PreH10 : ((-10000) <= gy)) (PreH11 : (gy <= 10000)) (PreH12 : ((-10000) <= a_x)) (PreH13 : (a_x <= 10000)) (PreH14 : ((-10000) <= a_y)) (PreH15 : (a_y <= 10000)) (PreH16 : ((-10000) <= b_x)) (PreH17 : (b_x <= 10000)) (PreH18 : ((-10000) <= b_y)) (PreH19 : (b_y <= 10000)),
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 1 ) ”
  &&  emp
).

Definition cmp_polar_values_return_wit_37_split_goal_1 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) < 0)) (PreH2 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH3 : ((b_x - gx ) < 0)) (PreH4 : ((b_y - gy ) = 0)) (PreH5 : ((b_y - gy ) <= 0)) (PreH6 : ((a_y - gy ) <> 0)) (PreH7 : ((a_y - gy ) <= 0)) (PreH8 : ((-10000) <= gx)) (PreH9 : (gx <= 10000)) (PreH10 : ((-10000) <= gy)) (PreH11 : (gy <= 10000)) (PreH12 : ((-10000) <= a_x)) (PreH13 : (a_x <= 10000)) (PreH14 : ((-10000) <= a_y)) (PreH15 : (a_y <= 10000)) (PreH16 : ((-10000) <= b_x)) (PreH17 : (b_x <= 10000)) (PreH18 : ((-10000) <= b_y)) (PreH19 : (b_y <= 10000)),
  (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 1 )
.

Definition cmp_polar_values_return_wit_38 :=
(
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) < 0)) (PreH2 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH3 : ((b_y - gy ) <> 0)) (PreH4 : ((b_y - gy ) <= 0)) (PreH5 : ((a_y - gy ) <> 0)) (PreH6 : ((a_y - gy ) <= 0)) (PreH7 : ((-10000) <= gx)) (PreH8 : (gx <= 10000)) (PreH9 : ((-10000) <= gy)) (PreH10 : (gy <= 10000)) (PreH11 : ((-10000) <= a_x)) (PreH12 : (a_x <= 10000)) (PreH13 : ((-10000) <= a_y)) (PreH14 : (a_y <= 10000)) (PreH15 : ((-10000) <= b_x)) (PreH16 : (b_x <= 10000)) (PreH17 : ((-10000) <= b_y)) (PreH18 : (b_y <= 10000)),
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 1 ) ”
  &&  emp
) \/
(
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) < 0)) (PreH2 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH3 : ((b_y - gy ) <> 0)) (PreH4 : ((b_y - gy ) <= 0)) (PreH5 : ((a_y - gy ) <> 0)) (PreH6 : ((a_y - gy ) <= 0)) (PreH7 : ((-10000) <= gx)) (PreH8 : (gx <= 10000)) (PreH9 : ((-10000) <= gy)) (PreH10 : (gy <= 10000)) (PreH11 : ((-10000) <= a_x)) (PreH12 : (a_x <= 10000)) (PreH13 : ((-10000) <= a_y)) (PreH14 : (a_y <= 10000)) (PreH15 : ((-10000) <= b_x)) (PreH16 : (b_x <= 10000)) (PreH17 : ((-10000) <= b_y)) (PreH18 : (b_y <= 10000)),
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 1 ) ”
  &&  emp
).

Definition cmp_polar_values_return_wit_38_split_goal_1 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) < 0)) (PreH2 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) <= 0)) (PreH3 : ((b_y - gy ) <> 0)) (PreH4 : ((b_y - gy ) <= 0)) (PreH5 : ((a_y - gy ) <> 0)) (PreH6 : ((a_y - gy ) <= 0)) (PreH7 : ((-10000) <= gx)) (PreH8 : (gx <= 10000)) (PreH9 : ((-10000) <= gy)) (PreH10 : (gy <= 10000)) (PreH11 : ((-10000) <= a_x)) (PreH12 : (a_x <= 10000)) (PreH13 : ((-10000) <= a_y)) (PreH14 : (a_y <= 10000)) (PreH15 : ((-10000) <= b_x)) (PreH16 : (b_x <= 10000)) (PreH17 : ((-10000) <= b_y)) (PreH18 : (b_y <= 10000)),
  (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 1 )
.

Definition cmp_polar_values_return_wit_39 :=
(
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) > 0)) (PreH2 : ((b_y - gy ) > 0)) (PreH3 : ((a_y - gy ) > 0)) (PreH4 : ((-10000) <= gx)) (PreH5 : (gx <= 10000)) (PreH6 : ((-10000) <= gy)) (PreH7 : (gy <= 10000)) (PreH8 : ((-10000) <= a_x)) (PreH9 : (a_x <= 10000)) (PreH10 : ((-10000) <= a_y)) (PreH11 : (a_y <= 10000)) (PreH12 : ((-10000) <= b_x)) (PreH13 : (b_x <= 10000)) (PreH14 : ((-10000) <= b_y)) (PreH15 : (b_y <= 10000)),
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (-1) ) ”
  &&  emp
) \/
(
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) > 0)) (PreH2 : ((b_y - gy ) > 0)) (PreH3 : ((a_y - gy ) > 0)) (PreH4 : ((-10000) <= gx)) (PreH5 : (gx <= 10000)) (PreH6 : ((-10000) <= gy)) (PreH7 : (gy <= 10000)) (PreH8 : ((-10000) <= a_x)) (PreH9 : (a_x <= 10000)) (PreH10 : ((-10000) <= a_y)) (PreH11 : (a_y <= 10000)) (PreH12 : ((-10000) <= b_x)) (PreH13 : (b_x <= 10000)) (PreH14 : ((-10000) <= b_y)) (PreH15 : (b_y <= 10000)),
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (-1) ) ”
  &&  emp
).

Definition cmp_polar_values_return_wit_39_split_goal_1 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) > 0)) (PreH2 : ((b_y - gy ) > 0)) (PreH3 : ((a_y - gy ) > 0)) (PreH4 : ((-10000) <= gx)) (PreH5 : (gx <= 10000)) (PreH6 : ((-10000) <= gy)) (PreH7 : (gy <= 10000)) (PreH8 : ((-10000) <= a_x)) (PreH9 : (a_x <= 10000)) (PreH10 : ((-10000) <= a_y)) (PreH11 : (a_y <= 10000)) (PreH12 : ((-10000) <= b_x)) (PreH13 : (b_x <= 10000)) (PreH14 : ((-10000) <= b_y)) (PreH15 : (b_y <= 10000)),
  (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (-1) )
.

Definition cmp_polar_values_return_wit_40 :=
(
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) > 0)) (PreH2 : ((b_y - gy ) > 0)) (PreH3 : ((a_x - gx ) >= 0)) (PreH4 : ((a_y - gy ) = 0)) (PreH5 : ((a_y - gy ) <= 0)) (PreH6 : ((-10000) <= gx)) (PreH7 : (gx <= 10000)) (PreH8 : ((-10000) <= gy)) (PreH9 : (gy <= 10000)) (PreH10 : ((-10000) <= a_x)) (PreH11 : (a_x <= 10000)) (PreH12 : ((-10000) <= a_y)) (PreH13 : (a_y <= 10000)) (PreH14 : ((-10000) <= b_x)) (PreH15 : (b_x <= 10000)) (PreH16 : ((-10000) <= b_y)) (PreH17 : (b_y <= 10000)),
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (-1) ) ”
  &&  emp
) \/
(
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) > 0)) (PreH2 : ((b_y - gy ) > 0)) (PreH3 : ((a_x - gx ) >= 0)) (PreH4 : ((a_y - gy ) = 0)) (PreH5 : ((a_y - gy ) <= 0)) (PreH6 : ((-10000) <= gx)) (PreH7 : (gx <= 10000)) (PreH8 : ((-10000) <= gy)) (PreH9 : (gy <= 10000)) (PreH10 : ((-10000) <= a_x)) (PreH11 : (a_x <= 10000)) (PreH12 : ((-10000) <= a_y)) (PreH13 : (a_y <= 10000)) (PreH14 : ((-10000) <= b_x)) (PreH15 : (b_x <= 10000)) (PreH16 : ((-10000) <= b_y)) (PreH17 : (b_y <= 10000)),
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (-1) ) ”
  &&  emp
).

Definition cmp_polar_values_return_wit_40_split_goal_1 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) > 0)) (PreH2 : ((b_y - gy ) > 0)) (PreH3 : ((a_x - gx ) >= 0)) (PreH4 : ((a_y - gy ) = 0)) (PreH5 : ((a_y - gy ) <= 0)) (PreH6 : ((-10000) <= gx)) (PreH7 : (gx <= 10000)) (PreH8 : ((-10000) <= gy)) (PreH9 : (gy <= 10000)) (PreH10 : ((-10000) <= a_x)) (PreH11 : (a_x <= 10000)) (PreH12 : ((-10000) <= a_y)) (PreH13 : (a_y <= 10000)) (PreH14 : ((-10000) <= b_x)) (PreH15 : (b_x <= 10000)) (PreH16 : ((-10000) <= b_y)) (PreH17 : (b_y <= 10000)),
  (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (-1) )
.

Definition cmp_polar_values_return_wit_41 :=
(
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) > 0)) (PreH2 : ((b_y - gy ) <> 0)) (PreH3 : ((b_y - gy ) <= 0)) (PreH4 : ((a_x - gx ) < 0)) (PreH5 : ((a_y - gy ) = 0)) (PreH6 : ((a_y - gy ) <= 0)) (PreH7 : ((-10000) <= gx)) (PreH8 : (gx <= 10000)) (PreH9 : ((-10000) <= gy)) (PreH10 : (gy <= 10000)) (PreH11 : ((-10000) <= a_x)) (PreH12 : (a_x <= 10000)) (PreH13 : ((-10000) <= a_y)) (PreH14 : (a_y <= 10000)) (PreH15 : ((-10000) <= b_x)) (PreH16 : (b_x <= 10000)) (PreH17 : ((-10000) <= b_y)) (PreH18 : (b_y <= 10000)),
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (-1) ) ”
  &&  emp
) \/
(
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) > 0)) (PreH2 : ((b_y - gy ) <> 0)) (PreH3 : ((b_y - gy ) <= 0)) (PreH4 : ((a_x - gx ) < 0)) (PreH5 : ((a_y - gy ) = 0)) (PreH6 : ((a_y - gy ) <= 0)) (PreH7 : ((-10000) <= gx)) (PreH8 : (gx <= 10000)) (PreH9 : ((-10000) <= gy)) (PreH10 : (gy <= 10000)) (PreH11 : ((-10000) <= a_x)) (PreH12 : (a_x <= 10000)) (PreH13 : ((-10000) <= a_y)) (PreH14 : (a_y <= 10000)) (PreH15 : ((-10000) <= b_x)) (PreH16 : (b_x <= 10000)) (PreH17 : ((-10000) <= b_y)) (PreH18 : (b_y <= 10000)),
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (-1) ) ”
  &&  emp
).

Definition cmp_polar_values_return_wit_41_split_goal_1 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) > 0)) (PreH2 : ((b_y - gy ) <> 0)) (PreH3 : ((b_y - gy ) <= 0)) (PreH4 : ((a_x - gx ) < 0)) (PreH5 : ((a_y - gy ) = 0)) (PreH6 : ((a_y - gy ) <= 0)) (PreH7 : ((-10000) <= gx)) (PreH8 : (gx <= 10000)) (PreH9 : ((-10000) <= gy)) (PreH10 : (gy <= 10000)) (PreH11 : ((-10000) <= a_x)) (PreH12 : (a_x <= 10000)) (PreH13 : ((-10000) <= a_y)) (PreH14 : (a_y <= 10000)) (PreH15 : ((-10000) <= b_x)) (PreH16 : (b_x <= 10000)) (PreH17 : ((-10000) <= b_y)) (PreH18 : (b_y <= 10000)),
  (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (-1) )
.

Definition cmp_polar_values_return_wit_42 :=
(
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) > 0)) (PreH2 : ((b_y - gy ) <> 0)) (PreH3 : ((b_y - gy ) <= 0)) (PreH4 : ((a_y - gy ) <> 0)) (PreH5 : ((a_y - gy ) <= 0)) (PreH6 : ((-10000) <= gx)) (PreH7 : (gx <= 10000)) (PreH8 : ((-10000) <= gy)) (PreH9 : (gy <= 10000)) (PreH10 : ((-10000) <= a_x)) (PreH11 : (a_x <= 10000)) (PreH12 : ((-10000) <= a_y)) (PreH13 : (a_y <= 10000)) (PreH14 : ((-10000) <= b_x)) (PreH15 : (b_x <= 10000)) (PreH16 : ((-10000) <= b_y)) (PreH17 : (b_y <= 10000)),
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (-1) ) ”
  &&  emp
) \/
(
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) > 0)) (PreH2 : ((b_y - gy ) <> 0)) (PreH3 : ((b_y - gy ) <= 0)) (PreH4 : ((a_y - gy ) <> 0)) (PreH5 : ((a_y - gy ) <= 0)) (PreH6 : ((-10000) <= gx)) (PreH7 : (gx <= 10000)) (PreH8 : ((-10000) <= gy)) (PreH9 : (gy <= 10000)) (PreH10 : ((-10000) <= a_x)) (PreH11 : (a_x <= 10000)) (PreH12 : ((-10000) <= a_y)) (PreH13 : (a_y <= 10000)) (PreH14 : ((-10000) <= b_x)) (PreH15 : (b_x <= 10000)) (PreH16 : ((-10000) <= b_y)) (PreH17 : (b_y <= 10000)),
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (-1) ) ”
  &&  emp
).

Definition cmp_polar_values_return_wit_42_split_goal_1 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((((a_x - gx ) * (b_y - gy ) ) - ((a_y - gy ) * (b_x - gx ) ) ) > 0)) (PreH2 : ((b_y - gy ) <> 0)) (PreH3 : ((b_y - gy ) <= 0)) (PreH4 : ((a_y - gy ) <> 0)) (PreH5 : ((a_y - gy ) <= 0)) (PreH6 : ((-10000) <= gx)) (PreH7 : (gx <= 10000)) (PreH8 : ((-10000) <= gy)) (PreH9 : (gy <= 10000)) (PreH10 : ((-10000) <= a_x)) (PreH11 : (a_x <= 10000)) (PreH12 : ((-10000) <= a_y)) (PreH13 : (a_y <= 10000)) (PreH14 : ((-10000) <= b_x)) (PreH15 : (b_x <= 10000)) (PreH16 : ((-10000) <= b_y)) (PreH17 : (b_y <= 10000)),
  (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (-1) )
.

Definition cmp_polar_values_return_wit_43 :=
(
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((b_y - gy ) > 0)) (PreH2 : ((a_x - gx ) < 0)) (PreH3 : ((a_y - gy ) = 0)) (PreH4 : ((a_y - gy ) <= 0)) (PreH5 : ((-10000) <= gx)) (PreH6 : (gx <= 10000)) (PreH7 : ((-10000) <= gy)) (PreH8 : (gy <= 10000)) (PreH9 : ((-10000) <= a_x)) (PreH10 : (a_x <= 10000)) (PreH11 : ((-10000) <= a_y)) (PreH12 : (a_y <= 10000)) (PreH13 : ((-10000) <= b_x)) (PreH14 : (b_x <= 10000)) (PreH15 : ((-10000) <= b_y)) (PreH16 : (b_y <= 10000)),
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 1 ) ”
  &&  emp
) \/
(
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((b_y - gy ) > 0)) (PreH2 : ((a_x - gx ) < 0)) (PreH3 : ((a_y - gy ) = 0)) (PreH4 : ((a_y - gy ) <= 0)) (PreH5 : ((-10000) <= gx)) (PreH6 : (gx <= 10000)) (PreH7 : ((-10000) <= gy)) (PreH8 : (gy <= 10000)) (PreH9 : ((-10000) <= a_x)) (PreH10 : (a_x <= 10000)) (PreH11 : ((-10000) <= a_y)) (PreH12 : (a_y <= 10000)) (PreH13 : ((-10000) <= b_x)) (PreH14 : (b_x <= 10000)) (PreH15 : ((-10000) <= b_y)) (PreH16 : (b_y <= 10000)),
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 1 ) ”
  &&  emp
).

Definition cmp_polar_values_return_wit_43_split_goal_1 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((b_y - gy ) > 0)) (PreH2 : ((a_x - gx ) < 0)) (PreH3 : ((a_y - gy ) = 0)) (PreH4 : ((a_y - gy ) <= 0)) (PreH5 : ((-10000) <= gx)) (PreH6 : (gx <= 10000)) (PreH7 : ((-10000) <= gy)) (PreH8 : (gy <= 10000)) (PreH9 : ((-10000) <= a_x)) (PreH10 : (a_x <= 10000)) (PreH11 : ((-10000) <= a_y)) (PreH12 : (a_y <= 10000)) (PreH13 : ((-10000) <= b_x)) (PreH14 : (b_x <= 10000)) (PreH15 : ((-10000) <= b_y)) (PreH16 : (b_y <= 10000)),
  (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 1 )
.

Definition cmp_polar_values_return_wit_44 :=
(
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((b_y - gy ) > 0)) (PreH2 : ((a_y - gy ) <> 0)) (PreH3 : ((a_y - gy ) <= 0)) (PreH4 : ((-10000) <= gx)) (PreH5 : (gx <= 10000)) (PreH6 : ((-10000) <= gy)) (PreH7 : (gy <= 10000)) (PreH8 : ((-10000) <= a_x)) (PreH9 : (a_x <= 10000)) (PreH10 : ((-10000) <= a_y)) (PreH11 : (a_y <= 10000)) (PreH12 : ((-10000) <= b_x)) (PreH13 : (b_x <= 10000)) (PreH14 : ((-10000) <= b_y)) (PreH15 : (b_y <= 10000)),
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 1 ) ”
  &&  emp
) \/
(
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((b_y - gy ) > 0)) (PreH2 : ((a_y - gy ) <> 0)) (PreH3 : ((a_y - gy ) <= 0)) (PreH4 : ((-10000) <= gx)) (PreH5 : (gx <= 10000)) (PreH6 : ((-10000) <= gy)) (PreH7 : (gy <= 10000)) (PreH8 : ((-10000) <= a_x)) (PreH9 : (a_x <= 10000)) (PreH10 : ((-10000) <= a_y)) (PreH11 : (a_y <= 10000)) (PreH12 : ((-10000) <= b_x)) (PreH13 : (b_x <= 10000)) (PreH14 : ((-10000) <= b_y)) (PreH15 : (b_y <= 10000)),
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 1 ) ”
  &&  emp
).

Definition cmp_polar_values_return_wit_44_split_goal_1 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((b_y - gy ) > 0)) (PreH2 : ((a_y - gy ) <> 0)) (PreH3 : ((a_y - gy ) <= 0)) (PreH4 : ((-10000) <= gx)) (PreH5 : (gx <= 10000)) (PreH6 : ((-10000) <= gy)) (PreH7 : (gy <= 10000)) (PreH8 : ((-10000) <= a_x)) (PreH9 : (a_x <= 10000)) (PreH10 : ((-10000) <= a_y)) (PreH11 : (a_y <= 10000)) (PreH12 : ((-10000) <= b_x)) (PreH13 : (b_x <= 10000)) (PreH14 : ((-10000) <= b_y)) (PreH15 : (b_y <= 10000)),
  (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 1 )
.

Definition cmp_polar_values_return_wit_45 :=
(
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((b_x - gx ) >= 0)) (PreH2 : ((b_y - gy ) = 0)) (PreH3 : ((b_y - gy ) <= 0)) (PreH4 : ((a_x - gx ) < 0)) (PreH5 : ((a_y - gy ) = 0)) (PreH6 : ((a_y - gy ) <= 0)) (PreH7 : ((-10000) <= gx)) (PreH8 : (gx <= 10000)) (PreH9 : ((-10000) <= gy)) (PreH10 : (gy <= 10000)) (PreH11 : ((-10000) <= a_x)) (PreH12 : (a_x <= 10000)) (PreH13 : ((-10000) <= a_y)) (PreH14 : (a_y <= 10000)) (PreH15 : ((-10000) <= b_x)) (PreH16 : (b_x <= 10000)) (PreH17 : ((-10000) <= b_y)) (PreH18 : (b_y <= 10000)),
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 1 ) ”
  &&  emp
) \/
(
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((b_x - gx ) >= 0)) (PreH2 : ((b_y - gy ) = 0)) (PreH3 : ((b_y - gy ) <= 0)) (PreH4 : ((a_x - gx ) < 0)) (PreH5 : ((a_y - gy ) = 0)) (PreH6 : ((a_y - gy ) <= 0)) (PreH7 : ((-10000) <= gx)) (PreH8 : (gx <= 10000)) (PreH9 : ((-10000) <= gy)) (PreH10 : (gy <= 10000)) (PreH11 : ((-10000) <= a_x)) (PreH12 : (a_x <= 10000)) (PreH13 : ((-10000) <= a_y)) (PreH14 : (a_y <= 10000)) (PreH15 : ((-10000) <= b_x)) (PreH16 : (b_x <= 10000)) (PreH17 : ((-10000) <= b_y)) (PreH18 : (b_y <= 10000)),
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 1 ) ”
  &&  emp
).

Definition cmp_polar_values_return_wit_45_split_goal_1 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((b_x - gx ) >= 0)) (PreH2 : ((b_y - gy ) = 0)) (PreH3 : ((b_y - gy ) <= 0)) (PreH4 : ((a_x - gx ) < 0)) (PreH5 : ((a_y - gy ) = 0)) (PreH6 : ((a_y - gy ) <= 0)) (PreH7 : ((-10000) <= gx)) (PreH8 : (gx <= 10000)) (PreH9 : ((-10000) <= gy)) (PreH10 : (gy <= 10000)) (PreH11 : ((-10000) <= a_x)) (PreH12 : (a_x <= 10000)) (PreH13 : ((-10000) <= a_y)) (PreH14 : (a_y <= 10000)) (PreH15 : ((-10000) <= b_x)) (PreH16 : (b_x <= 10000)) (PreH17 : ((-10000) <= b_y)) (PreH18 : (b_y <= 10000)),
  (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 1 )
.

Definition cmp_polar_values_return_wit_46 :=
(
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((b_x - gx ) >= 0)) (PreH2 : ((b_y - gy ) = 0)) (PreH3 : ((b_y - gy ) <= 0)) (PreH4 : ((a_y - gy ) <> 0)) (PreH5 : ((a_y - gy ) <= 0)) (PreH6 : ((-10000) <= gx)) (PreH7 : (gx <= 10000)) (PreH8 : ((-10000) <= gy)) (PreH9 : (gy <= 10000)) (PreH10 : ((-10000) <= a_x)) (PreH11 : (a_x <= 10000)) (PreH12 : ((-10000) <= a_y)) (PreH13 : (a_y <= 10000)) (PreH14 : ((-10000) <= b_x)) (PreH15 : (b_x <= 10000)) (PreH16 : ((-10000) <= b_y)) (PreH17 : (b_y <= 10000)),
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 1 ) ”
  &&  emp
) \/
(
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((b_x - gx ) >= 0)) (PreH2 : ((b_y - gy ) = 0)) (PreH3 : ((b_y - gy ) <= 0)) (PreH4 : ((a_y - gy ) <> 0)) (PreH5 : ((a_y - gy ) <= 0)) (PreH6 : ((-10000) <= gx)) (PreH7 : (gx <= 10000)) (PreH8 : ((-10000) <= gy)) (PreH9 : (gy <= 10000)) (PreH10 : ((-10000) <= a_x)) (PreH11 : (a_x <= 10000)) (PreH12 : ((-10000) <= a_y)) (PreH13 : (a_y <= 10000)) (PreH14 : ((-10000) <= b_x)) (PreH15 : (b_x <= 10000)) (PreH16 : ((-10000) <= b_y)) (PreH17 : (b_y <= 10000)),
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 1 ) ”
  &&  emp
).

Definition cmp_polar_values_return_wit_46_split_goal_1 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((b_x - gx ) >= 0)) (PreH2 : ((b_y - gy ) = 0)) (PreH3 : ((b_y - gy ) <= 0)) (PreH4 : ((a_y - gy ) <> 0)) (PreH5 : ((a_y - gy ) <= 0)) (PreH6 : ((-10000) <= gx)) (PreH7 : (gx <= 10000)) (PreH8 : ((-10000) <= gy)) (PreH9 : (gy <= 10000)) (PreH10 : ((-10000) <= a_x)) (PreH11 : (a_x <= 10000)) (PreH12 : ((-10000) <= a_y)) (PreH13 : (a_y <= 10000)) (PreH14 : ((-10000) <= b_x)) (PreH15 : (b_x <= 10000)) (PreH16 : ((-10000) <= b_y)) (PreH17 : (b_y <= 10000)),
  (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 1 )
.

Definition cmp_polar_values_return_wit_47 :=
(
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((b_x - gx ) < 0)) (PreH2 : ((b_y - gy ) = 0)) (PreH3 : ((b_y - gy ) <= 0)) (PreH4 : ((a_y - gy ) > 0)) (PreH5 : ((-10000) <= gx)) (PreH6 : (gx <= 10000)) (PreH7 : ((-10000) <= gy)) (PreH8 : (gy <= 10000)) (PreH9 : ((-10000) <= a_x)) (PreH10 : (a_x <= 10000)) (PreH11 : ((-10000) <= a_y)) (PreH12 : (a_y <= 10000)) (PreH13 : ((-10000) <= b_x)) (PreH14 : (b_x <= 10000)) (PreH15 : ((-10000) <= b_y)) (PreH16 : (b_y <= 10000)),
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (-1) ) ”
  &&  emp
) \/
(
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((b_x - gx ) < 0)) (PreH2 : ((b_y - gy ) = 0)) (PreH3 : ((b_y - gy ) <= 0)) (PreH4 : ((a_y - gy ) > 0)) (PreH5 : ((-10000) <= gx)) (PreH6 : (gx <= 10000)) (PreH7 : ((-10000) <= gy)) (PreH8 : (gy <= 10000)) (PreH9 : ((-10000) <= a_x)) (PreH10 : (a_x <= 10000)) (PreH11 : ((-10000) <= a_y)) (PreH12 : (a_y <= 10000)) (PreH13 : ((-10000) <= b_x)) (PreH14 : (b_x <= 10000)) (PreH15 : ((-10000) <= b_y)) (PreH16 : (b_y <= 10000)),
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (-1) ) ”
  &&  emp
).

Definition cmp_polar_values_return_wit_47_split_goal_1 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((b_x - gx ) < 0)) (PreH2 : ((b_y - gy ) = 0)) (PreH3 : ((b_y - gy ) <= 0)) (PreH4 : ((a_y - gy ) > 0)) (PreH5 : ((-10000) <= gx)) (PreH6 : (gx <= 10000)) (PreH7 : ((-10000) <= gy)) (PreH8 : (gy <= 10000)) (PreH9 : ((-10000) <= a_x)) (PreH10 : (a_x <= 10000)) (PreH11 : ((-10000) <= a_y)) (PreH12 : (a_y <= 10000)) (PreH13 : ((-10000) <= b_x)) (PreH14 : (b_x <= 10000)) (PreH15 : ((-10000) <= b_y)) (PreH16 : (b_y <= 10000)),
  (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (-1) )
.

Definition cmp_polar_values_return_wit_48 :=
(
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((b_x - gx ) < 0)) (PreH2 : ((b_y - gy ) = 0)) (PreH3 : ((b_y - gy ) <= 0)) (PreH4 : ((a_x - gx ) >= 0)) (PreH5 : ((a_y - gy ) = 0)) (PreH6 : ((a_y - gy ) <= 0)) (PreH7 : ((-10000) <= gx)) (PreH8 : (gx <= 10000)) (PreH9 : ((-10000) <= gy)) (PreH10 : (gy <= 10000)) (PreH11 : ((-10000) <= a_x)) (PreH12 : (a_x <= 10000)) (PreH13 : ((-10000) <= a_y)) (PreH14 : (a_y <= 10000)) (PreH15 : ((-10000) <= b_x)) (PreH16 : (b_x <= 10000)) (PreH17 : ((-10000) <= b_y)) (PreH18 : (b_y <= 10000)),
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (-1) ) ”
  &&  emp
) \/
(
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((b_x - gx ) < 0)) (PreH2 : ((b_y - gy ) = 0)) (PreH3 : ((b_y - gy ) <= 0)) (PreH4 : ((a_x - gx ) >= 0)) (PreH5 : ((a_y - gy ) = 0)) (PreH6 : ((a_y - gy ) <= 0)) (PreH7 : ((-10000) <= gx)) (PreH8 : (gx <= 10000)) (PreH9 : ((-10000) <= gy)) (PreH10 : (gy <= 10000)) (PreH11 : ((-10000) <= a_x)) (PreH12 : (a_x <= 10000)) (PreH13 : ((-10000) <= a_y)) (PreH14 : (a_y <= 10000)) (PreH15 : ((-10000) <= b_x)) (PreH16 : (b_x <= 10000)) (PreH17 : ((-10000) <= b_y)) (PreH18 : (b_y <= 10000)),
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (-1) ) ”
  &&  emp
).

Definition cmp_polar_values_return_wit_48_split_goal_1 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((b_x - gx ) < 0)) (PreH2 : ((b_y - gy ) = 0)) (PreH3 : ((b_y - gy ) <= 0)) (PreH4 : ((a_x - gx ) >= 0)) (PreH5 : ((a_y - gy ) = 0)) (PreH6 : ((a_y - gy ) <= 0)) (PreH7 : ((-10000) <= gx)) (PreH8 : (gx <= 10000)) (PreH9 : ((-10000) <= gy)) (PreH10 : (gy <= 10000)) (PreH11 : ((-10000) <= a_x)) (PreH12 : (a_x <= 10000)) (PreH13 : ((-10000) <= a_y)) (PreH14 : (a_y <= 10000)) (PreH15 : ((-10000) <= b_x)) (PreH16 : (b_x <= 10000)) (PreH17 : ((-10000) <= b_y)) (PreH18 : (b_y <= 10000)),
  (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (-1) )
.

Definition cmp_polar_values_return_wit_49 :=
(
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((b_y - gy ) <> 0)) (PreH2 : ((b_y - gy ) <= 0)) (PreH3 : ((a_y - gy ) > 0)) (PreH4 : ((-10000) <= gx)) (PreH5 : (gx <= 10000)) (PreH6 : ((-10000) <= gy)) (PreH7 : (gy <= 10000)) (PreH8 : ((-10000) <= a_x)) (PreH9 : (a_x <= 10000)) (PreH10 : ((-10000) <= a_y)) (PreH11 : (a_y <= 10000)) (PreH12 : ((-10000) <= b_x)) (PreH13 : (b_x <= 10000)) (PreH14 : ((-10000) <= b_y)) (PreH15 : (b_y <= 10000)),
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (-1) ) ”
  &&  emp
) \/
(
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((b_y - gy ) <> 0)) (PreH2 : ((b_y - gy ) <= 0)) (PreH3 : ((a_y - gy ) > 0)) (PreH4 : ((-10000) <= gx)) (PreH5 : (gx <= 10000)) (PreH6 : ((-10000) <= gy)) (PreH7 : (gy <= 10000)) (PreH8 : ((-10000) <= a_x)) (PreH9 : (a_x <= 10000)) (PreH10 : ((-10000) <= a_y)) (PreH11 : (a_y <= 10000)) (PreH12 : ((-10000) <= b_x)) (PreH13 : (b_x <= 10000)) (PreH14 : ((-10000) <= b_y)) (PreH15 : (b_y <= 10000)),
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (-1) ) ”
  &&  emp
).

Definition cmp_polar_values_return_wit_49_split_goal_1 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((b_y - gy ) <> 0)) (PreH2 : ((b_y - gy ) <= 0)) (PreH3 : ((a_y - gy ) > 0)) (PreH4 : ((-10000) <= gx)) (PreH5 : (gx <= 10000)) (PreH6 : ((-10000) <= gy)) (PreH7 : (gy <= 10000)) (PreH8 : ((-10000) <= a_x)) (PreH9 : (a_x <= 10000)) (PreH10 : ((-10000) <= a_y)) (PreH11 : (a_y <= 10000)) (PreH12 : ((-10000) <= b_x)) (PreH13 : (b_x <= 10000)) (PreH14 : ((-10000) <= b_y)) (PreH15 : (b_y <= 10000)),
  (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (-1) )
.

Definition cmp_polar_values_return_wit_50 :=
(
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((b_y - gy ) <> 0)) (PreH2 : ((b_y - gy ) <= 0)) (PreH3 : ((a_x - gx ) >= 0)) (PreH4 : ((a_y - gy ) = 0)) (PreH5 : ((a_y - gy ) <= 0)) (PreH6 : ((-10000) <= gx)) (PreH7 : (gx <= 10000)) (PreH8 : ((-10000) <= gy)) (PreH9 : (gy <= 10000)) (PreH10 : ((-10000) <= a_x)) (PreH11 : (a_x <= 10000)) (PreH12 : ((-10000) <= a_y)) (PreH13 : (a_y <= 10000)) (PreH14 : ((-10000) <= b_x)) (PreH15 : (b_x <= 10000)) (PreH16 : ((-10000) <= b_y)) (PreH17 : (b_y <= 10000)),
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (-1) ) ”
  &&  emp
) \/
(
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((b_y - gy ) <> 0)) (PreH2 : ((b_y - gy ) <= 0)) (PreH3 : ((a_x - gx ) >= 0)) (PreH4 : ((a_y - gy ) = 0)) (PreH5 : ((a_y - gy ) <= 0)) (PreH6 : ((-10000) <= gx)) (PreH7 : (gx <= 10000)) (PreH8 : ((-10000) <= gy)) (PreH9 : (gy <= 10000)) (PreH10 : ((-10000) <= a_x)) (PreH11 : (a_x <= 10000)) (PreH12 : ((-10000) <= a_y)) (PreH13 : (a_y <= 10000)) (PreH14 : ((-10000) <= b_x)) (PreH15 : (b_x <= 10000)) (PreH16 : ((-10000) <= b_y)) (PreH17 : (b_y <= 10000)),
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (-1) ) ”
  &&  emp
).

Definition cmp_polar_values_return_wit_50_split_goal_1 :=
forall (gx: Z) (gy: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : ((b_y - gy ) <> 0)) (PreH2 : ((b_y - gy ) <= 0)) (PreH3 : ((a_x - gx ) >= 0)) (PreH4 : ((a_y - gy ) = 0)) (PreH5 : ((a_y - gy ) <= 0)) (PreH6 : ((-10000) <= gx)) (PreH7 : (gx <= 10000)) (PreH8 : ((-10000) <= gy)) (PreH9 : (gy <= 10000)) (PreH10 : ((-10000) <= a_x)) (PreH11 : (a_x <= 10000)) (PreH12 : ((-10000) <= a_y)) (PreH13 : (a_y <= 10000)) (PreH14 : ((-10000) <= b_x)) (PreH15 : (b_x <= 10000)) (PreH16 : ((-10000) <= b_y)) (PreH17 : (b_y <= 10000)),
  (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (-1) )
.

(*----- Function swap_points -----*)

Definition swap_points_safety_wit_1 :=
forall (flat: (@list Z)) (pts_l: (@list point)) (coords: Z) (n: Z) (i: Z) (j: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= j)) (PreH4 : (j < n)) (PreH5 : (0 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (((@Zlength point) (pts_l)) = n)) (PreH8 : (FlatPoints flat pts_l )) (PreH9 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (pts_l)) )) (PreH10 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (pts_l)) )) (PreH11 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (pts_l)) )) (PreH12 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (pts_l)) )),
  ((( &( "tmp_x" ) )) # Int  |->_)
  **  ((( &( "coords" ) )) # Ptr  |-> coords)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full coords (2 * n ) flat )
|--
  “ ((2 * i ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (2 * i )) ”
.

Definition swap_points_safety_wit_2 :=
forall (flat: (@list Z)) (pts_l: (@list point)) (coords: Z) (n: Z) (i: Z) (j: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= j)) (PreH4 : (j < n)) (PreH5 : (0 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (((@Zlength point) (pts_l)) = n)) (PreH8 : (FlatPoints flat pts_l )) (PreH9 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (pts_l)) )) (PreH10 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (pts_l)) )) (PreH11 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (pts_l)) )) (PreH12 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (pts_l)) )),
  ((( &( "tmp_x" ) )) # Int  |->_)
  **  ((( &( "coords" ) )) # Ptr  |-> coords)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full coords (2 * n ) flat )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition swap_points_safety_wit_3 :=
forall (flat: (@list Z)) (pts_l: (@list point)) (coords: Z) (n: Z) (i: Z) (j: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= j)) (PreH4 : (j < n)) (PreH5 : (0 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (((@Zlength point) (pts_l)) = n)) (PreH8 : (FlatPoints flat pts_l )) (PreH9 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (pts_l)) )) (PreH10 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (pts_l)) )) (PreH11 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (pts_l)) )) (PreH12 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (pts_l)) )),
  ((( &( "tmp_y" ) )) # Int  |->_)
  **  (IntArray.full coords (2 * n ) flat )
  **  ((( &( "tmp_x" ) )) # Int  |-> (Znth (2 * i ) flat 0))
  **  ((( &( "coords" ) )) # Ptr  |-> coords)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (((2 * i ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((2 * i ) + 1 )) ”
.

Definition swap_points_safety_wit_4 :=
forall (flat: (@list Z)) (pts_l: (@list point)) (coords: Z) (n: Z) (i: Z) (j: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= j)) (PreH4 : (j < n)) (PreH5 : (0 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (((@Zlength point) (pts_l)) = n)) (PreH8 : (FlatPoints flat pts_l )) (PreH9 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (pts_l)) )) (PreH10 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (pts_l)) )) (PreH11 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (pts_l)) )) (PreH12 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (pts_l)) )),
  ((( &( "tmp_y" ) )) # Int  |->_)
  **  (IntArray.full coords (2 * n ) flat )
  **  ((( &( "tmp_x" ) )) # Int  |-> (Znth (2 * i ) flat 0))
  **  ((( &( "coords" ) )) # Ptr  |-> coords)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((2 * i ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (2 * i )) ”
.

Definition swap_points_safety_wit_5 :=
forall (flat: (@list Z)) (pts_l: (@list point)) (coords: Z) (n: Z) (i: Z) (j: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= j)) (PreH4 : (j < n)) (PreH5 : (0 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (((@Zlength point) (pts_l)) = n)) (PreH8 : (FlatPoints flat pts_l )) (PreH9 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (pts_l)) )) (PreH10 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (pts_l)) )) (PreH11 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (pts_l)) )) (PreH12 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (pts_l)) )),
  ((( &( "tmp_y" ) )) # Int  |->_)
  **  (IntArray.full coords (2 * n ) flat )
  **  ((( &( "tmp_x" ) )) # Int  |-> (Znth (2 * i ) flat 0))
  **  ((( &( "coords" ) )) # Ptr  |-> coords)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition swap_points_safety_wit_6 :=
forall (flat: (@list Z)) (pts_l: (@list point)) (coords: Z) (n: Z) (i: Z) (j: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= j)) (PreH4 : (j < n)) (PreH5 : (0 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (((@Zlength point) (pts_l)) = n)) (PreH8 : (FlatPoints flat pts_l )) (PreH9 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (pts_l)) )) (PreH10 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (pts_l)) )) (PreH11 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (pts_l)) )) (PreH12 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (pts_l)) )),
  ((( &( "tmp_y" ) )) # Int  |->_)
  **  (IntArray.full coords (2 * n ) flat )
  **  ((( &( "tmp_x" ) )) # Int  |-> (Znth (2 * i ) flat 0))
  **  ((( &( "coords" ) )) # Ptr  |-> coords)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition swap_points_safety_wit_7 :=
forall (flat: (@list Z)) (pts_l: (@list point)) (coords: Z) (n: Z) (i: Z) (j: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= j)) (PreH4 : (j < n)) (PreH5 : (0 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (((@Zlength point) (pts_l)) = n)) (PreH8 : (FlatPoints flat pts_l )) (PreH9 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (pts_l)) )) (PreH10 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (pts_l)) )) (PreH11 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (pts_l)) )) (PreH12 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (pts_l)) )),
  (IntArray.full coords (2 * n ) flat )
  **  ((( &( "tmp_y" ) )) # Int  |-> (Znth ((2 * i ) + 1 ) flat 0))
  **  ((( &( "tmp_x" ) )) # Int  |-> (Znth (2 * i ) flat 0))
  **  ((( &( "coords" ) )) # Ptr  |-> coords)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((2 * i ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (2 * i )) ”
.

Definition swap_points_safety_wit_8 :=
forall (flat: (@list Z)) (pts_l: (@list point)) (coords: Z) (n: Z) (i: Z) (j: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= j)) (PreH4 : (j < n)) (PreH5 : (0 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (((@Zlength point) (pts_l)) = n)) (PreH8 : (FlatPoints flat pts_l )) (PreH9 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (pts_l)) )) (PreH10 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (pts_l)) )) (PreH11 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (pts_l)) )) (PreH12 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (pts_l)) )),
  (IntArray.full coords (2 * n ) flat )
  **  ((( &( "tmp_y" ) )) # Int  |-> (Znth ((2 * i ) + 1 ) flat 0))
  **  ((( &( "tmp_x" ) )) # Int  |-> (Znth (2 * i ) flat 0))
  **  ((( &( "coords" ) )) # Ptr  |-> coords)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition swap_points_safety_wit_9 :=
forall (flat: (@list Z)) (pts_l: (@list point)) (coords: Z) (n: Z) (i: Z) (j: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= j)) (PreH4 : (j < n)) (PreH5 : (0 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (((@Zlength point) (pts_l)) = n)) (PreH8 : (FlatPoints flat pts_l )) (PreH9 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (pts_l)) )) (PreH10 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (pts_l)) )) (PreH11 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (pts_l)) )) (PreH12 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (pts_l)) )),
  (IntArray.full coords (2 * n ) flat )
  **  ((( &( "tmp_y" ) )) # Int  |-> (Znth ((2 * i ) + 1 ) flat 0))
  **  ((( &( "tmp_x" ) )) # Int  |-> (Znth (2 * i ) flat 0))
  **  ((( &( "coords" ) )) # Ptr  |-> coords)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((2 * j ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (2 * j )) ”
.

Definition swap_points_safety_wit_10 :=
forall (flat: (@list Z)) (pts_l: (@list point)) (coords: Z) (n: Z) (i: Z) (j: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= j)) (PreH4 : (j < n)) (PreH5 : (0 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (((@Zlength point) (pts_l)) = n)) (PreH8 : (FlatPoints flat pts_l )) (PreH9 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (pts_l)) )) (PreH10 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (pts_l)) )) (PreH11 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (pts_l)) )) (PreH12 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (pts_l)) )),
  (IntArray.full coords (2 * n ) flat )
  **  ((( &( "tmp_y" ) )) # Int  |-> (Znth ((2 * i ) + 1 ) flat 0))
  **  ((( &( "tmp_x" ) )) # Int  |-> (Znth (2 * i ) flat 0))
  **  ((( &( "coords" ) )) # Ptr  |-> coords)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition swap_points_safety_wit_11 :=
forall (flat: (@list Z)) (pts_l: (@list point)) (coords: Z) (n: Z) (i: Z) (j: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= j)) (PreH4 : (j < n)) (PreH5 : (0 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (((@Zlength point) (pts_l)) = n)) (PreH8 : (FlatPoints flat pts_l )) (PreH9 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (pts_l)) )) (PreH10 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (pts_l)) )) (PreH11 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (pts_l)) )) (PreH12 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (pts_l)) )),
  (IntArray.full coords (2 * n ) ((@replace_Znth Z) ((2 * i )) ((Znth (2 * j ) flat 0)) (flat)) )
  **  ((( &( "tmp_y" ) )) # Int  |-> (Znth ((2 * i ) + 1 ) flat 0))
  **  ((( &( "tmp_x" ) )) # Int  |-> (Znth (2 * i ) flat 0))
  **  ((( &( "coords" ) )) # Ptr  |-> coords)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (((2 * i ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((2 * i ) + 1 )) ”
.

Definition swap_points_safety_wit_12 :=
forall (flat: (@list Z)) (pts_l: (@list point)) (coords: Z) (n: Z) (i: Z) (j: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= j)) (PreH4 : (j < n)) (PreH5 : (0 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (((@Zlength point) (pts_l)) = n)) (PreH8 : (FlatPoints flat pts_l )) (PreH9 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (pts_l)) )) (PreH10 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (pts_l)) )) (PreH11 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (pts_l)) )) (PreH12 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (pts_l)) )),
  (IntArray.full coords (2 * n ) ((@replace_Znth Z) ((2 * i )) ((Znth (2 * j ) flat 0)) (flat)) )
  **  ((( &( "tmp_y" ) )) # Int  |-> (Znth ((2 * i ) + 1 ) flat 0))
  **  ((( &( "tmp_x" ) )) # Int  |-> (Znth (2 * i ) flat 0))
  **  ((( &( "coords" ) )) # Ptr  |-> coords)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((2 * i ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (2 * i )) ”
.

Definition swap_points_safety_wit_13 :=
forall (flat: (@list Z)) (pts_l: (@list point)) (coords: Z) (n: Z) (i: Z) (j: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= j)) (PreH4 : (j < n)) (PreH5 : (0 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (((@Zlength point) (pts_l)) = n)) (PreH8 : (FlatPoints flat pts_l )) (PreH9 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (pts_l)) )) (PreH10 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (pts_l)) )) (PreH11 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (pts_l)) )) (PreH12 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (pts_l)) )),
  (IntArray.full coords (2 * n ) ((@replace_Znth Z) ((2 * i )) ((Znth (2 * j ) flat 0)) (flat)) )
  **  ((( &( "tmp_y" ) )) # Int  |-> (Znth ((2 * i ) + 1 ) flat 0))
  **  ((( &( "tmp_x" ) )) # Int  |-> (Znth (2 * i ) flat 0))
  **  ((( &( "coords" ) )) # Ptr  |-> coords)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition swap_points_safety_wit_14 :=
forall (flat: (@list Z)) (pts_l: (@list point)) (coords: Z) (n: Z) (i: Z) (j: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= j)) (PreH4 : (j < n)) (PreH5 : (0 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (((@Zlength point) (pts_l)) = n)) (PreH8 : (FlatPoints flat pts_l )) (PreH9 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (pts_l)) )) (PreH10 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (pts_l)) )) (PreH11 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (pts_l)) )) (PreH12 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (pts_l)) )),
  (IntArray.full coords (2 * n ) ((@replace_Znth Z) ((2 * i )) ((Znth (2 * j ) flat 0)) (flat)) )
  **  ((( &( "tmp_y" ) )) # Int  |-> (Znth ((2 * i ) + 1 ) flat 0))
  **  ((( &( "tmp_x" ) )) # Int  |-> (Znth (2 * i ) flat 0))
  **  ((( &( "coords" ) )) # Ptr  |-> coords)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition swap_points_safety_wit_15 :=
forall (flat: (@list Z)) (pts_l: (@list point)) (coords: Z) (n: Z) (i: Z) (j: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= j)) (PreH4 : (j < n)) (PreH5 : (0 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (((@Zlength point) (pts_l)) = n)) (PreH8 : (FlatPoints flat pts_l )) (PreH9 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (pts_l)) )) (PreH10 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (pts_l)) )) (PreH11 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (pts_l)) )) (PreH12 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (pts_l)) )),
  (IntArray.full coords (2 * n ) ((@replace_Znth Z) ((2 * i )) ((Znth (2 * j ) flat 0)) (flat)) )
  **  ((( &( "tmp_y" ) )) # Int  |-> (Znth ((2 * i ) + 1 ) flat 0))
  **  ((( &( "tmp_x" ) )) # Int  |-> (Znth (2 * i ) flat 0))
  **  ((( &( "coords" ) )) # Ptr  |-> coords)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (((2 * j ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((2 * j ) + 1 )) ”
.

Definition swap_points_safety_wit_16 :=
forall (flat: (@list Z)) (pts_l: (@list point)) (coords: Z) (n: Z) (i: Z) (j: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= j)) (PreH4 : (j < n)) (PreH5 : (0 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (((@Zlength point) (pts_l)) = n)) (PreH8 : (FlatPoints flat pts_l )) (PreH9 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (pts_l)) )) (PreH10 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (pts_l)) )) (PreH11 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (pts_l)) )) (PreH12 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (pts_l)) )),
  (IntArray.full coords (2 * n ) ((@replace_Znth Z) ((2 * i )) ((Znth (2 * j ) flat 0)) (flat)) )
  **  ((( &( "tmp_y" ) )) # Int  |-> (Znth ((2 * i ) + 1 ) flat 0))
  **  ((( &( "tmp_x" ) )) # Int  |-> (Znth (2 * i ) flat 0))
  **  ((( &( "coords" ) )) # Ptr  |-> coords)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((2 * j ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (2 * j )) ”
.

Definition swap_points_safety_wit_17 :=
forall (flat: (@list Z)) (pts_l: (@list point)) (coords: Z) (n: Z) (i: Z) (j: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= j)) (PreH4 : (j < n)) (PreH5 : (0 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (((@Zlength point) (pts_l)) = n)) (PreH8 : (FlatPoints flat pts_l )) (PreH9 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (pts_l)) )) (PreH10 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (pts_l)) )) (PreH11 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (pts_l)) )) (PreH12 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (pts_l)) )),
  (IntArray.full coords (2 * n ) ((@replace_Znth Z) ((2 * i )) ((Znth (2 * j ) flat 0)) (flat)) )
  **  ((( &( "tmp_y" ) )) # Int  |-> (Znth ((2 * i ) + 1 ) flat 0))
  **  ((( &( "tmp_x" ) )) # Int  |-> (Znth (2 * i ) flat 0))
  **  ((( &( "coords" ) )) # Ptr  |-> coords)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition swap_points_safety_wit_18 :=
forall (flat: (@list Z)) (pts_l: (@list point)) (coords: Z) (n: Z) (i: Z) (j: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= j)) (PreH4 : (j < n)) (PreH5 : (0 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (((@Zlength point) (pts_l)) = n)) (PreH8 : (FlatPoints flat pts_l )) (PreH9 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (pts_l)) )) (PreH10 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (pts_l)) )) (PreH11 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (pts_l)) )) (PreH12 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (pts_l)) )),
  (IntArray.full coords (2 * n ) ((@replace_Znth Z) ((2 * i )) ((Znth (2 * j ) flat 0)) (flat)) )
  **  ((( &( "tmp_y" ) )) # Int  |-> (Znth ((2 * i ) + 1 ) flat 0))
  **  ((( &( "tmp_x" ) )) # Int  |-> (Znth (2 * i ) flat 0))
  **  ((( &( "coords" ) )) # Ptr  |-> coords)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition swap_points_safety_wit_19 :=
forall (flat: (@list Z)) (pts_l: (@list point)) (coords: Z) (n: Z) (i: Z) (j: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= j)) (PreH4 : (j < n)) (PreH5 : (0 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (((@Zlength point) (pts_l)) = n)) (PreH8 : (FlatPoints flat pts_l )) (PreH9 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (pts_l)) )) (PreH10 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (pts_l)) )) (PreH11 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (pts_l)) )) (PreH12 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (pts_l)) )),
  (IntArray.full coords (2 * n ) ((@replace_Znth Z) (((2 * i ) + 1 )) ((Znth ((2 * j ) + 1 ) ((@replace_Znth Z) ((2 * i )) ((Znth (2 * j ) flat 0)) (flat)) 0)) (((@replace_Znth Z) ((2 * i )) ((Znth (2 * j ) flat 0)) (flat)))) )
  **  ((( &( "tmp_y" ) )) # Int  |-> (Znth ((2 * i ) + 1 ) flat 0))
  **  ((( &( "tmp_x" ) )) # Int  |-> (Znth (2 * i ) flat 0))
  **  ((( &( "coords" ) )) # Ptr  |-> coords)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((2 * j ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (2 * j )) ”
.

Definition swap_points_safety_wit_20 :=
forall (flat: (@list Z)) (pts_l: (@list point)) (coords: Z) (n: Z) (i: Z) (j: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= j)) (PreH4 : (j < n)) (PreH5 : (0 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (((@Zlength point) (pts_l)) = n)) (PreH8 : (FlatPoints flat pts_l )) (PreH9 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (pts_l)) )) (PreH10 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (pts_l)) )) (PreH11 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (pts_l)) )) (PreH12 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (pts_l)) )),
  (IntArray.full coords (2 * n ) ((@replace_Znth Z) (((2 * i ) + 1 )) ((Znth ((2 * j ) + 1 ) ((@replace_Znth Z) ((2 * i )) ((Znth (2 * j ) flat 0)) (flat)) 0)) (((@replace_Znth Z) ((2 * i )) ((Znth (2 * j ) flat 0)) (flat)))) )
  **  ((( &( "tmp_y" ) )) # Int  |-> (Znth ((2 * i ) + 1 ) flat 0))
  **  ((( &( "tmp_x" ) )) # Int  |-> (Znth (2 * i ) flat 0))
  **  ((( &( "coords" ) )) # Ptr  |-> coords)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition swap_points_safety_wit_21 :=
forall (flat: (@list Z)) (pts_l: (@list point)) (coords: Z) (n: Z) (i: Z) (j: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= j)) (PreH4 : (j < n)) (PreH5 : (0 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (((@Zlength point) (pts_l)) = n)) (PreH8 : (FlatPoints flat pts_l )) (PreH9 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (pts_l)) )) (PreH10 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (pts_l)) )) (PreH11 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (pts_l)) )) (PreH12 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (pts_l)) )),
  (IntArray.full coords (2 * n ) ((@replace_Znth Z) ((2 * j )) ((Znth (2 * i ) flat 0)) (((@replace_Znth Z) (((2 * i ) + 1 )) ((Znth ((2 * j ) + 1 ) ((@replace_Znth Z) ((2 * i )) ((Znth (2 * j ) flat 0)) (flat)) 0)) (((@replace_Znth Z) ((2 * i )) ((Znth (2 * j ) flat 0)) (flat)))))) )
  **  ((( &( "tmp_y" ) )) # Int  |-> (Znth ((2 * i ) + 1 ) flat 0))
  **  ((( &( "tmp_x" ) )) # Int  |-> (Znth (2 * i ) flat 0))
  **  ((( &( "coords" ) )) # Ptr  |-> coords)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (((2 * j ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((2 * j ) + 1 )) ”
.

Definition swap_points_safety_wit_22 :=
forall (flat: (@list Z)) (pts_l: (@list point)) (coords: Z) (n: Z) (i: Z) (j: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= j)) (PreH4 : (j < n)) (PreH5 : (0 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (((@Zlength point) (pts_l)) = n)) (PreH8 : (FlatPoints flat pts_l )) (PreH9 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (pts_l)) )) (PreH10 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (pts_l)) )) (PreH11 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (pts_l)) )) (PreH12 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (pts_l)) )),
  (IntArray.full coords (2 * n ) ((@replace_Znth Z) ((2 * j )) ((Znth (2 * i ) flat 0)) (((@replace_Znth Z) (((2 * i ) + 1 )) ((Znth ((2 * j ) + 1 ) ((@replace_Znth Z) ((2 * i )) ((Znth (2 * j ) flat 0)) (flat)) 0)) (((@replace_Znth Z) ((2 * i )) ((Znth (2 * j ) flat 0)) (flat)))))) )
  **  ((( &( "tmp_y" ) )) # Int  |-> (Znth ((2 * i ) + 1 ) flat 0))
  **  ((( &( "tmp_x" ) )) # Int  |-> (Znth (2 * i ) flat 0))
  **  ((( &( "coords" ) )) # Ptr  |-> coords)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((2 * j ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (2 * j )) ”
.

Definition swap_points_safety_wit_23 :=
forall (flat: (@list Z)) (pts_l: (@list point)) (coords: Z) (n: Z) (i: Z) (j: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= j)) (PreH4 : (j < n)) (PreH5 : (0 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (((@Zlength point) (pts_l)) = n)) (PreH8 : (FlatPoints flat pts_l )) (PreH9 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (pts_l)) )) (PreH10 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (pts_l)) )) (PreH11 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (pts_l)) )) (PreH12 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (pts_l)) )),
  (IntArray.full coords (2 * n ) ((@replace_Znth Z) ((2 * j )) ((Znth (2 * i ) flat 0)) (((@replace_Znth Z) (((2 * i ) + 1 )) ((Znth ((2 * j ) + 1 ) ((@replace_Znth Z) ((2 * i )) ((Znth (2 * j ) flat 0)) (flat)) 0)) (((@replace_Znth Z) ((2 * i )) ((Znth (2 * j ) flat 0)) (flat)))))) )
  **  ((( &( "tmp_y" ) )) # Int  |-> (Znth ((2 * i ) + 1 ) flat 0))
  **  ((( &( "tmp_x" ) )) # Int  |-> (Znth (2 * i ) flat 0))
  **  ((( &( "coords" ) )) # Ptr  |-> coords)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition swap_points_safety_wit_24 :=
forall (flat: (@list Z)) (pts_l: (@list point)) (coords: Z) (n: Z) (i: Z) (j: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= j)) (PreH4 : (j < n)) (PreH5 : (0 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (((@Zlength point) (pts_l)) = n)) (PreH8 : (FlatPoints flat pts_l )) (PreH9 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (pts_l)) )) (PreH10 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (pts_l)) )) (PreH11 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (pts_l)) )) (PreH12 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (pts_l)) )),
  (IntArray.full coords (2 * n ) ((@replace_Znth Z) ((2 * j )) ((Znth (2 * i ) flat 0)) (((@replace_Znth Z) (((2 * i ) + 1 )) ((Znth ((2 * j ) + 1 ) ((@replace_Znth Z) ((2 * i )) ((Znth (2 * j ) flat 0)) (flat)) 0)) (((@replace_Znth Z) ((2 * i )) ((Znth (2 * j ) flat 0)) (flat)))))) )
  **  ((( &( "tmp_y" ) )) # Int  |-> (Znth ((2 * i ) + 1 ) flat 0))
  **  ((( &( "tmp_x" ) )) # Int  |-> (Znth (2 * i ) flat 0))
  **  ((( &( "coords" ) )) # Ptr  |-> coords)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition swap_points_return_wit_1 :=
(
forall (flat: (@list Z)) (pts_l: (@list point)) (coords: Z) (n: Z) (i: Z) (j: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= j)) (PreH4 : (j < n)) (PreH5 : (0 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (((@Zlength point) (pts_l)) = n)) (PreH8 : (FlatPoints flat pts_l )) (PreH9 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (pts_l)) )) (PreH10 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (pts_l)) )) (PreH11 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (pts_l)) )) (PreH12 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (pts_l)) )),
  (IntArray.full coords (2 * n ) ((@replace_Znth Z) (((2 * j ) + 1 )) ((Znth ((2 * i ) + 1 ) flat 0)) (((@replace_Znth Z) ((2 * j )) ((Znth (2 * i ) flat 0)) (((@replace_Znth Z) (((2 * i ) + 1 )) ((Znth ((2 * j ) + 1 ) ((@replace_Znth Z) ((2 * i )) ((Znth (2 * j ) flat 0)) (flat)) 0)) (((@replace_Znth Z) ((2 * i )) ((Znth (2 * j ) flat 0)) (flat)))))))) )
|--
  “ (FlatPoints (point_swap_flat (flat) (i) (j)) (point_swap_points (pts_l) (i) (j)) ) ”
  &&  “ (PointPermutation pts_l (point_swap_points (pts_l) (i) (j)) ) ”
  &&  (IntArray.full coords (2 * n ) (point_swap_flat (flat) (i) (j)) )
) \/
(
forall (flat: (@list Z)) (pts_l: (@list point)) (n: Z) (i: Z) (j: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= j)) (PreH4 : (j < n)) (PreH5 : (0 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (((@Zlength point) (pts_l)) = n)) (PreH8 : (FlatPoints flat pts_l )) (PreH9 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (pts_l)) )) (PreH10 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (pts_l)) )) (PreH11 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (pts_l)) )) (PreH12 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (pts_l)) )),
  TT && emp 
|--
  “ (PointPermutation pts_l (point_swap_points (pts_l) (i) (j)) ) ”
  &&  “ (FlatPoints (point_swap_flat (flat) (i) (j)) (point_swap_points (pts_l) (i) (j)) ) ”
  &&  “ (((@replace_Znth Z) (((2 * j ) + 1 )) ((Znth ((2 * i ) + 1 ) flat 0)) (((@replace_Znth Z) ((2 * j )) ((Znth (2 * i ) flat 0)) (((@replace_Znth Z) (((2 * i ) + 1 )) ((Znth ((2 * j ) + 1 ) ((@replace_Znth Z) ((2 * i )) ((Znth (2 * j ) flat 0)) (flat)) 0)) (((@replace_Znth Z) ((2 * i )) ((Znth (2 * j ) flat 0)) (flat)))))))) = (point_swap_flat (flat) (i) (j))) ”
  &&  emp
).

Definition swap_points_return_wit_1_split_goal_1 :=
forall (flat: (@list Z)) (pts_l: (@list point)) (n: Z) (i: Z) (j: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= j)) (PreH4 : (j < n)) (PreH5 : (0 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (((@Zlength point) (pts_l)) = n)) (PreH8 : (FlatPoints flat pts_l )) (PreH9 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (pts_l)) )) (PreH10 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (pts_l)) )) (PreH11 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (pts_l)) )) (PreH12 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (pts_l)) )),
  (PointPermutation pts_l (point_swap_points (pts_l) (i) (j)) )
.

Definition swap_points_return_wit_1_split_goal_2 :=
forall (flat: (@list Z)) (pts_l: (@list point)) (n: Z) (i: Z) (j: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= j)) (PreH4 : (j < n)) (PreH5 : (0 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (((@Zlength point) (pts_l)) = n)) (PreH8 : (FlatPoints flat pts_l )) (PreH9 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (pts_l)) )) (PreH10 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (pts_l)) )) (PreH11 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (pts_l)) )) (PreH12 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (pts_l)) )),
  (FlatPoints (point_swap_flat (flat) (i) (j)) (point_swap_points (pts_l) (i) (j)) )
.

Definition swap_points_return_wit_1_split_goal_3 :=
forall (flat: (@list Z)) (pts_l: (@list point)) (n: Z) (i: Z) (j: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= j)) (PreH4 : (j < n)) (PreH5 : (0 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (((@Zlength point) (pts_l)) = n)) (PreH8 : (FlatPoints flat pts_l )) (PreH9 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (pts_l)) )) (PreH10 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (pts_l)) )) (PreH11 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (pts_l)) )) (PreH12 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (pts_l)) )),
  (((@replace_Znth Z) (((2 * j ) + 1 )) ((Znth ((2 * i ) + 1 ) flat 0)) (((@replace_Znth Z) ((2 * j )) ((Znth (2 * i ) flat 0)) (((@replace_Znth Z) (((2 * i ) + 1 )) ((Znth ((2 * j ) + 1 ) ((@replace_Znth Z) ((2 * i )) ((Znth (2 * j ) flat 0)) (flat)) 0)) (((@replace_Znth Z) ((2 * i )) ((Znth (2 * j ) flat 0)) (flat)))))))) = (point_swap_flat (flat) (i) (j)))
.

Definition swap_points_partial_solve_wit_1 :=
forall (flat: (@list Z)) (pts_l: (@list point)) (coords: Z) (n: Z) (i: Z) (j: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= j)) (PreH4 : (j < n)) (PreH5 : (0 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (((@Zlength point) (pts_l)) = n)) (PreH8 : (FlatPoints flat pts_l )) (PreH9 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (pts_l)) )) (PreH10 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (pts_l)) )) (PreH11 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (pts_l)) )) (PreH12 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (pts_l)) )),
  (IntArray.full coords (2 * n ) flat )
|--
  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < n) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (((@Zlength point) (pts_l)) = n) ”
  &&  “ (FlatPoints flat pts_l ) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (pts_l)) ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (pts_l)) ) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (pts_l)) ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (pts_l)) ) ”
  &&  (((coords + ((2 * i ) * sizeof(INT)))) # Int  |-> (Znth (2 * i ) flat 0))
  **  (IntArray.missing_i coords (2 * i ) 0 (2 * n ) flat )
.

Definition swap_points_partial_solve_wit_2 :=
forall (flat: (@list Z)) (pts_l: (@list point)) (coords: Z) (n: Z) (i: Z) (j: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= j)) (PreH4 : (j < n)) (PreH5 : (0 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (((@Zlength point) (pts_l)) = n)) (PreH8 : (FlatPoints flat pts_l )) (PreH9 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (pts_l)) )) (PreH10 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (pts_l)) )) (PreH11 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (pts_l)) )) (PreH12 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (pts_l)) )),
  (IntArray.full coords (2 * n ) flat )
|--
  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < n) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (((@Zlength point) (pts_l)) = n) ”
  &&  “ (FlatPoints flat pts_l ) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (pts_l)) ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (pts_l)) ) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (pts_l)) ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (pts_l)) ) ”
  &&  (((coords + (((2 * i ) + 1 ) * sizeof(INT)))) # Int  |-> (Znth ((2 * i ) + 1 ) flat 0))
  **  (IntArray.missing_i coords ((2 * i ) + 1 ) 0 (2 * n ) flat )
.

Definition swap_points_partial_solve_wit_3 :=
forall (flat: (@list Z)) (pts_l: (@list point)) (coords: Z) (n: Z) (i: Z) (j: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= j)) (PreH4 : (j < n)) (PreH5 : (0 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (((@Zlength point) (pts_l)) = n)) (PreH8 : (FlatPoints flat pts_l )) (PreH9 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (pts_l)) )) (PreH10 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (pts_l)) )) (PreH11 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (pts_l)) )) (PreH12 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (pts_l)) )),
  (IntArray.full coords (2 * n ) flat )
|--
  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < n) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (((@Zlength point) (pts_l)) = n) ”
  &&  “ (FlatPoints flat pts_l ) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (pts_l)) ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (pts_l)) ) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (pts_l)) ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (pts_l)) ) ”
  &&  (((coords + ((2 * j ) * sizeof(INT)))) # Int  |-> (Znth (2 * j ) flat 0))
  **  (IntArray.missing_i coords (2 * j ) 0 (2 * n ) flat )
.

Definition swap_points_partial_solve_wit_4 :=
forall (flat: (@list Z)) (pts_l: (@list point)) (coords: Z) (n: Z) (i: Z) (j: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= j)) (PreH4 : (j < n)) (PreH5 : (0 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (((@Zlength point) (pts_l)) = n)) (PreH8 : (FlatPoints flat pts_l )) (PreH9 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (pts_l)) )) (PreH10 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (pts_l)) )) (PreH11 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (pts_l)) )) (PreH12 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (pts_l)) )),
  (IntArray.full coords (2 * n ) flat )
|--
  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < n) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (((@Zlength point) (pts_l)) = n) ”
  &&  “ (FlatPoints flat pts_l ) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (pts_l)) ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (pts_l)) ) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (pts_l)) ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (pts_l)) ) ”
  &&  (((coords + ((2 * i ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i coords (2 * i ) 0 (2 * n ) flat )
.

Definition swap_points_partial_solve_wit_5 :=
forall (flat: (@list Z)) (pts_l: (@list point)) (coords: Z) (n: Z) (i: Z) (j: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= j)) (PreH4 : (j < n)) (PreH5 : (0 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (((@Zlength point) (pts_l)) = n)) (PreH8 : (FlatPoints flat pts_l )) (PreH9 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (pts_l)) )) (PreH10 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (pts_l)) )) (PreH11 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (pts_l)) )) (PreH12 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (pts_l)) )),
  (IntArray.full coords (2 * n ) ((@replace_Znth Z) ((2 * i )) ((Znth (2 * j ) flat 0)) (flat)) )
|--
  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < n) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (((@Zlength point) (pts_l)) = n) ”
  &&  “ (FlatPoints flat pts_l ) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (pts_l)) ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (pts_l)) ) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (pts_l)) ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (pts_l)) ) ”
  &&  (((coords + (((2 * j ) + 1 ) * sizeof(INT)))) # Int  |-> (Znth ((2 * j ) + 1 ) ((@replace_Znth Z) ((2 * i )) ((Znth (2 * j ) flat 0)) (flat)) 0))
  **  (IntArray.missing_i coords ((2 * j ) + 1 ) 0 (2 * n ) ((@replace_Znth Z) ((2 * i )) ((Znth (2 * j ) flat 0)) (flat)) )
.

Definition swap_points_partial_solve_wit_6 :=
forall (flat: (@list Z)) (pts_l: (@list point)) (coords: Z) (n: Z) (i: Z) (j: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= j)) (PreH4 : (j < n)) (PreH5 : (0 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (((@Zlength point) (pts_l)) = n)) (PreH8 : (FlatPoints flat pts_l )) (PreH9 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (pts_l)) )) (PreH10 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (pts_l)) )) (PreH11 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (pts_l)) )) (PreH12 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (pts_l)) )),
  (IntArray.full coords (2 * n ) ((@replace_Znth Z) ((2 * i )) ((Znth (2 * j ) flat 0)) (flat)) )
|--
  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < n) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (((@Zlength point) (pts_l)) = n) ”
  &&  “ (FlatPoints flat pts_l ) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (pts_l)) ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (pts_l)) ) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (pts_l)) ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (pts_l)) ) ”
  &&  (((coords + (((2 * i ) + 1 ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i coords ((2 * i ) + 1 ) 0 (2 * n ) ((@replace_Znth Z) ((2 * i )) ((Znth (2 * j ) flat 0)) (flat)) )
.

Definition swap_points_partial_solve_wit_7 :=
forall (flat: (@list Z)) (pts_l: (@list point)) (coords: Z) (n: Z) (i: Z) (j: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= j)) (PreH4 : (j < n)) (PreH5 : (0 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (((@Zlength point) (pts_l)) = n)) (PreH8 : (FlatPoints flat pts_l )) (PreH9 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (pts_l)) )) (PreH10 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (pts_l)) )) (PreH11 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (pts_l)) )) (PreH12 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (pts_l)) )),
  (IntArray.full coords (2 * n ) ((@replace_Znth Z) (((2 * i ) + 1 )) ((Znth ((2 * j ) + 1 ) ((@replace_Znth Z) ((2 * i )) ((Znth (2 * j ) flat 0)) (flat)) 0)) (((@replace_Znth Z) ((2 * i )) ((Znth (2 * j ) flat 0)) (flat)))) )
|--
  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < n) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (((@Zlength point) (pts_l)) = n) ”
  &&  “ (FlatPoints flat pts_l ) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (pts_l)) ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (pts_l)) ) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (pts_l)) ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (pts_l)) ) ”
  &&  (((coords + ((2 * j ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i coords (2 * j ) 0 (2 * n ) ((@replace_Znth Z) (((2 * i ) + 1 )) ((Znth ((2 * j ) + 1 ) ((@replace_Znth Z) ((2 * i )) ((Znth (2 * j ) flat 0)) (flat)) 0)) (((@replace_Znth Z) ((2 * i )) ((Znth (2 * j ) flat 0)) (flat)))) )
.

Definition swap_points_partial_solve_wit_8 :=
forall (flat: (@list Z)) (pts_l: (@list point)) (coords: Z) (n: Z) (i: Z) (j: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= j)) (PreH4 : (j < n)) (PreH5 : (0 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (((@Zlength point) (pts_l)) = n)) (PreH8 : (FlatPoints flat pts_l )) (PreH9 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (pts_l)) )) (PreH10 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (pts_l)) )) (PreH11 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (pts_l)) )) (PreH12 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (pts_l)) )),
  (IntArray.full coords (2 * n ) ((@replace_Znth Z) ((2 * j )) ((Znth (2 * i ) flat 0)) (((@replace_Znth Z) (((2 * i ) + 1 )) ((Znth ((2 * j ) + 1 ) ((@replace_Znth Z) ((2 * i )) ((Znth (2 * j ) flat 0)) (flat)) 0)) (((@replace_Znth Z) ((2 * i )) ((Znth (2 * j ) flat 0)) (flat)))))) )
|--
  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < n) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (((@Zlength point) (pts_l)) = n) ”
  &&  “ (FlatPoints flat pts_l ) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (pts_l)) ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (pts_l)) ) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (pts_l)) ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (pts_l)) ) ”
  &&  (((coords + (((2 * j ) + 1 ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i coords ((2 * j ) + 1 ) 0 (2 * n ) ((@replace_Znth Z) ((2 * j )) ((Znth (2 * i ) flat 0)) (((@replace_Znth Z) (((2 * i ) + 1 )) ((Znth ((2 * j ) + 1 ) ((@replace_Znth Z) ((2 * i )) ((Znth (2 * j ) flat 0)) (flat)) 0)) (((@replace_Znth Z) ((2 * i )) ((Znth (2 * j ) flat 0)) (flat)))))) )
.

(*----- Function partition_points -----*)

Definition partition_points_safety_wit_1 :=
forall (flat: (@list Z)) (pts_l: (@list point)) (coords: Z) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z)  (PreH1 : (0 <= low)) (PreH2 : (low <= high)) (PreH3 : (high < n)) (PreH4 : (0 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (((@Zlength point) (pts_l)) = n)) (PreH7 : (FlatPoints flat pts_l )) (PreH8 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH9 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH10 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH11 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )),
  ((( &( "pivot_x" ) )) # Int  |->_)
  **  ((( &( "coords" ) )) # Ptr  |-> coords)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  (IntArray.full coords (2 * n ) flat )
|--
  “ ((2 * high ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (2 * high )) ”
.

Definition partition_points_safety_wit_2 :=
forall (flat: (@list Z)) (pts_l: (@list point)) (coords: Z) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z)  (PreH1 : (0 <= low)) (PreH2 : (low <= high)) (PreH3 : (high < n)) (PreH4 : (0 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (((@Zlength point) (pts_l)) = n)) (PreH7 : (FlatPoints flat pts_l )) (PreH8 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH9 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH10 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH11 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )),
  ((( &( "pivot_x" ) )) # Int  |->_)
  **  ((( &( "coords" ) )) # Ptr  |-> coords)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  (IntArray.full coords (2 * n ) flat )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition partition_points_safety_wit_3 :=
forall (flat: (@list Z)) (pts_l: (@list point)) (coords: Z) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z)  (PreH1 : (0 <= low)) (PreH2 : (low <= high)) (PreH3 : (high < n)) (PreH4 : (0 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (((@Zlength point) (pts_l)) = n)) (PreH7 : (FlatPoints flat pts_l )) (PreH8 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH9 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH10 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH11 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )),
  ((( &( "pivot_y" ) )) # Int  |->_)
  **  (IntArray.full coords (2 * n ) flat )
  **  ((( &( "pivot_x" ) )) # Int  |-> (Znth (2 * high ) flat 0))
  **  ((( &( "coords" ) )) # Ptr  |-> coords)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
|--
  “ (((2 * high ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((2 * high ) + 1 )) ”
.

Definition partition_points_safety_wit_4 :=
forall (flat: (@list Z)) (pts_l: (@list point)) (coords: Z) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z)  (PreH1 : (0 <= low)) (PreH2 : (low <= high)) (PreH3 : (high < n)) (PreH4 : (0 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (((@Zlength point) (pts_l)) = n)) (PreH7 : (FlatPoints flat pts_l )) (PreH8 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH9 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH10 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH11 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )),
  ((( &( "pivot_y" ) )) # Int  |->_)
  **  (IntArray.full coords (2 * n ) flat )
  **  ((( &( "pivot_x" ) )) # Int  |-> (Znth (2 * high ) flat 0))
  **  ((( &( "coords" ) )) # Ptr  |-> coords)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
|--
  “ ((2 * high ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (2 * high )) ”
.

Definition partition_points_safety_wit_5 :=
forall (flat: (@list Z)) (pts_l: (@list point)) (coords: Z) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z)  (PreH1 : (0 <= low)) (PreH2 : (low <= high)) (PreH3 : (high < n)) (PreH4 : (0 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (((@Zlength point) (pts_l)) = n)) (PreH7 : (FlatPoints flat pts_l )) (PreH8 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH9 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH10 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH11 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )),
  ((( &( "pivot_y" ) )) # Int  |->_)
  **  (IntArray.full coords (2 * n ) flat )
  **  ((( &( "pivot_x" ) )) # Int  |-> (Znth (2 * high ) flat 0))
  **  ((( &( "coords" ) )) # Ptr  |-> coords)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition partition_points_safety_wit_6 :=
forall (flat: (@list Z)) (pts_l: (@list point)) (coords: Z) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z)  (PreH1 : (0 <= low)) (PreH2 : (low <= high)) (PreH3 : (high < n)) (PreH4 : (0 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (((@Zlength point) (pts_l)) = n)) (PreH7 : (FlatPoints flat pts_l )) (PreH8 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH9 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH10 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH11 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )),
  ((( &( "pivot_y" ) )) # Int  |->_)
  **  (IntArray.full coords (2 * n ) flat )
  **  ((( &( "pivot_x" ) )) # Int  |-> (Znth (2 * high ) flat 0))
  **  ((( &( "coords" ) )) # Ptr  |-> coords)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition partition_points_safety_wit_7 :=
forall (flat: (@list Z)) (pts_l: (@list point)) (coords: Z) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z)  (PreH1 : (0 <= low)) (PreH2 : (low <= high)) (PreH3 : (high < n)) (PreH4 : (0 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (((@Zlength point) (pts_l)) = n)) (PreH7 : (FlatPoints flat pts_l )) (PreH8 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH9 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH10 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH11 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )),
  ((( &( "i" ) )) # Int  |->_)
  **  (IntArray.full coords (2 * n ) flat )
  **  ((( &( "pivot_y" ) )) # Int  |-> (Znth ((2 * high ) + 1 ) flat 0))
  **  ((( &( "pivot_x" ) )) # Int  |-> (Znth (2 * high ) flat 0))
  **  ((( &( "coords" ) )) # Ptr  |-> coords)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
|--
  “ ((low - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (low - 1 )) ”
.

Definition partition_points_safety_wit_8 :=
forall (flat: (@list Z)) (pts_l: (@list point)) (coords: Z) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z)  (PreH1 : (0 <= low)) (PreH2 : (low <= high)) (PreH3 : (high < n)) (PreH4 : (0 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (((@Zlength point) (pts_l)) = n)) (PreH7 : (FlatPoints flat pts_l )) (PreH8 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH9 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH10 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH11 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )),
  ((( &( "i" ) )) # Int  |->_)
  **  (IntArray.full coords (2 * n ) flat )
  **  ((( &( "pivot_y" ) )) # Int  |-> (Znth ((2 * high ) + 1 ) flat 0))
  **  ((( &( "pivot_x" ) )) # Int  |-> (Znth (2 * high ) flat 0))
  **  ((( &( "coords" ) )) # Ptr  |-> coords)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition partition_points_safety_wit_9 :=
forall (pts_l: (@list point)) (coords: Z) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (flat_cur: (@list Z)) (pts_cur: (@list point)) (i: Z) (j: Z) (pivot_y: Z) (pivot_x: Z)  (PreH1 : (j < high)) (PreH2 : (0 <= low)) (PreH3 : (low <= high)) (PreH4 : (high < n)) (PreH5 : (0 <= n)) (PreH6 : (n <= 50000)) (PreH7 : ((low - 1 ) <= i)) (PreH8 : (i < j)) (PreH9 : (j <= high)) (PreH10 : (((@Zlength point) (pts_l)) = n)) (PreH11 : (((@Zlength point) (pts_cur)) = n)) (PreH12 : ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur) (default_point)))) (PreH13 : (FlatPoints flat_cur pts_cur )) (PreH14 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (pts_cur)) )) (PreH15 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (pts_cur)) )) (PreH16 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (pts_cur)) )) (PreH17 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (pts_cur)) )) (PreH18 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH19 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH20 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH21 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH22 : (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point (pivot_x) (pivot_y)) i j )),
  ((( &( "ax" ) )) # Int  |->_)
  **  ((( &( "coords" ) )) # Ptr  |-> coords)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "pivot_y" ) )) # Int  |-> pivot_y)
  **  ((( &( "pivot_x" ) )) # Int  |-> pivot_x)
  **  (IntArray.full coords (2 * n ) flat_cur )
|--
  “ ((2 * j ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (2 * j )) ”
.

Definition partition_points_safety_wit_10 :=
forall (pts_l: (@list point)) (coords: Z) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (flat_cur: (@list Z)) (pts_cur: (@list point)) (i: Z) (j: Z) (pivot_y: Z) (pivot_x: Z)  (PreH1 : (j < high)) (PreH2 : (0 <= low)) (PreH3 : (low <= high)) (PreH4 : (high < n)) (PreH5 : (0 <= n)) (PreH6 : (n <= 50000)) (PreH7 : ((low - 1 ) <= i)) (PreH8 : (i < j)) (PreH9 : (j <= high)) (PreH10 : (((@Zlength point) (pts_l)) = n)) (PreH11 : (((@Zlength point) (pts_cur)) = n)) (PreH12 : ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur) (default_point)))) (PreH13 : (FlatPoints flat_cur pts_cur )) (PreH14 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (pts_cur)) )) (PreH15 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (pts_cur)) )) (PreH16 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (pts_cur)) )) (PreH17 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (pts_cur)) )) (PreH18 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH19 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH20 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH21 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH22 : (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point (pivot_x) (pivot_y)) i j )),
  ((( &( "ax" ) )) # Int  |->_)
  **  ((( &( "coords" ) )) # Ptr  |-> coords)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "pivot_y" ) )) # Int  |-> pivot_y)
  **  ((( &( "pivot_x" ) )) # Int  |-> pivot_x)
  **  (IntArray.full coords (2 * n ) flat_cur )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition partition_points_safety_wit_11 :=
forall (pts_l: (@list point)) (coords: Z) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (flat_cur: (@list Z)) (pts_cur: (@list point)) (i: Z) (j: Z) (pivot_y: Z) (pivot_x: Z)  (PreH1 : (j < high)) (PreH2 : (0 <= low)) (PreH3 : (low <= high)) (PreH4 : (high < n)) (PreH5 : (0 <= n)) (PreH6 : (n <= 50000)) (PreH7 : ((low - 1 ) <= i)) (PreH8 : (i < j)) (PreH9 : (j <= high)) (PreH10 : (((@Zlength point) (pts_l)) = n)) (PreH11 : (((@Zlength point) (pts_cur)) = n)) (PreH12 : ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur) (default_point)))) (PreH13 : (FlatPoints flat_cur pts_cur )) (PreH14 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (pts_cur)) )) (PreH15 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (pts_cur)) )) (PreH16 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (pts_cur)) )) (PreH17 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (pts_cur)) )) (PreH18 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH19 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH20 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH21 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH22 : (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point (pivot_x) (pivot_y)) i j )),
  ((( &( "ay" ) )) # Int  |->_)
  **  (IntArray.full coords (2 * n ) flat_cur )
  **  ((( &( "ax" ) )) # Int  |-> (Znth (2 * j ) flat_cur 0))
  **  ((( &( "coords" ) )) # Ptr  |-> coords)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "pivot_y" ) )) # Int  |-> pivot_y)
  **  ((( &( "pivot_x" ) )) # Int  |-> pivot_x)
|--
  “ (((2 * j ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((2 * j ) + 1 )) ”
.

Definition partition_points_safety_wit_12 :=
forall (pts_l: (@list point)) (coords: Z) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (flat_cur: (@list Z)) (pts_cur: (@list point)) (i: Z) (j: Z) (pivot_y: Z) (pivot_x: Z)  (PreH1 : (j < high)) (PreH2 : (0 <= low)) (PreH3 : (low <= high)) (PreH4 : (high < n)) (PreH5 : (0 <= n)) (PreH6 : (n <= 50000)) (PreH7 : ((low - 1 ) <= i)) (PreH8 : (i < j)) (PreH9 : (j <= high)) (PreH10 : (((@Zlength point) (pts_l)) = n)) (PreH11 : (((@Zlength point) (pts_cur)) = n)) (PreH12 : ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur) (default_point)))) (PreH13 : (FlatPoints flat_cur pts_cur )) (PreH14 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (pts_cur)) )) (PreH15 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (pts_cur)) )) (PreH16 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (pts_cur)) )) (PreH17 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (pts_cur)) )) (PreH18 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH19 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH20 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH21 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH22 : (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point (pivot_x) (pivot_y)) i j )),
  ((( &( "ay" ) )) # Int  |->_)
  **  (IntArray.full coords (2 * n ) flat_cur )
  **  ((( &( "ax" ) )) # Int  |-> (Znth (2 * j ) flat_cur 0))
  **  ((( &( "coords" ) )) # Ptr  |-> coords)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "pivot_y" ) )) # Int  |-> pivot_y)
  **  ((( &( "pivot_x" ) )) # Int  |-> pivot_x)
|--
  “ ((2 * j ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (2 * j )) ”
.

Definition partition_points_safety_wit_13 :=
forall (pts_l: (@list point)) (coords: Z) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (flat_cur: (@list Z)) (pts_cur: (@list point)) (i: Z) (j: Z) (pivot_y: Z) (pivot_x: Z)  (PreH1 : (j < high)) (PreH2 : (0 <= low)) (PreH3 : (low <= high)) (PreH4 : (high < n)) (PreH5 : (0 <= n)) (PreH6 : (n <= 50000)) (PreH7 : ((low - 1 ) <= i)) (PreH8 : (i < j)) (PreH9 : (j <= high)) (PreH10 : (((@Zlength point) (pts_l)) = n)) (PreH11 : (((@Zlength point) (pts_cur)) = n)) (PreH12 : ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur) (default_point)))) (PreH13 : (FlatPoints flat_cur pts_cur )) (PreH14 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (pts_cur)) )) (PreH15 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (pts_cur)) )) (PreH16 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (pts_cur)) )) (PreH17 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (pts_cur)) )) (PreH18 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH19 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH20 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH21 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH22 : (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point (pivot_x) (pivot_y)) i j )),
  ((( &( "ay" ) )) # Int  |->_)
  **  (IntArray.full coords (2 * n ) flat_cur )
  **  ((( &( "ax" ) )) # Int  |-> (Znth (2 * j ) flat_cur 0))
  **  ((( &( "coords" ) )) # Ptr  |-> coords)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "pivot_y" ) )) # Int  |-> pivot_y)
  **  ((( &( "pivot_x" ) )) # Int  |-> pivot_x)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition partition_points_safety_wit_14 :=
forall (pts_l: (@list point)) (coords: Z) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (flat_cur: (@list Z)) (pts_cur: (@list point)) (i: Z) (j: Z) (pivot_y: Z) (pivot_x: Z)  (PreH1 : (j < high)) (PreH2 : (0 <= low)) (PreH3 : (low <= high)) (PreH4 : (high < n)) (PreH5 : (0 <= n)) (PreH6 : (n <= 50000)) (PreH7 : ((low - 1 ) <= i)) (PreH8 : (i < j)) (PreH9 : (j <= high)) (PreH10 : (((@Zlength point) (pts_l)) = n)) (PreH11 : (((@Zlength point) (pts_cur)) = n)) (PreH12 : ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur) (default_point)))) (PreH13 : (FlatPoints flat_cur pts_cur )) (PreH14 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (pts_cur)) )) (PreH15 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (pts_cur)) )) (PreH16 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (pts_cur)) )) (PreH17 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (pts_cur)) )) (PreH18 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH19 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH20 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH21 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH22 : (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point (pivot_x) (pivot_y)) i j )),
  ((( &( "ay" ) )) # Int  |->_)
  **  (IntArray.full coords (2 * n ) flat_cur )
  **  ((( &( "ax" ) )) # Int  |-> (Znth (2 * j ) flat_cur 0))
  **  ((( &( "coords" ) )) # Ptr  |-> coords)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "pivot_y" ) )) # Int  |-> pivot_y)
  **  ((( &( "pivot_x" ) )) # Int  |-> pivot_x)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition partition_points_safety_wit_15 :=
forall (pts_l: (@list point)) (coords: Z) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (flat_cur: (@list Z)) (pts_cur: (@list point)) (i: Z) (j: Z) (pivot_y: Z) (pivot_x: Z) (retval: Z)  (PreH1 : (PolarCmpResult (mk_point (gx) (gy)) (mk_point ((Znth (2 * j ) flat_cur 0)) ((Znth ((2 * j ) + 1 ) flat_cur 0))) (mk_point (pivot_x) (pivot_y)) retval )) (PreH2 : (j < high)) (PreH3 : (0 <= low)) (PreH4 : (low <= high)) (PreH5 : (high < n)) (PreH6 : (0 <= n)) (PreH7 : (n <= 50000)) (PreH8 : ((low - 1 ) <= i)) (PreH9 : (i < j)) (PreH10 : (j <= high)) (PreH11 : (((@Zlength point) (pts_l)) = n)) (PreH12 : (((@Zlength point) (pts_cur)) = n)) (PreH13 : ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur) (default_point)))) (PreH14 : (FlatPoints flat_cur pts_cur )) (PreH15 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (pts_cur)) )) (PreH16 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (pts_cur)) )) (PreH17 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (pts_cur)) )) (PreH18 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (pts_cur)) )) (PreH19 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH20 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH21 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH22 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH23 : (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point (pivot_x) (pivot_y)) i j )),
  ((( &( "c" ) )) # Int  |-> retval)
  **  (IntArray.full coords (2 * n ) flat_cur )
  **  ((( &( "ay" ) )) # Int  |-> (Znth ((2 * j ) + 1 ) flat_cur 0))
  **  ((( &( "ax" ) )) # Int  |-> (Znth (2 * j ) flat_cur 0))
  **  ((( &( "coords" ) )) # Ptr  |-> coords)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "pivot_y" ) )) # Int  |-> pivot_y)
  **  ((( &( "pivot_x" ) )) # Int  |-> pivot_x)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition partition_points_safety_wit_16 :=
forall (pts_l: (@list point)) (coords: Z) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (flat_cur: (@list Z)) (pts_cur: (@list point)) (i: Z) (j: Z) (pivot_y: Z) (pivot_x: Z) (retval: Z)  (PreH1 : (retval <= 0)) (PreH2 : (PolarCmpResult (mk_point (gx) (gy)) (mk_point ((Znth (2 * j ) flat_cur 0)) ((Znth ((2 * j ) + 1 ) flat_cur 0))) (mk_point (pivot_x) (pivot_y)) retval )) (PreH3 : (j < high)) (PreH4 : (0 <= low)) (PreH5 : (low <= high)) (PreH6 : (high < n)) (PreH7 : (0 <= n)) (PreH8 : (n <= 50000)) (PreH9 : ((low - 1 ) <= i)) (PreH10 : (i < j)) (PreH11 : (j <= high)) (PreH12 : (((@Zlength point) (pts_l)) = n)) (PreH13 : (((@Zlength point) (pts_cur)) = n)) (PreH14 : ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur) (default_point)))) (PreH15 : (FlatPoints flat_cur pts_cur )) (PreH16 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (pts_cur)) )) (PreH17 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (pts_cur)) )) (PreH18 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (pts_cur)) )) (PreH19 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (pts_cur)) )) (PreH20 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH21 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH22 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH23 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH24 : (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point (pivot_x) (pivot_y)) i j )),
  ((( &( "c" ) )) # Int  |-> retval)
  **  (IntArray.full coords (2 * n ) flat_cur )
  **  ((( &( "ay" ) )) # Int  |-> (Znth ((2 * j ) + 1 ) flat_cur 0))
  **  ((( &( "ax" ) )) # Int  |-> (Znth (2 * j ) flat_cur 0))
  **  ((( &( "coords" ) )) # Ptr  |-> coords)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "pivot_y" ) )) # Int  |-> pivot_y)
  **  ((( &( "pivot_x" ) )) # Int  |-> pivot_x)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition partition_points_safety_wit_17 :=
forall (pts_l: (@list point)) (coords: Z) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (flat_cur: (@list Z)) (pts_cur: (@list point)) (i: Z) (j: Z) (pivot_y: Z) (pivot_x: Z) (retval: Z)  (PreH1 : (retval <= 0)) (PreH2 : (PolarCmpResult (mk_point (gx) (gy)) (mk_point ((Znth (2 * j ) flat_cur 0)) ((Znth ((2 * j ) + 1 ) flat_cur 0))) (mk_point (pivot_x) (pivot_y)) retval )) (PreH3 : (j < high)) (PreH4 : (0 <= low)) (PreH5 : (low <= high)) (PreH6 : (high < n)) (PreH7 : (0 <= n)) (PreH8 : (n <= 50000)) (PreH9 : ((low - 1 ) <= i)) (PreH10 : (i < j)) (PreH11 : (j <= high)) (PreH12 : (((@Zlength point) (pts_l)) = n)) (PreH13 : (((@Zlength point) (pts_cur)) = n)) (PreH14 : ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur) (default_point)))) (PreH15 : (FlatPoints flat_cur pts_cur )) (PreH16 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (pts_cur)) )) (PreH17 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (pts_cur)) )) (PreH18 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (pts_cur)) )) (PreH19 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (pts_cur)) )) (PreH20 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH21 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH22 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH23 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH24 : (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point (pivot_x) (pivot_y)) i j )),
  ((( &( "c" ) )) # Int  |-> retval)
  **  (IntArray.full coords (2 * n ) flat_cur )
  **  ((( &( "ay" ) )) # Int  |-> (Znth ((2 * j ) + 1 ) flat_cur 0))
  **  ((( &( "ax" ) )) # Int  |-> (Znth (2 * j ) flat_cur 0))
  **  ((( &( "coords" ) )) # Ptr  |-> coords)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "pivot_y" ) )) # Int  |-> pivot_y)
  **  ((( &( "pivot_x" ) )) # Int  |-> pivot_x)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition partition_points_safety_wit_18 :=
forall (pts_l: (@list point)) (coords: Z) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (flat_cur: (@list Z)) (pts_cur: (@list point)) (i: Z) (j: Z) (pivot_y: Z) (pivot_x: Z) (retval: Z)  (PreH1 : (FlatPoints (point_swap_flat (flat_cur) ((i + 1 )) (j)) (point_swap_points (pts_cur) ((i + 1 )) (j)) )) (PreH2 : (PointPermutation pts_cur (point_swap_points (pts_cur) ((i + 1 )) (j)) )) (PreH3 : (retval <= 0)) (PreH4 : (PolarCmpResult (mk_point (gx) (gy)) (mk_point ((Znth (2 * j ) flat_cur 0)) ((Znth ((2 * j ) + 1 ) flat_cur 0))) (mk_point (pivot_x) (pivot_y)) retval )) (PreH5 : (j < high)) (PreH6 : (0 <= low)) (PreH7 : (low <= high)) (PreH8 : (high < n)) (PreH9 : (0 <= n)) (PreH10 : (n <= 50000)) (PreH11 : ((low - 1 ) <= i)) (PreH12 : (i < j)) (PreH13 : (j <= high)) (PreH14 : (((@Zlength point) (pts_l)) = n)) (PreH15 : (((@Zlength point) (pts_cur)) = n)) (PreH16 : ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur) (default_point)))) (PreH17 : (FlatPoints flat_cur pts_cur )) (PreH18 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (pts_cur)) )) (PreH19 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (pts_cur)) )) (PreH20 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (pts_cur)) )) (PreH21 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (pts_cur)) )) (PreH22 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH23 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH24 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH25 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH26 : (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point (pivot_x) (pivot_y)) i j )),
  (IntArray.full coords (2 * n ) (point_swap_flat (flat_cur) ((i + 1 )) (j)) )
  **  ((( &( "coords" ) )) # Ptr  |-> coords)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "i" ) )) # Int  |-> (i + 1 ))
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "pivot_y" ) )) # Int  |-> pivot_y)
  **  ((( &( "pivot_x" ) )) # Int  |-> pivot_x)
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition partition_points_safety_wit_19 :=
forall (pts_l: (@list point)) (coords: Z) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (flat_cur: (@list Z)) (pts_cur: (@list point)) (i: Z) (j: Z) (pivot_y: Z) (pivot_x: Z) (retval: Z)  (PreH1 : (FlatPoints (point_swap_flat (flat_cur) ((i + 1 )) (j)) (point_swap_points (pts_cur) ((i + 1 )) (j)) )) (PreH2 : (PointPermutation pts_cur (point_swap_points (pts_cur) ((i + 1 )) (j)) )) (PreH3 : (retval <= 0)) (PreH4 : (PolarCmpResult (mk_point (gx) (gy)) (mk_point ((Znth (2 * j ) flat_cur 0)) ((Znth ((2 * j ) + 1 ) flat_cur 0))) (mk_point (pivot_x) (pivot_y)) retval )) (PreH5 : (j < high)) (PreH6 : (0 <= low)) (PreH7 : (low <= high)) (PreH8 : (high < n)) (PreH9 : (0 <= n)) (PreH10 : (n <= 50000)) (PreH11 : ((low - 1 ) <= i)) (PreH12 : (i < j)) (PreH13 : (j <= high)) (PreH14 : (((@Zlength point) (pts_l)) = n)) (PreH15 : (((@Zlength point) (pts_cur)) = n)) (PreH16 : ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur) (default_point)))) (PreH17 : (FlatPoints flat_cur pts_cur )) (PreH18 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (pts_cur)) )) (PreH19 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (pts_cur)) )) (PreH20 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (pts_cur)) )) (PreH21 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (pts_cur)) )) (PreH22 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH23 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH24 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH25 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH26 : (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point (pivot_x) (pivot_y)) i j )),
  (IntArray.full coords (2 * n ) (point_swap_flat (flat_cur) ((i + 1 )) (j)) )
  **  ((( &( "coords" ) )) # Ptr  |-> coords)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "i" ) )) # Int  |-> (i + 1 ))
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "pivot_y" ) )) # Int  |-> pivot_y)
  **  ((( &( "pivot_x" ) )) # Int  |-> pivot_x)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition partition_points_safety_wit_20 :=
forall (pts_l: (@list point)) (coords: Z) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (flat_cur: (@list Z)) (pts_cur: (@list point)) (i: Z) (j: Z) (pivot_y: Z) (pivot_x: Z) (retval: Z)  (PreH1 : (retval > 0)) (PreH2 : (PolarCmpResult (mk_point (gx) (gy)) (mk_point ((Znth (2 * j ) flat_cur 0)) ((Znth ((2 * j ) + 1 ) flat_cur 0))) (mk_point (pivot_x) (pivot_y)) retval )) (PreH3 : (j < high)) (PreH4 : (0 <= low)) (PreH5 : (low <= high)) (PreH6 : (high < n)) (PreH7 : (0 <= n)) (PreH8 : (n <= 50000)) (PreH9 : ((low - 1 ) <= i)) (PreH10 : (i < j)) (PreH11 : (j <= high)) (PreH12 : (((@Zlength point) (pts_l)) = n)) (PreH13 : (((@Zlength point) (pts_cur)) = n)) (PreH14 : ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur) (default_point)))) (PreH15 : (FlatPoints flat_cur pts_cur )) (PreH16 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (pts_cur)) )) (PreH17 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (pts_cur)) )) (PreH18 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (pts_cur)) )) (PreH19 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (pts_cur)) )) (PreH20 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH21 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH22 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH23 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH24 : (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point (pivot_x) (pivot_y)) i j )),
  (IntArray.full coords (2 * n ) flat_cur )
  **  ((( &( "coords" ) )) # Ptr  |-> coords)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "pivot_y" ) )) # Int  |-> pivot_y)
  **  ((( &( "pivot_x" ) )) # Int  |-> pivot_x)
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition partition_points_safety_wit_21 :=
forall (pts_l: (@list point)) (coords: Z) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (flat_cur: (@list Z)) (pts_cur: (@list point)) (i: Z) (j: Z) (pivot_y: Z) (pivot_x: Z) (retval: Z)  (PreH1 : (retval > 0)) (PreH2 : (PolarCmpResult (mk_point (gx) (gy)) (mk_point ((Znth (2 * j ) flat_cur 0)) ((Znth ((2 * j ) + 1 ) flat_cur 0))) (mk_point (pivot_x) (pivot_y)) retval )) (PreH3 : (j < high)) (PreH4 : (0 <= low)) (PreH5 : (low <= high)) (PreH6 : (high < n)) (PreH7 : (0 <= n)) (PreH8 : (n <= 50000)) (PreH9 : ((low - 1 ) <= i)) (PreH10 : (i < j)) (PreH11 : (j <= high)) (PreH12 : (((@Zlength point) (pts_l)) = n)) (PreH13 : (((@Zlength point) (pts_cur)) = n)) (PreH14 : ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur) (default_point)))) (PreH15 : (FlatPoints flat_cur pts_cur )) (PreH16 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (pts_cur)) )) (PreH17 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (pts_cur)) )) (PreH18 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (pts_cur)) )) (PreH19 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (pts_cur)) )) (PreH20 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH21 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH22 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH23 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH24 : (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point (pivot_x) (pivot_y)) i j )),
  (IntArray.full coords (2 * n ) flat_cur )
  **  ((( &( "coords" ) )) # Ptr  |-> coords)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "pivot_y" ) )) # Int  |-> pivot_y)
  **  ((( &( "pivot_x" ) )) # Int  |-> pivot_x)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition partition_points_safety_wit_22 :=
forall (pts_l: (@list point)) (coords: Z) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (flat_cur: (@list Z)) (pts_cur: (@list point)) (i: Z) (j: Z) (pivot_y: Z) (pivot_x: Z)  (PreH1 : (j >= high)) (PreH2 : (0 <= low)) (PreH3 : (low <= high)) (PreH4 : (high < n)) (PreH5 : (0 <= n)) (PreH6 : (n <= 50000)) (PreH7 : ((low - 1 ) <= i)) (PreH8 : (i < j)) (PreH9 : (j <= high)) (PreH10 : (((@Zlength point) (pts_l)) = n)) (PreH11 : (((@Zlength point) (pts_cur)) = n)) (PreH12 : ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur) (default_point)))) (PreH13 : (FlatPoints flat_cur pts_cur )) (PreH14 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (pts_cur)) )) (PreH15 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (pts_cur)) )) (PreH16 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (pts_cur)) )) (PreH17 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (pts_cur)) )) (PreH18 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH19 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH20 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH21 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH22 : (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point (pivot_x) (pivot_y)) i j )),
  ((( &( "coords" ) )) # Ptr  |-> coords)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "pivot_y" ) )) # Int  |-> pivot_y)
  **  ((( &( "pivot_x" ) )) # Int  |-> pivot_x)
  **  (IntArray.full coords (2 * n ) flat_cur )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition partition_points_safety_wit_23 :=
forall (pts_l: (@list point)) (coords: Z) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (flat_cur: (@list Z)) (pts_cur: (@list point)) (i: Z) (j: Z) (pivot_y: Z) (pivot_x: Z)  (PreH1 : (j >= high)) (PreH2 : (0 <= low)) (PreH3 : (low <= high)) (PreH4 : (high < n)) (PreH5 : (0 <= n)) (PreH6 : (n <= 50000)) (PreH7 : ((low - 1 ) <= i)) (PreH8 : (i < j)) (PreH9 : (j <= high)) (PreH10 : (((@Zlength point) (pts_l)) = n)) (PreH11 : (((@Zlength point) (pts_cur)) = n)) (PreH12 : ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur) (default_point)))) (PreH13 : (FlatPoints flat_cur pts_cur )) (PreH14 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (pts_cur)) )) (PreH15 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (pts_cur)) )) (PreH16 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (pts_cur)) )) (PreH17 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (pts_cur)) )) (PreH18 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH19 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH20 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH21 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH22 : (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point (pivot_x) (pivot_y)) i j )),
  ((( &( "coords" ) )) # Ptr  |-> coords)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "pivot_y" ) )) # Int  |-> pivot_y)
  **  ((( &( "pivot_x" ) )) # Int  |-> pivot_x)
  **  (IntArray.full coords (2 * n ) flat_cur )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition partition_points_safety_wit_24 :=
forall (pts_l: (@list point)) (coords: Z) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (flat_cur: (@list Z)) (pts_cur: (@list point)) (i: Z) (j: Z) (pivot_y: Z) (pivot_x: Z)  (PreH1 : (FlatPoints (point_swap_flat (flat_cur) ((i + 1 )) (high)) (point_swap_points (pts_cur) ((i + 1 )) (high)) )) (PreH2 : (PointPermutation pts_cur (point_swap_points (pts_cur) ((i + 1 )) (high)) )) (PreH3 : (j >= high)) (PreH4 : (0 <= low)) (PreH5 : (low <= high)) (PreH6 : (high < n)) (PreH7 : (0 <= n)) (PreH8 : (n <= 50000)) (PreH9 : ((low - 1 ) <= i)) (PreH10 : (i < j)) (PreH11 : (j <= high)) (PreH12 : (((@Zlength point) (pts_l)) = n)) (PreH13 : (((@Zlength point) (pts_cur)) = n)) (PreH14 : ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur) (default_point)))) (PreH15 : (FlatPoints flat_cur pts_cur )) (PreH16 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (pts_cur)) )) (PreH17 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (pts_cur)) )) (PreH18 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (pts_cur)) )) (PreH19 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (pts_cur)) )) (PreH20 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH21 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH22 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH23 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH24 : (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point (pivot_x) (pivot_y)) i j )),
  (IntArray.full coords (2 * n ) (point_swap_flat (flat_cur) ((i + 1 )) (high)) )
  **  ((( &( "coords" ) )) # Ptr  |-> coords)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "pivot_y" ) )) # Int  |-> pivot_y)
  **  ((( &( "pivot_x" ) )) # Int  |-> pivot_x)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition partition_points_safety_wit_25 :=
forall (pts_l: (@list point)) (coords: Z) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (flat_cur: (@list Z)) (pts_cur: (@list point)) (i: Z) (j: Z) (pivot_y: Z) (pivot_x: Z)  (PreH1 : (FlatPoints (point_swap_flat (flat_cur) ((i + 1 )) (high)) (point_swap_points (pts_cur) ((i + 1 )) (high)) )) (PreH2 : (PointPermutation pts_cur (point_swap_points (pts_cur) ((i + 1 )) (high)) )) (PreH3 : (j >= high)) (PreH4 : (0 <= low)) (PreH5 : (low <= high)) (PreH6 : (high < n)) (PreH7 : (0 <= n)) (PreH8 : (n <= 50000)) (PreH9 : ((low - 1 ) <= i)) (PreH10 : (i < j)) (PreH11 : (j <= high)) (PreH12 : (((@Zlength point) (pts_l)) = n)) (PreH13 : (((@Zlength point) (pts_cur)) = n)) (PreH14 : ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur) (default_point)))) (PreH15 : (FlatPoints flat_cur pts_cur )) (PreH16 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (pts_cur)) )) (PreH17 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (pts_cur)) )) (PreH18 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (pts_cur)) )) (PreH19 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (pts_cur)) )) (PreH20 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH21 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH22 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH23 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH24 : (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point (pivot_x) (pivot_y)) i j )),
  (IntArray.full coords (2 * n ) (point_swap_flat (flat_cur) ((i + 1 )) (high)) )
  **  ((( &( "coords" ) )) # Ptr  |-> coords)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "pivot_y" ) )) # Int  |-> pivot_y)
  **  ((( &( "pivot_x" ) )) # Int  |-> pivot_x)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition partition_points_entail_wit_1 :=
(
forall (flat: (@list Z)) (pts_l: (@list point)) (coords: Z) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z)  (PreH1 : (0 <= low)) (PreH2 : (low <= high)) (PreH3 : (high < n)) (PreH4 : (0 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (((@Zlength point) (pts_l)) = n)) (PreH7 : (FlatPoints flat pts_l )) (PreH8 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH9 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH10 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH11 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )),
  (IntArray.full coords (2 * n ) flat )
|--
  EX (flat_cur: (@list Z))  (pts_cur: (@list point)) ,
  “ (0 <= low) ”
  &&  “ (low <= high) ”
  &&  “ (high < n) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ ((low - 1 ) <= (low - 1 )) ”
  &&  “ ((low - 1 ) < low) ”
  &&  “ (low <= high) ”
  &&  “ (((@Zlength point) (pts_l)) = n) ”
  &&  “ (((@Zlength point) (pts_cur)) = n) ”
  &&  “ ((mk_point ((Znth (2 * high ) flat 0)) ((Znth ((2 * high ) + 1 ) flat 0))) = ((@Znth point) (high) (pts_cur) (default_point))) ”
  &&  “ (FlatPoints flat_cur pts_cur ) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (pts_cur)) ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (pts_cur)) ) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (pts_cur)) ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (pts_cur)) ) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) ) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) ) ”
  &&  “ (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point ((Znth (2 * high ) flat 0)) ((Znth ((2 * high ) + 1 ) flat 0))) (low - 1 ) low ) ”
  &&  (IntArray.full coords (2 * n ) flat_cur )
) \/
(
forall (flat: (@list Z)) (pts_l: (@list point)) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z)  (PreH1 : (0 <= low)) (PreH2 : (low <= high)) (PreH3 : (high < n)) (PreH4 : (0 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (((@Zlength point) (pts_l)) = n)) (PreH7 : (FlatPoints flat pts_l )) (PreH8 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH9 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH10 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH11 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )),
  TT && emp 
|--
  “ (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_l low high (mk_point ((Znth (2 * high ) flat 0)) ((Znth ((2 * high ) + 1 ) flat 0))) (low - 1 ) low ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (pts_l)) ) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (pts_l)) ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (pts_l)) ) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (pts_l)) ) ”
  &&  “ ((mk_point ((Znth (2 * high ) flat 0)) ((Znth ((2 * high ) + 1 ) flat 0))) = ((@Znth point) (high) (pts_l) (default_point))) ”
  &&  emp
).

Definition partition_points_entail_wit_1_split_goal_1 :=
forall (flat: (@list Z)) (pts_l: (@list point)) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z)  (PreH1 : (0 <= low)) (PreH2 : (low <= high)) (PreH3 : (high < n)) (PreH4 : (0 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (((@Zlength point) (pts_l)) = n)) (PreH7 : (FlatPoints flat pts_l )) (PreH8 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH9 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH10 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH11 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )),
  (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_l low high (mk_point ((Znth (2 * high ) flat 0)) ((Znth ((2 * high ) + 1 ) flat 0))) (low - 1 ) low )
.

Definition partition_points_entail_wit_1_split_goal_2 :=
forall (flat: (@list Z)) (pts_l: (@list point)) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z)  (PreH1 : (0 <= low)) (PreH2 : (low <= high)) (PreH3 : (high < n)) (PreH4 : (0 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (((@Zlength point) (pts_l)) = n)) (PreH7 : (FlatPoints flat pts_l )) (PreH8 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH9 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH10 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH11 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )),
  ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (pts_l)) )
.

Definition partition_points_entail_wit_1_split_goal_3 :=
forall (flat: (@list Z)) (pts_l: (@list point)) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z)  (PreH1 : (0 <= low)) (PreH2 : (low <= high)) (PreH3 : (high < n)) (PreH4 : (0 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (((@Zlength point) (pts_l)) = n)) (PreH7 : (FlatPoints flat pts_l )) (PreH8 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH9 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH10 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH11 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )),
  ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (pts_l)) )
.

Definition partition_points_entail_wit_1_split_goal_4 :=
forall (flat: (@list Z)) (pts_l: (@list point)) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z)  (PreH1 : (0 <= low)) (PreH2 : (low <= high)) (PreH3 : (high < n)) (PreH4 : (0 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (((@Zlength point) (pts_l)) = n)) (PreH7 : (FlatPoints flat pts_l )) (PreH8 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH9 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH10 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH11 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )),
  ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (pts_l)) )
.

Definition partition_points_entail_wit_1_split_goal_5 :=
forall (flat: (@list Z)) (pts_l: (@list point)) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z)  (PreH1 : (0 <= low)) (PreH2 : (low <= high)) (PreH3 : (high < n)) (PreH4 : (0 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (((@Zlength point) (pts_l)) = n)) (PreH7 : (FlatPoints flat pts_l )) (PreH8 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH9 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH10 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH11 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )),
  ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (pts_l)) )
.

Definition partition_points_entail_wit_1_split_goal_6 :=
forall (flat: (@list Z)) (pts_l: (@list point)) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z)  (PreH1 : (0 <= low)) (PreH2 : (low <= high)) (PreH3 : (high < n)) (PreH4 : (0 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (((@Zlength point) (pts_l)) = n)) (PreH7 : (FlatPoints flat pts_l )) (PreH8 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH9 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH10 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH11 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )),
  ((mk_point ((Znth (2 * high ) flat 0)) ((Znth ((2 * high ) + 1 ) flat 0))) = ((@Znth point) (high) (pts_l) (default_point)))
.

Definition partition_points_entail_wit_2_1 :=
(
forall (pts_l: (@list point)) (coords: Z) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (flat_cur: (@list Z)) (pts_cur: (@list point)) (i: Z) (j: Z) (pivot_y: Z) (pivot_x: Z) (retval: Z)  (PreH1 : (FlatPoints (point_swap_flat (flat_cur) ((i + 1 )) (j)) (point_swap_points (pts_cur) ((i + 1 )) (j)) )) (PreH2 : (PointPermutation pts_cur (point_swap_points (pts_cur) ((i + 1 )) (j)) )) (PreH3 : (retval <= 0)) (PreH4 : (PolarCmpResult (mk_point (gx) (gy)) (mk_point ((Znth (2 * j ) flat_cur 0)) ((Znth ((2 * j ) + 1 ) flat_cur 0))) (mk_point (pivot_x) (pivot_y)) retval )) (PreH5 : (j < high)) (PreH6 : (0 <= low)) (PreH7 : (low <= high)) (PreH8 : (high < n)) (PreH9 : (0 <= n)) (PreH10 : (n <= 50000)) (PreH11 : ((low - 1 ) <= i)) (PreH12 : (i < j)) (PreH13 : (j <= high)) (PreH14 : (((@Zlength point) (pts_l)) = n)) (PreH15 : (((@Zlength point) (pts_cur)) = n)) (PreH16 : ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur) (default_point)))) (PreH17 : (FlatPoints flat_cur pts_cur )) (PreH18 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (pts_cur)) )) (PreH19 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (pts_cur)) )) (PreH20 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (pts_cur)) )) (PreH21 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (pts_cur)) )) (PreH22 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH23 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH24 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH25 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH26 : (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point (pivot_x) (pivot_y)) i j )),
  (IntArray.full coords (2 * n ) (point_swap_flat (flat_cur) ((i + 1 )) (j)) )
|--
  EX (flat_cur_2: (@list Z))  (pts_cur_2: (@list point)) ,
  “ (0 <= low) ”
  &&  “ (low <= high) ”
  &&  “ (high < n) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ ((low - 1 ) <= (i + 1 )) ”
  &&  “ ((i + 1 ) < (j + 1 )) ”
  &&  “ ((j + 1 ) <= high) ”
  &&  “ (((@Zlength point) (pts_l)) = n) ”
  &&  “ (((@Zlength point) (pts_cur_2)) = n) ”
  &&  “ ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur_2) (default_point))) ”
  &&  “ (FlatPoints flat_cur_2 pts_cur_2 ) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (pts_cur_2)) ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (pts_cur_2)) ) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (pts_cur_2)) ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (pts_cur_2)) ) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur_2)))) ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur_2)))) ) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur_2)))) ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur_2)))) ) ”
  &&  “ (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur_2 low high (mk_point (pivot_x) (pivot_y)) (i + 1 ) (j + 1 ) ) ”
  &&  (IntArray.full coords (2 * n ) flat_cur_2 )
) \/
(
forall (pts_l: (@list point)) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (flat_cur: (@list Z)) (pts_cur: (@list point)) (i: Z) (j: Z) (pivot_y: Z) (pivot_x: Z) (retval: Z)  (PreH1 : (FlatPoints (point_swap_flat (flat_cur) ((i + 1 )) (j)) (point_swap_points (pts_cur) ((i + 1 )) (j)) )) (PreH2 : (PointPermutation pts_cur (point_swap_points (pts_cur) ((i + 1 )) (j)) )) (PreH3 : (retval <= 0)) (PreH4 : (PolarCmpResult (mk_point (gx) (gy)) (mk_point ((Znth (2 * j ) flat_cur 0)) ((Znth ((2 * j ) + 1 ) flat_cur 0))) (mk_point (pivot_x) (pivot_y)) retval )) (PreH5 : (j < high)) (PreH6 : (0 <= low)) (PreH7 : (low <= high)) (PreH8 : (high < n)) (PreH9 : (0 <= n)) (PreH10 : (n <= 50000)) (PreH11 : ((low - 1 ) <= i)) (PreH12 : (i < j)) (PreH13 : (j <= high)) (PreH14 : (((@Zlength point) (pts_l)) = n)) (PreH15 : (((@Zlength point) (pts_cur)) = n)) (PreH16 : ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur) (default_point)))) (PreH17 : (FlatPoints flat_cur pts_cur )) (PreH18 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (pts_cur)) )) (PreH19 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (pts_cur)) )) (PreH20 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (pts_cur)) )) (PreH21 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (pts_cur)) )) (PreH22 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH23 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH24 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH25 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH26 : (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point (pivot_x) (pivot_y)) i j )),
  TT && emp 
|--
  “ (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_l low high (mk_point (pivot_x) (pivot_y)) (i + 1 ) (j + 1 ) ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) ) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) ) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (pts_l)) ) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (pts_l)) ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (pts_l)) ) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (pts_l)) ) ”
  &&  “ (FlatPoints (point_swap_flat (flat_cur) ((i + 1 )) (j)) pts_l ) ”
  &&  “ ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_l) (default_point))) ”
  &&  emp
).

Definition partition_points_entail_wit_2_1_split_goal_1 :=
forall (pts_l: (@list point)) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (flat_cur: (@list Z)) (pts_cur: (@list point)) (i: Z) (j: Z) (pivot_y: Z) (pivot_x: Z) (retval: Z)  (PreH1 : (FlatPoints (point_swap_flat (flat_cur) ((i + 1 )) (j)) (point_swap_points (pts_cur) ((i + 1 )) (j)) )) (PreH2 : (PointPermutation pts_cur (point_swap_points (pts_cur) ((i + 1 )) (j)) )) (PreH3 : (retval <= 0)) (PreH4 : (PolarCmpResult (mk_point (gx) (gy)) (mk_point ((Znth (2 * j ) flat_cur 0)) ((Znth ((2 * j ) + 1 ) flat_cur 0))) (mk_point (pivot_x) (pivot_y)) retval )) (PreH5 : (j < high)) (PreH6 : (0 <= low)) (PreH7 : (low <= high)) (PreH8 : (high < n)) (PreH9 : (0 <= n)) (PreH10 : (n <= 50000)) (PreH11 : ((low - 1 ) <= i)) (PreH12 : (i < j)) (PreH13 : (j <= high)) (PreH14 : (((@Zlength point) (pts_l)) = n)) (PreH15 : (((@Zlength point) (pts_cur)) = n)) (PreH16 : ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur) (default_point)))) (PreH17 : (FlatPoints flat_cur pts_cur )) (PreH18 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (pts_cur)) )) (PreH19 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (pts_cur)) )) (PreH20 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (pts_cur)) )) (PreH21 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (pts_cur)) )) (PreH22 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH23 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH24 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH25 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH26 : (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point (pivot_x) (pivot_y)) i j )),
  (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_l low high (mk_point (pivot_x) (pivot_y)) (i + 1 ) (j + 1 ) )
.

Definition partition_points_entail_wit_2_1_split_goal_2 :=
forall (pts_l: (@list point)) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (flat_cur: (@list Z)) (pts_cur: (@list point)) (i: Z) (j: Z) (pivot_y: Z) (pivot_x: Z) (retval: Z)  (PreH1 : (FlatPoints (point_swap_flat (flat_cur) ((i + 1 )) (j)) (point_swap_points (pts_cur) ((i + 1 )) (j)) )) (PreH2 : (PointPermutation pts_cur (point_swap_points (pts_cur) ((i + 1 )) (j)) )) (PreH3 : (retval <= 0)) (PreH4 : (PolarCmpResult (mk_point (gx) (gy)) (mk_point ((Znth (2 * j ) flat_cur 0)) ((Znth ((2 * j ) + 1 ) flat_cur 0))) (mk_point (pivot_x) (pivot_y)) retval )) (PreH5 : (j < high)) (PreH6 : (0 <= low)) (PreH7 : (low <= high)) (PreH8 : (high < n)) (PreH9 : (0 <= n)) (PreH10 : (n <= 50000)) (PreH11 : ((low - 1 ) <= i)) (PreH12 : (i < j)) (PreH13 : (j <= high)) (PreH14 : (((@Zlength point) (pts_l)) = n)) (PreH15 : (((@Zlength point) (pts_cur)) = n)) (PreH16 : ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur) (default_point)))) (PreH17 : (FlatPoints flat_cur pts_cur )) (PreH18 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (pts_cur)) )) (PreH19 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (pts_cur)) )) (PreH20 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (pts_cur)) )) (PreH21 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (pts_cur)) )) (PreH22 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH23 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH24 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH25 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH26 : (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point (pivot_x) (pivot_y)) i j )),
  ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )
.

Definition partition_points_entail_wit_2_1_split_goal_3 :=
forall (pts_l: (@list point)) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (flat_cur: (@list Z)) (pts_cur: (@list point)) (i: Z) (j: Z) (pivot_y: Z) (pivot_x: Z) (retval: Z)  (PreH1 : (FlatPoints (point_swap_flat (flat_cur) ((i + 1 )) (j)) (point_swap_points (pts_cur) ((i + 1 )) (j)) )) (PreH2 : (PointPermutation pts_cur (point_swap_points (pts_cur) ((i + 1 )) (j)) )) (PreH3 : (retval <= 0)) (PreH4 : (PolarCmpResult (mk_point (gx) (gy)) (mk_point ((Znth (2 * j ) flat_cur 0)) ((Znth ((2 * j ) + 1 ) flat_cur 0))) (mk_point (pivot_x) (pivot_y)) retval )) (PreH5 : (j < high)) (PreH6 : (0 <= low)) (PreH7 : (low <= high)) (PreH8 : (high < n)) (PreH9 : (0 <= n)) (PreH10 : (n <= 50000)) (PreH11 : ((low - 1 ) <= i)) (PreH12 : (i < j)) (PreH13 : (j <= high)) (PreH14 : (((@Zlength point) (pts_l)) = n)) (PreH15 : (((@Zlength point) (pts_cur)) = n)) (PreH16 : ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur) (default_point)))) (PreH17 : (FlatPoints flat_cur pts_cur )) (PreH18 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (pts_cur)) )) (PreH19 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (pts_cur)) )) (PreH20 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (pts_cur)) )) (PreH21 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (pts_cur)) )) (PreH22 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH23 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH24 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH25 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH26 : (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point (pivot_x) (pivot_y)) i j )),
  ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )
.

Definition partition_points_entail_wit_2_1_split_goal_4 :=
forall (pts_l: (@list point)) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (flat_cur: (@list Z)) (pts_cur: (@list point)) (i: Z) (j: Z) (pivot_y: Z) (pivot_x: Z) (retval: Z)  (PreH1 : (FlatPoints (point_swap_flat (flat_cur) ((i + 1 )) (j)) (point_swap_points (pts_cur) ((i + 1 )) (j)) )) (PreH2 : (PointPermutation pts_cur (point_swap_points (pts_cur) ((i + 1 )) (j)) )) (PreH3 : (retval <= 0)) (PreH4 : (PolarCmpResult (mk_point (gx) (gy)) (mk_point ((Znth (2 * j ) flat_cur 0)) ((Znth ((2 * j ) + 1 ) flat_cur 0))) (mk_point (pivot_x) (pivot_y)) retval )) (PreH5 : (j < high)) (PreH6 : (0 <= low)) (PreH7 : (low <= high)) (PreH8 : (high < n)) (PreH9 : (0 <= n)) (PreH10 : (n <= 50000)) (PreH11 : ((low - 1 ) <= i)) (PreH12 : (i < j)) (PreH13 : (j <= high)) (PreH14 : (((@Zlength point) (pts_l)) = n)) (PreH15 : (((@Zlength point) (pts_cur)) = n)) (PreH16 : ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur) (default_point)))) (PreH17 : (FlatPoints flat_cur pts_cur )) (PreH18 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (pts_cur)) )) (PreH19 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (pts_cur)) )) (PreH20 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (pts_cur)) )) (PreH21 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (pts_cur)) )) (PreH22 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH23 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH24 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH25 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH26 : (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point (pivot_x) (pivot_y)) i j )),
  ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )
.

Definition partition_points_entail_wit_2_1_split_goal_5 :=
forall (pts_l: (@list point)) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (flat_cur: (@list Z)) (pts_cur: (@list point)) (i: Z) (j: Z) (pivot_y: Z) (pivot_x: Z) (retval: Z)  (PreH1 : (FlatPoints (point_swap_flat (flat_cur) ((i + 1 )) (j)) (point_swap_points (pts_cur) ((i + 1 )) (j)) )) (PreH2 : (PointPermutation pts_cur (point_swap_points (pts_cur) ((i + 1 )) (j)) )) (PreH3 : (retval <= 0)) (PreH4 : (PolarCmpResult (mk_point (gx) (gy)) (mk_point ((Znth (2 * j ) flat_cur 0)) ((Znth ((2 * j ) + 1 ) flat_cur 0))) (mk_point (pivot_x) (pivot_y)) retval )) (PreH5 : (j < high)) (PreH6 : (0 <= low)) (PreH7 : (low <= high)) (PreH8 : (high < n)) (PreH9 : (0 <= n)) (PreH10 : (n <= 50000)) (PreH11 : ((low - 1 ) <= i)) (PreH12 : (i < j)) (PreH13 : (j <= high)) (PreH14 : (((@Zlength point) (pts_l)) = n)) (PreH15 : (((@Zlength point) (pts_cur)) = n)) (PreH16 : ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur) (default_point)))) (PreH17 : (FlatPoints flat_cur pts_cur )) (PreH18 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (pts_cur)) )) (PreH19 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (pts_cur)) )) (PreH20 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (pts_cur)) )) (PreH21 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (pts_cur)) )) (PreH22 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH23 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH24 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH25 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH26 : (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point (pivot_x) (pivot_y)) i j )),
  ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )
.

Definition partition_points_entail_wit_2_1_split_goal_6 :=
forall (pts_l: (@list point)) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (flat_cur: (@list Z)) (pts_cur: (@list point)) (i: Z) (j: Z) (pivot_y: Z) (pivot_x: Z) (retval: Z)  (PreH1 : (FlatPoints (point_swap_flat (flat_cur) ((i + 1 )) (j)) (point_swap_points (pts_cur) ((i + 1 )) (j)) )) (PreH2 : (PointPermutation pts_cur (point_swap_points (pts_cur) ((i + 1 )) (j)) )) (PreH3 : (retval <= 0)) (PreH4 : (PolarCmpResult (mk_point (gx) (gy)) (mk_point ((Znth (2 * j ) flat_cur 0)) ((Znth ((2 * j ) + 1 ) flat_cur 0))) (mk_point (pivot_x) (pivot_y)) retval )) (PreH5 : (j < high)) (PreH6 : (0 <= low)) (PreH7 : (low <= high)) (PreH8 : (high < n)) (PreH9 : (0 <= n)) (PreH10 : (n <= 50000)) (PreH11 : ((low - 1 ) <= i)) (PreH12 : (i < j)) (PreH13 : (j <= high)) (PreH14 : (((@Zlength point) (pts_l)) = n)) (PreH15 : (((@Zlength point) (pts_cur)) = n)) (PreH16 : ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur) (default_point)))) (PreH17 : (FlatPoints flat_cur pts_cur )) (PreH18 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (pts_cur)) )) (PreH19 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (pts_cur)) )) (PreH20 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (pts_cur)) )) (PreH21 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (pts_cur)) )) (PreH22 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH23 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH24 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH25 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH26 : (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point (pivot_x) (pivot_y)) i j )),
  ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (pts_l)) )
.

Definition partition_points_entail_wit_2_1_split_goal_7 :=
forall (pts_l: (@list point)) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (flat_cur: (@list Z)) (pts_cur: (@list point)) (i: Z) (j: Z) (pivot_y: Z) (pivot_x: Z) (retval: Z)  (PreH1 : (FlatPoints (point_swap_flat (flat_cur) ((i + 1 )) (j)) (point_swap_points (pts_cur) ((i + 1 )) (j)) )) (PreH2 : (PointPermutation pts_cur (point_swap_points (pts_cur) ((i + 1 )) (j)) )) (PreH3 : (retval <= 0)) (PreH4 : (PolarCmpResult (mk_point (gx) (gy)) (mk_point ((Znth (2 * j ) flat_cur 0)) ((Znth ((2 * j ) + 1 ) flat_cur 0))) (mk_point (pivot_x) (pivot_y)) retval )) (PreH5 : (j < high)) (PreH6 : (0 <= low)) (PreH7 : (low <= high)) (PreH8 : (high < n)) (PreH9 : (0 <= n)) (PreH10 : (n <= 50000)) (PreH11 : ((low - 1 ) <= i)) (PreH12 : (i < j)) (PreH13 : (j <= high)) (PreH14 : (((@Zlength point) (pts_l)) = n)) (PreH15 : (((@Zlength point) (pts_cur)) = n)) (PreH16 : ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur) (default_point)))) (PreH17 : (FlatPoints flat_cur pts_cur )) (PreH18 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (pts_cur)) )) (PreH19 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (pts_cur)) )) (PreH20 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (pts_cur)) )) (PreH21 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (pts_cur)) )) (PreH22 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH23 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH24 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH25 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH26 : (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point (pivot_x) (pivot_y)) i j )),
  ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (pts_l)) )
.

Definition partition_points_entail_wit_2_1_split_goal_8 :=
forall (pts_l: (@list point)) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (flat_cur: (@list Z)) (pts_cur: (@list point)) (i: Z) (j: Z) (pivot_y: Z) (pivot_x: Z) (retval: Z)  (PreH1 : (FlatPoints (point_swap_flat (flat_cur) ((i + 1 )) (j)) (point_swap_points (pts_cur) ((i + 1 )) (j)) )) (PreH2 : (PointPermutation pts_cur (point_swap_points (pts_cur) ((i + 1 )) (j)) )) (PreH3 : (retval <= 0)) (PreH4 : (PolarCmpResult (mk_point (gx) (gy)) (mk_point ((Znth (2 * j ) flat_cur 0)) ((Znth ((2 * j ) + 1 ) flat_cur 0))) (mk_point (pivot_x) (pivot_y)) retval )) (PreH5 : (j < high)) (PreH6 : (0 <= low)) (PreH7 : (low <= high)) (PreH8 : (high < n)) (PreH9 : (0 <= n)) (PreH10 : (n <= 50000)) (PreH11 : ((low - 1 ) <= i)) (PreH12 : (i < j)) (PreH13 : (j <= high)) (PreH14 : (((@Zlength point) (pts_l)) = n)) (PreH15 : (((@Zlength point) (pts_cur)) = n)) (PreH16 : ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur) (default_point)))) (PreH17 : (FlatPoints flat_cur pts_cur )) (PreH18 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (pts_cur)) )) (PreH19 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (pts_cur)) )) (PreH20 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (pts_cur)) )) (PreH21 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (pts_cur)) )) (PreH22 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH23 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH24 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH25 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH26 : (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point (pivot_x) (pivot_y)) i j )),
  ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (pts_l)) )
.

Definition partition_points_entail_wit_2_1_split_goal_9 :=
forall (pts_l: (@list point)) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (flat_cur: (@list Z)) (pts_cur: (@list point)) (i: Z) (j: Z) (pivot_y: Z) (pivot_x: Z) (retval: Z)  (PreH1 : (FlatPoints (point_swap_flat (flat_cur) ((i + 1 )) (j)) (point_swap_points (pts_cur) ((i + 1 )) (j)) )) (PreH2 : (PointPermutation pts_cur (point_swap_points (pts_cur) ((i + 1 )) (j)) )) (PreH3 : (retval <= 0)) (PreH4 : (PolarCmpResult (mk_point (gx) (gy)) (mk_point ((Znth (2 * j ) flat_cur 0)) ((Znth ((2 * j ) + 1 ) flat_cur 0))) (mk_point (pivot_x) (pivot_y)) retval )) (PreH5 : (j < high)) (PreH6 : (0 <= low)) (PreH7 : (low <= high)) (PreH8 : (high < n)) (PreH9 : (0 <= n)) (PreH10 : (n <= 50000)) (PreH11 : ((low - 1 ) <= i)) (PreH12 : (i < j)) (PreH13 : (j <= high)) (PreH14 : (((@Zlength point) (pts_l)) = n)) (PreH15 : (((@Zlength point) (pts_cur)) = n)) (PreH16 : ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur) (default_point)))) (PreH17 : (FlatPoints flat_cur pts_cur )) (PreH18 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (pts_cur)) )) (PreH19 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (pts_cur)) )) (PreH20 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (pts_cur)) )) (PreH21 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (pts_cur)) )) (PreH22 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH23 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH24 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH25 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH26 : (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point (pivot_x) (pivot_y)) i j )),
  ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (pts_l)) )
.

Definition partition_points_entail_wit_2_1_split_goal_10 :=
forall (pts_l: (@list point)) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (flat_cur: (@list Z)) (pts_cur: (@list point)) (i: Z) (j: Z) (pivot_y: Z) (pivot_x: Z) (retval: Z)  (PreH1 : (FlatPoints (point_swap_flat (flat_cur) ((i + 1 )) (j)) (point_swap_points (pts_cur) ((i + 1 )) (j)) )) (PreH2 : (PointPermutation pts_cur (point_swap_points (pts_cur) ((i + 1 )) (j)) )) (PreH3 : (retval <= 0)) (PreH4 : (PolarCmpResult (mk_point (gx) (gy)) (mk_point ((Znth (2 * j ) flat_cur 0)) ((Znth ((2 * j ) + 1 ) flat_cur 0))) (mk_point (pivot_x) (pivot_y)) retval )) (PreH5 : (j < high)) (PreH6 : (0 <= low)) (PreH7 : (low <= high)) (PreH8 : (high < n)) (PreH9 : (0 <= n)) (PreH10 : (n <= 50000)) (PreH11 : ((low - 1 ) <= i)) (PreH12 : (i < j)) (PreH13 : (j <= high)) (PreH14 : (((@Zlength point) (pts_l)) = n)) (PreH15 : (((@Zlength point) (pts_cur)) = n)) (PreH16 : ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur) (default_point)))) (PreH17 : (FlatPoints flat_cur pts_cur )) (PreH18 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (pts_cur)) )) (PreH19 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (pts_cur)) )) (PreH20 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (pts_cur)) )) (PreH21 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (pts_cur)) )) (PreH22 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH23 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH24 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH25 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH26 : (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point (pivot_x) (pivot_y)) i j )),
  (FlatPoints (point_swap_flat (flat_cur) ((i + 1 )) (j)) pts_l )
.

Definition partition_points_entail_wit_2_1_split_goal_11 :=
forall (pts_l: (@list point)) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (flat_cur: (@list Z)) (pts_cur: (@list point)) (i: Z) (j: Z) (pivot_y: Z) (pivot_x: Z) (retval: Z)  (PreH1 : (FlatPoints (point_swap_flat (flat_cur) ((i + 1 )) (j)) (point_swap_points (pts_cur) ((i + 1 )) (j)) )) (PreH2 : (PointPermutation pts_cur (point_swap_points (pts_cur) ((i + 1 )) (j)) )) (PreH3 : (retval <= 0)) (PreH4 : (PolarCmpResult (mk_point (gx) (gy)) (mk_point ((Znth (2 * j ) flat_cur 0)) ((Znth ((2 * j ) + 1 ) flat_cur 0))) (mk_point (pivot_x) (pivot_y)) retval )) (PreH5 : (j < high)) (PreH6 : (0 <= low)) (PreH7 : (low <= high)) (PreH8 : (high < n)) (PreH9 : (0 <= n)) (PreH10 : (n <= 50000)) (PreH11 : ((low - 1 ) <= i)) (PreH12 : (i < j)) (PreH13 : (j <= high)) (PreH14 : (((@Zlength point) (pts_l)) = n)) (PreH15 : (((@Zlength point) (pts_cur)) = n)) (PreH16 : ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur) (default_point)))) (PreH17 : (FlatPoints flat_cur pts_cur )) (PreH18 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (pts_cur)) )) (PreH19 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (pts_cur)) )) (PreH20 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (pts_cur)) )) (PreH21 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (pts_cur)) )) (PreH22 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH23 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH24 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH25 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH26 : (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point (pivot_x) (pivot_y)) i j )),
  ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_l) (default_point)))
.

Definition partition_points_entail_wit_2_2 :=
(
forall (pts_l: (@list point)) (coords: Z) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (flat_cur: (@list Z)) (pts_cur: (@list point)) (i: Z) (j: Z) (pivot_y: Z) (pivot_x: Z) (retval: Z)  (PreH1 : (retval > 0)) (PreH2 : (PolarCmpResult (mk_point (gx) (gy)) (mk_point ((Znth (2 * j ) flat_cur 0)) ((Znth ((2 * j ) + 1 ) flat_cur 0))) (mk_point (pivot_x) (pivot_y)) retval )) (PreH3 : (j < high)) (PreH4 : (0 <= low)) (PreH5 : (low <= high)) (PreH6 : (high < n)) (PreH7 : (0 <= n)) (PreH8 : (n <= 50000)) (PreH9 : ((low - 1 ) <= i)) (PreH10 : (i < j)) (PreH11 : (j <= high)) (PreH12 : (((@Zlength point) (pts_l)) = n)) (PreH13 : (((@Zlength point) (pts_cur)) = n)) (PreH14 : ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur) (default_point)))) (PreH15 : (FlatPoints flat_cur pts_cur )) (PreH16 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (pts_cur)) )) (PreH17 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (pts_cur)) )) (PreH18 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (pts_cur)) )) (PreH19 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (pts_cur)) )) (PreH20 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH21 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH22 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH23 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH24 : (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point (pivot_x) (pivot_y)) i j )),
  (IntArray.full coords (2 * n ) flat_cur )
|--
  EX (flat_cur_2: (@list Z))  (pts_cur_2: (@list point)) ,
  “ (0 <= low) ”
  &&  “ (low <= high) ”
  &&  “ (high < n) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ ((low - 1 ) <= i) ”
  &&  “ (i < (j + 1 )) ”
  &&  “ ((j + 1 ) <= high) ”
  &&  “ (((@Zlength point) (pts_l)) = n) ”
  &&  “ (((@Zlength point) (pts_cur_2)) = n) ”
  &&  “ ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur_2) (default_point))) ”
  &&  “ (FlatPoints flat_cur_2 pts_cur_2 ) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (pts_cur_2)) ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (pts_cur_2)) ) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (pts_cur_2)) ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (pts_cur_2)) ) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur_2)))) ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur_2)))) ) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur_2)))) ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur_2)))) ) ”
  &&  “ (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur_2 low high (mk_point (pivot_x) (pivot_y)) i (j + 1 ) ) ”
  &&  (IntArray.full coords (2 * n ) flat_cur_2 )
) \/
(
forall (pts_l: (@list point)) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (flat_cur: (@list Z)) (pts_cur: (@list point)) (i: Z) (j: Z) (pivot_y: Z) (pivot_x: Z) (retval: Z)  (PreH1 : (retval > 0)) (PreH2 : (PolarCmpResult (mk_point (gx) (gy)) (mk_point ((Znth (2 * j ) flat_cur 0)) ((Znth ((2 * j ) + 1 ) flat_cur 0))) (mk_point (pivot_x) (pivot_y)) retval )) (PreH3 : (j < high)) (PreH4 : (0 <= low)) (PreH5 : (low <= high)) (PreH6 : (high < n)) (PreH7 : (0 <= n)) (PreH8 : (n <= 50000)) (PreH9 : ((low - 1 ) <= i)) (PreH10 : (i < j)) (PreH11 : (j <= high)) (PreH12 : (((@Zlength point) (pts_l)) = n)) (PreH13 : (((@Zlength point) (pts_cur)) = n)) (PreH14 : ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur) (default_point)))) (PreH15 : (FlatPoints flat_cur pts_cur )) (PreH16 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (pts_cur)) )) (PreH17 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (pts_cur)) )) (PreH18 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (pts_cur)) )) (PreH19 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (pts_cur)) )) (PreH20 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH21 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH22 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH23 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH24 : (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point (pivot_x) (pivot_y)) i j )),
  TT && emp 
|--
  “ (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_l low high (mk_point (pivot_x) (pivot_y)) i (j + 1 ) ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) ) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) ) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (pts_l)) ) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (pts_l)) ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (pts_l)) ) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (pts_l)) ) ”
  &&  “ (FlatPoints flat_cur pts_l ) ”
  &&  “ ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_l) (default_point))) ”
  &&  emp
).

Definition partition_points_entail_wit_2_2_split_goal_1 :=
forall (pts_l: (@list point)) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (flat_cur: (@list Z)) (pts_cur: (@list point)) (i: Z) (j: Z) (pivot_y: Z) (pivot_x: Z) (retval: Z)  (PreH1 : (retval > 0)) (PreH2 : (PolarCmpResult (mk_point (gx) (gy)) (mk_point ((Znth (2 * j ) flat_cur 0)) ((Znth ((2 * j ) + 1 ) flat_cur 0))) (mk_point (pivot_x) (pivot_y)) retval )) (PreH3 : (j < high)) (PreH4 : (0 <= low)) (PreH5 : (low <= high)) (PreH6 : (high < n)) (PreH7 : (0 <= n)) (PreH8 : (n <= 50000)) (PreH9 : ((low - 1 ) <= i)) (PreH10 : (i < j)) (PreH11 : (j <= high)) (PreH12 : (((@Zlength point) (pts_l)) = n)) (PreH13 : (((@Zlength point) (pts_cur)) = n)) (PreH14 : ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur) (default_point)))) (PreH15 : (FlatPoints flat_cur pts_cur )) (PreH16 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (pts_cur)) )) (PreH17 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (pts_cur)) )) (PreH18 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (pts_cur)) )) (PreH19 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (pts_cur)) )) (PreH20 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH21 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH22 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH23 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH24 : (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point (pivot_x) (pivot_y)) i j )),
  (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_l low high (mk_point (pivot_x) (pivot_y)) i (j + 1 ) )
.

Definition partition_points_entail_wit_2_2_split_goal_2 :=
forall (pts_l: (@list point)) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (flat_cur: (@list Z)) (pts_cur: (@list point)) (i: Z) (j: Z) (pivot_y: Z) (pivot_x: Z) (retval: Z)  (PreH1 : (retval > 0)) (PreH2 : (PolarCmpResult (mk_point (gx) (gy)) (mk_point ((Znth (2 * j ) flat_cur 0)) ((Znth ((2 * j ) + 1 ) flat_cur 0))) (mk_point (pivot_x) (pivot_y)) retval )) (PreH3 : (j < high)) (PreH4 : (0 <= low)) (PreH5 : (low <= high)) (PreH6 : (high < n)) (PreH7 : (0 <= n)) (PreH8 : (n <= 50000)) (PreH9 : ((low - 1 ) <= i)) (PreH10 : (i < j)) (PreH11 : (j <= high)) (PreH12 : (((@Zlength point) (pts_l)) = n)) (PreH13 : (((@Zlength point) (pts_cur)) = n)) (PreH14 : ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur) (default_point)))) (PreH15 : (FlatPoints flat_cur pts_cur )) (PreH16 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (pts_cur)) )) (PreH17 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (pts_cur)) )) (PreH18 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (pts_cur)) )) (PreH19 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (pts_cur)) )) (PreH20 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH21 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH22 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH23 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH24 : (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point (pivot_x) (pivot_y)) i j )),
  ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )
.

Definition partition_points_entail_wit_2_2_split_goal_3 :=
forall (pts_l: (@list point)) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (flat_cur: (@list Z)) (pts_cur: (@list point)) (i: Z) (j: Z) (pivot_y: Z) (pivot_x: Z) (retval: Z)  (PreH1 : (retval > 0)) (PreH2 : (PolarCmpResult (mk_point (gx) (gy)) (mk_point ((Znth (2 * j ) flat_cur 0)) ((Znth ((2 * j ) + 1 ) flat_cur 0))) (mk_point (pivot_x) (pivot_y)) retval )) (PreH3 : (j < high)) (PreH4 : (0 <= low)) (PreH5 : (low <= high)) (PreH6 : (high < n)) (PreH7 : (0 <= n)) (PreH8 : (n <= 50000)) (PreH9 : ((low - 1 ) <= i)) (PreH10 : (i < j)) (PreH11 : (j <= high)) (PreH12 : (((@Zlength point) (pts_l)) = n)) (PreH13 : (((@Zlength point) (pts_cur)) = n)) (PreH14 : ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur) (default_point)))) (PreH15 : (FlatPoints flat_cur pts_cur )) (PreH16 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (pts_cur)) )) (PreH17 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (pts_cur)) )) (PreH18 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (pts_cur)) )) (PreH19 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (pts_cur)) )) (PreH20 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH21 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH22 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH23 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH24 : (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point (pivot_x) (pivot_y)) i j )),
  ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )
.

Definition partition_points_entail_wit_2_2_split_goal_4 :=
forall (pts_l: (@list point)) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (flat_cur: (@list Z)) (pts_cur: (@list point)) (i: Z) (j: Z) (pivot_y: Z) (pivot_x: Z) (retval: Z)  (PreH1 : (retval > 0)) (PreH2 : (PolarCmpResult (mk_point (gx) (gy)) (mk_point ((Znth (2 * j ) flat_cur 0)) ((Znth ((2 * j ) + 1 ) flat_cur 0))) (mk_point (pivot_x) (pivot_y)) retval )) (PreH3 : (j < high)) (PreH4 : (0 <= low)) (PreH5 : (low <= high)) (PreH6 : (high < n)) (PreH7 : (0 <= n)) (PreH8 : (n <= 50000)) (PreH9 : ((low - 1 ) <= i)) (PreH10 : (i < j)) (PreH11 : (j <= high)) (PreH12 : (((@Zlength point) (pts_l)) = n)) (PreH13 : (((@Zlength point) (pts_cur)) = n)) (PreH14 : ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur) (default_point)))) (PreH15 : (FlatPoints flat_cur pts_cur )) (PreH16 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (pts_cur)) )) (PreH17 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (pts_cur)) )) (PreH18 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (pts_cur)) )) (PreH19 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (pts_cur)) )) (PreH20 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH21 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH22 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH23 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH24 : (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point (pivot_x) (pivot_y)) i j )),
  ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )
.

Definition partition_points_entail_wit_2_2_split_goal_5 :=
forall (pts_l: (@list point)) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (flat_cur: (@list Z)) (pts_cur: (@list point)) (i: Z) (j: Z) (pivot_y: Z) (pivot_x: Z) (retval: Z)  (PreH1 : (retval > 0)) (PreH2 : (PolarCmpResult (mk_point (gx) (gy)) (mk_point ((Znth (2 * j ) flat_cur 0)) ((Znth ((2 * j ) + 1 ) flat_cur 0))) (mk_point (pivot_x) (pivot_y)) retval )) (PreH3 : (j < high)) (PreH4 : (0 <= low)) (PreH5 : (low <= high)) (PreH6 : (high < n)) (PreH7 : (0 <= n)) (PreH8 : (n <= 50000)) (PreH9 : ((low - 1 ) <= i)) (PreH10 : (i < j)) (PreH11 : (j <= high)) (PreH12 : (((@Zlength point) (pts_l)) = n)) (PreH13 : (((@Zlength point) (pts_cur)) = n)) (PreH14 : ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur) (default_point)))) (PreH15 : (FlatPoints flat_cur pts_cur )) (PreH16 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (pts_cur)) )) (PreH17 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (pts_cur)) )) (PreH18 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (pts_cur)) )) (PreH19 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (pts_cur)) )) (PreH20 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH21 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH22 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH23 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH24 : (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point (pivot_x) (pivot_y)) i j )),
  ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )
.

Definition partition_points_entail_wit_2_2_split_goal_6 :=
forall (pts_l: (@list point)) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (flat_cur: (@list Z)) (pts_cur: (@list point)) (i: Z) (j: Z) (pivot_y: Z) (pivot_x: Z) (retval: Z)  (PreH1 : (retval > 0)) (PreH2 : (PolarCmpResult (mk_point (gx) (gy)) (mk_point ((Znth (2 * j ) flat_cur 0)) ((Znth ((2 * j ) + 1 ) flat_cur 0))) (mk_point (pivot_x) (pivot_y)) retval )) (PreH3 : (j < high)) (PreH4 : (0 <= low)) (PreH5 : (low <= high)) (PreH6 : (high < n)) (PreH7 : (0 <= n)) (PreH8 : (n <= 50000)) (PreH9 : ((low - 1 ) <= i)) (PreH10 : (i < j)) (PreH11 : (j <= high)) (PreH12 : (((@Zlength point) (pts_l)) = n)) (PreH13 : (((@Zlength point) (pts_cur)) = n)) (PreH14 : ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur) (default_point)))) (PreH15 : (FlatPoints flat_cur pts_cur )) (PreH16 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (pts_cur)) )) (PreH17 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (pts_cur)) )) (PreH18 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (pts_cur)) )) (PreH19 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (pts_cur)) )) (PreH20 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH21 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH22 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH23 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH24 : (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point (pivot_x) (pivot_y)) i j )),
  ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (pts_l)) )
.

Definition partition_points_entail_wit_2_2_split_goal_7 :=
forall (pts_l: (@list point)) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (flat_cur: (@list Z)) (pts_cur: (@list point)) (i: Z) (j: Z) (pivot_y: Z) (pivot_x: Z) (retval: Z)  (PreH1 : (retval > 0)) (PreH2 : (PolarCmpResult (mk_point (gx) (gy)) (mk_point ((Znth (2 * j ) flat_cur 0)) ((Znth ((2 * j ) + 1 ) flat_cur 0))) (mk_point (pivot_x) (pivot_y)) retval )) (PreH3 : (j < high)) (PreH4 : (0 <= low)) (PreH5 : (low <= high)) (PreH6 : (high < n)) (PreH7 : (0 <= n)) (PreH8 : (n <= 50000)) (PreH9 : ((low - 1 ) <= i)) (PreH10 : (i < j)) (PreH11 : (j <= high)) (PreH12 : (((@Zlength point) (pts_l)) = n)) (PreH13 : (((@Zlength point) (pts_cur)) = n)) (PreH14 : ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur) (default_point)))) (PreH15 : (FlatPoints flat_cur pts_cur )) (PreH16 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (pts_cur)) )) (PreH17 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (pts_cur)) )) (PreH18 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (pts_cur)) )) (PreH19 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (pts_cur)) )) (PreH20 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH21 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH22 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH23 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH24 : (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point (pivot_x) (pivot_y)) i j )),
  ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (pts_l)) )
.

Definition partition_points_entail_wit_2_2_split_goal_8 :=
forall (pts_l: (@list point)) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (flat_cur: (@list Z)) (pts_cur: (@list point)) (i: Z) (j: Z) (pivot_y: Z) (pivot_x: Z) (retval: Z)  (PreH1 : (retval > 0)) (PreH2 : (PolarCmpResult (mk_point (gx) (gy)) (mk_point ((Znth (2 * j ) flat_cur 0)) ((Znth ((2 * j ) + 1 ) flat_cur 0))) (mk_point (pivot_x) (pivot_y)) retval )) (PreH3 : (j < high)) (PreH4 : (0 <= low)) (PreH5 : (low <= high)) (PreH6 : (high < n)) (PreH7 : (0 <= n)) (PreH8 : (n <= 50000)) (PreH9 : ((low - 1 ) <= i)) (PreH10 : (i < j)) (PreH11 : (j <= high)) (PreH12 : (((@Zlength point) (pts_l)) = n)) (PreH13 : (((@Zlength point) (pts_cur)) = n)) (PreH14 : ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur) (default_point)))) (PreH15 : (FlatPoints flat_cur pts_cur )) (PreH16 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (pts_cur)) )) (PreH17 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (pts_cur)) )) (PreH18 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (pts_cur)) )) (PreH19 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (pts_cur)) )) (PreH20 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH21 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH22 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH23 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH24 : (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point (pivot_x) (pivot_y)) i j )),
  ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (pts_l)) )
.

Definition partition_points_entail_wit_2_2_split_goal_9 :=
forall (pts_l: (@list point)) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (flat_cur: (@list Z)) (pts_cur: (@list point)) (i: Z) (j: Z) (pivot_y: Z) (pivot_x: Z) (retval: Z)  (PreH1 : (retval > 0)) (PreH2 : (PolarCmpResult (mk_point (gx) (gy)) (mk_point ((Znth (2 * j ) flat_cur 0)) ((Znth ((2 * j ) + 1 ) flat_cur 0))) (mk_point (pivot_x) (pivot_y)) retval )) (PreH3 : (j < high)) (PreH4 : (0 <= low)) (PreH5 : (low <= high)) (PreH6 : (high < n)) (PreH7 : (0 <= n)) (PreH8 : (n <= 50000)) (PreH9 : ((low - 1 ) <= i)) (PreH10 : (i < j)) (PreH11 : (j <= high)) (PreH12 : (((@Zlength point) (pts_l)) = n)) (PreH13 : (((@Zlength point) (pts_cur)) = n)) (PreH14 : ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur) (default_point)))) (PreH15 : (FlatPoints flat_cur pts_cur )) (PreH16 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (pts_cur)) )) (PreH17 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (pts_cur)) )) (PreH18 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (pts_cur)) )) (PreH19 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (pts_cur)) )) (PreH20 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH21 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH22 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH23 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH24 : (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point (pivot_x) (pivot_y)) i j )),
  ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (pts_l)) )
.

Definition partition_points_entail_wit_2_2_split_goal_10 :=
forall (pts_l: (@list point)) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (flat_cur: (@list Z)) (pts_cur: (@list point)) (i: Z) (j: Z) (pivot_y: Z) (pivot_x: Z) (retval: Z)  (PreH1 : (retval > 0)) (PreH2 : (PolarCmpResult (mk_point (gx) (gy)) (mk_point ((Znth (2 * j ) flat_cur 0)) ((Znth ((2 * j ) + 1 ) flat_cur 0))) (mk_point (pivot_x) (pivot_y)) retval )) (PreH3 : (j < high)) (PreH4 : (0 <= low)) (PreH5 : (low <= high)) (PreH6 : (high < n)) (PreH7 : (0 <= n)) (PreH8 : (n <= 50000)) (PreH9 : ((low - 1 ) <= i)) (PreH10 : (i < j)) (PreH11 : (j <= high)) (PreH12 : (((@Zlength point) (pts_l)) = n)) (PreH13 : (((@Zlength point) (pts_cur)) = n)) (PreH14 : ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur) (default_point)))) (PreH15 : (FlatPoints flat_cur pts_cur )) (PreH16 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (pts_cur)) )) (PreH17 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (pts_cur)) )) (PreH18 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (pts_cur)) )) (PreH19 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (pts_cur)) )) (PreH20 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH21 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH22 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH23 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH24 : (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point (pivot_x) (pivot_y)) i j )),
  (FlatPoints flat_cur pts_l )
.

Definition partition_points_entail_wit_2_2_split_goal_11 :=
forall (pts_l: (@list point)) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (flat_cur: (@list Z)) (pts_cur: (@list point)) (i: Z) (j: Z) (pivot_y: Z) (pivot_x: Z) (retval: Z)  (PreH1 : (retval > 0)) (PreH2 : (PolarCmpResult (mk_point (gx) (gy)) (mk_point ((Znth (2 * j ) flat_cur 0)) ((Znth ((2 * j ) + 1 ) flat_cur 0))) (mk_point (pivot_x) (pivot_y)) retval )) (PreH3 : (j < high)) (PreH4 : (0 <= low)) (PreH5 : (low <= high)) (PreH6 : (high < n)) (PreH7 : (0 <= n)) (PreH8 : (n <= 50000)) (PreH9 : ((low - 1 ) <= i)) (PreH10 : (i < j)) (PreH11 : (j <= high)) (PreH12 : (((@Zlength point) (pts_l)) = n)) (PreH13 : (((@Zlength point) (pts_cur)) = n)) (PreH14 : ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur) (default_point)))) (PreH15 : (FlatPoints flat_cur pts_cur )) (PreH16 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (pts_cur)) )) (PreH17 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (pts_cur)) )) (PreH18 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (pts_cur)) )) (PreH19 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (pts_cur)) )) (PreH20 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH21 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH22 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH23 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH24 : (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point (pivot_x) (pivot_y)) i j )),
  ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_l) (default_point)))
.

Definition partition_points_return_wit_1 :=
(
forall (pts_l: (@list point)) (coords: Z) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (flat_cur: (@list Z)) (pts_cur: (@list point)) (i: Z) (j: Z) (pivot_y: Z) (pivot_x: Z)  (PreH1 : (FlatPoints (point_swap_flat (flat_cur) ((i + 1 )) (high)) (point_swap_points (pts_cur) ((i + 1 )) (high)) )) (PreH2 : (PointPermutation pts_cur (point_swap_points (pts_cur) ((i + 1 )) (high)) )) (PreH3 : (j >= high)) (PreH4 : (0 <= low)) (PreH5 : (low <= high)) (PreH6 : (high < n)) (PreH7 : (0 <= n)) (PreH8 : (n <= 50000)) (PreH9 : ((low - 1 ) <= i)) (PreH10 : (i < j)) (PreH11 : (j <= high)) (PreH12 : (((@Zlength point) (pts_l)) = n)) (PreH13 : (((@Zlength point) (pts_cur)) = n)) (PreH14 : ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur) (default_point)))) (PreH15 : (FlatPoints flat_cur pts_cur )) (PreH16 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (pts_cur)) )) (PreH17 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (pts_cur)) )) (PreH18 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (pts_cur)) )) (PreH19 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (pts_cur)) )) (PreH20 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH21 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH22 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH23 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH24 : (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point (pivot_x) (pivot_y)) i j )),
  (IntArray.full coords (2 * n ) (point_swap_flat (flat_cur) ((i + 1 )) (high)) )
|--
  EX (flat_out: (@list Z))  (pts_out: (@list point)) ,
  “ (low <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= high) ”
  &&  “ (FlatPoints flat_out pts_out ) ”
  &&  “ (PointPermutation pts_l pts_out ) ”
  &&  “ (PointSameOutsideRange pts_l pts_out low high ) ”
  &&  “ (PointPartitionedAt (mk_point (gx) (gy)) pts_out low high (i + 1 ) ) ”
  &&  (IntArray.full coords (2 * n ) flat_out )
) \/
(
forall (pts_l: (@list point)) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (flat_cur: (@list Z)) (pts_cur: (@list point)) (i: Z) (j: Z) (pivot_y: Z) (pivot_x: Z)  (PreH1 : (FlatPoints (point_swap_flat (flat_cur) ((i + 1 )) (high)) (point_swap_points (pts_cur) ((i + 1 )) (high)) )) (PreH2 : (PointPermutation pts_cur (point_swap_points (pts_cur) ((i + 1 )) (high)) )) (PreH3 : (j >= high)) (PreH4 : (0 <= low)) (PreH5 : (low <= high)) (PreH6 : (high < n)) (PreH7 : (0 <= n)) (PreH8 : (n <= 50000)) (PreH9 : ((low - 1 ) <= i)) (PreH10 : (i < j)) (PreH11 : (j <= high)) (PreH12 : (((@Zlength point) (pts_l)) = n)) (PreH13 : (((@Zlength point) (pts_cur)) = n)) (PreH14 : ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur) (default_point)))) (PreH15 : (FlatPoints flat_cur pts_cur )) (PreH16 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (pts_cur)) )) (PreH17 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (pts_cur)) )) (PreH18 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (pts_cur)) )) (PreH19 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (pts_cur)) )) (PreH20 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH21 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH22 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH23 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH24 : (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point (pivot_x) (pivot_y)) i j )),
  TT && emp 
|--
  EX (pts_out: (@list point)) ,
  “ (low <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= high) ”
  &&  “ (FlatPoints (point_swap_flat (flat_cur) ((i + 1 )) (high)) pts_out ) ”
  &&  “ (PointPermutation pts_l pts_out ) ”
  &&  “ (PointSameOutsideRange pts_l pts_out low high ) ”
  &&  “ (PointPartitionedAt (mk_point (gx) (gy)) pts_out low high (i + 1 ) ) ”
  &&  emp
).

Definition partition_points_partial_solve_wit_1 :=
forall (flat: (@list Z)) (pts_l: (@list point)) (coords: Z) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z)  (PreH1 : (0 <= low)) (PreH2 : (low <= high)) (PreH3 : (high < n)) (PreH4 : (0 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (((@Zlength point) (pts_l)) = n)) (PreH7 : (FlatPoints flat pts_l )) (PreH8 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH9 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH10 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH11 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )),
  (IntArray.full coords (2 * n ) flat )
|--
  “ (0 <= low) ”
  &&  “ (low <= high) ”
  &&  “ (high < n) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (((@Zlength point) (pts_l)) = n) ”
  &&  “ (FlatPoints flat pts_l ) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) ) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) ) ”
  &&  (((coords + ((2 * high ) * sizeof(INT)))) # Int  |-> (Znth (2 * high ) flat 0))
  **  (IntArray.missing_i coords (2 * high ) 0 (2 * n ) flat )
.

Definition partition_points_partial_solve_wit_2 :=
forall (flat: (@list Z)) (pts_l: (@list point)) (coords: Z) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z)  (PreH1 : (0 <= low)) (PreH2 : (low <= high)) (PreH3 : (high < n)) (PreH4 : (0 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (((@Zlength point) (pts_l)) = n)) (PreH7 : (FlatPoints flat pts_l )) (PreH8 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH9 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH10 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH11 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )),
  (IntArray.full coords (2 * n ) flat )
|--
  “ (0 <= low) ”
  &&  “ (low <= high) ”
  &&  “ (high < n) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (((@Zlength point) (pts_l)) = n) ”
  &&  “ (FlatPoints flat pts_l ) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) ) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) ) ”
  &&  (((coords + (((2 * high ) + 1 ) * sizeof(INT)))) # Int  |-> (Znth ((2 * high ) + 1 ) flat 0))
  **  (IntArray.missing_i coords ((2 * high ) + 1 ) 0 (2 * n ) flat )
.

Definition partition_points_partial_solve_wit_3 :=
forall (pts_l: (@list point)) (coords: Z) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (flat_cur: (@list Z)) (pts_cur: (@list point)) (i: Z) (j: Z) (pivot_y: Z) (pivot_x: Z)  (PreH1 : (j < high)) (PreH2 : (0 <= low)) (PreH3 : (low <= high)) (PreH4 : (high < n)) (PreH5 : (0 <= n)) (PreH6 : (n <= 50000)) (PreH7 : ((low - 1 ) <= i)) (PreH8 : (i < j)) (PreH9 : (j <= high)) (PreH10 : (((@Zlength point) (pts_l)) = n)) (PreH11 : (((@Zlength point) (pts_cur)) = n)) (PreH12 : ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur) (default_point)))) (PreH13 : (FlatPoints flat_cur pts_cur )) (PreH14 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (pts_cur)) )) (PreH15 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (pts_cur)) )) (PreH16 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (pts_cur)) )) (PreH17 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (pts_cur)) )) (PreH18 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH19 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH20 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH21 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH22 : (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point (pivot_x) (pivot_y)) i j )),
  (IntArray.full coords (2 * n ) flat_cur )
|--
  “ (j < high) ”
  &&  “ (0 <= low) ”
  &&  “ (low <= high) ”
  &&  “ (high < n) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ ((low - 1 ) <= i) ”
  &&  “ (i < j) ”
  &&  “ (j <= high) ”
  &&  “ (((@Zlength point) (pts_l)) = n) ”
  &&  “ (((@Zlength point) (pts_cur)) = n) ”
  &&  “ ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur) (default_point))) ”
  &&  “ (FlatPoints flat_cur pts_cur ) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (pts_cur)) ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (pts_cur)) ) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (pts_cur)) ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (pts_cur)) ) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) ) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) ) ”
  &&  “ (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point (pivot_x) (pivot_y)) i j ) ”
  &&  (((coords + ((2 * j ) * sizeof(INT)))) # Int  |-> (Znth (2 * j ) flat_cur 0))
  **  (IntArray.missing_i coords (2 * j ) 0 (2 * n ) flat_cur )
.

Definition partition_points_partial_solve_wit_4 :=
forall (pts_l: (@list point)) (coords: Z) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (flat_cur: (@list Z)) (pts_cur: (@list point)) (i: Z) (j: Z) (pivot_y: Z) (pivot_x: Z)  (PreH1 : (j < high)) (PreH2 : (0 <= low)) (PreH3 : (low <= high)) (PreH4 : (high < n)) (PreH5 : (0 <= n)) (PreH6 : (n <= 50000)) (PreH7 : ((low - 1 ) <= i)) (PreH8 : (i < j)) (PreH9 : (j <= high)) (PreH10 : (((@Zlength point) (pts_l)) = n)) (PreH11 : (((@Zlength point) (pts_cur)) = n)) (PreH12 : ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur) (default_point)))) (PreH13 : (FlatPoints flat_cur pts_cur )) (PreH14 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (pts_cur)) )) (PreH15 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (pts_cur)) )) (PreH16 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (pts_cur)) )) (PreH17 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (pts_cur)) )) (PreH18 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH19 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH20 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH21 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH22 : (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point (pivot_x) (pivot_y)) i j )),
  (IntArray.full coords (2 * n ) flat_cur )
|--
  “ (j < high) ”
  &&  “ (0 <= low) ”
  &&  “ (low <= high) ”
  &&  “ (high < n) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ ((low - 1 ) <= i) ”
  &&  “ (i < j) ”
  &&  “ (j <= high) ”
  &&  “ (((@Zlength point) (pts_l)) = n) ”
  &&  “ (((@Zlength point) (pts_cur)) = n) ”
  &&  “ ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur) (default_point))) ”
  &&  “ (FlatPoints flat_cur pts_cur ) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (pts_cur)) ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (pts_cur)) ) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (pts_cur)) ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (pts_cur)) ) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) ) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) ) ”
  &&  “ (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point (pivot_x) (pivot_y)) i j ) ”
  &&  (((coords + (((2 * j ) + 1 ) * sizeof(INT)))) # Int  |-> (Znth ((2 * j ) + 1 ) flat_cur 0))
  **  (IntArray.missing_i coords ((2 * j ) + 1 ) 0 (2 * n ) flat_cur )
.

Definition partition_points_partial_solve_wit_5_pure :=
(
forall (pts_l: (@list point)) (coords: Z) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (flat_cur: (@list Z)) (pts_cur: (@list point)) (i: Z) (j: Z) (pivot_y: Z) (pivot_x: Z)  (PreH1 : (j < high)) (PreH2 : (0 <= low)) (PreH3 : (low <= high)) (PreH4 : (high < n)) (PreH5 : (0 <= n)) (PreH6 : (n <= 50000)) (PreH7 : ((low - 1 ) <= i)) (PreH8 : (i < j)) (PreH9 : (j <= high)) (PreH10 : (((@Zlength point) (pts_l)) = n)) (PreH11 : (((@Zlength point) (pts_cur)) = n)) (PreH12 : ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur) (default_point)))) (PreH13 : (FlatPoints flat_cur pts_cur )) (PreH14 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (pts_cur)) )) (PreH15 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (pts_cur)) )) (PreH16 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (pts_cur)) )) (PreH17 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (pts_cur)) )) (PreH18 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH19 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH20 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH21 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH22 : (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point (pivot_x) (pivot_y)) i j )),
  ((( &( "c" ) )) # Int  |->_)
  **  (IntArray.full coords (2 * n ) flat_cur )
  **  ((( &( "ay" ) )) # Int  |-> (Znth ((2 * j ) + 1 ) flat_cur 0))
  **  ((( &( "ax" ) )) # Int  |-> (Znth (2 * j ) flat_cur 0))
  **  ((( &( "coords" ) )) # Ptr  |-> coords)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "pivot_y" ) )) # Int  |-> pivot_y)
  **  ((( &( "pivot_x" ) )) # Int  |-> pivot_x)
|--
  “ (pivot_y <= 10000) ”
  &&  “ ((-10000) <= pivot_y) ”
  &&  “ (pivot_x <= 10000) ”
  &&  “ ((-10000) <= pivot_x) ”
  &&  “ ((Znth ((2 * j ) + 1 ) flat_cur 0) <= 10000) ”
  &&  “ ((-10000) <= (Znth ((2 * j ) + 1 ) flat_cur 0)) ”
  &&  “ ((Znth (2 * j ) flat_cur 0) <= 10000) ”
  &&  “ ((-10000) <= (Znth (2 * j ) flat_cur 0)) ”
  &&  “ (gy <= 10000) ”
  &&  “ ((-10000) <= gy) ”
  &&  “ (gx <= 10000) ”
  &&  “ ((-10000) <= gx) ”
) \/
(
forall (pts_l: (@list point)) (coords: Z) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (flat_cur: (@list Z)) (pts_cur: (@list point)) (i: Z) (j: Z) (pivot_y: Z) (pivot_x: Z)  (PreH1 : (pivot_x <= INT_MAX)) (PreH2 : (pivot_y <= INT_MAX)) (PreH3 : (j <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : (gy <= INT_MAX)) (PreH6 : (gx <= INT_MAX)) (PreH7 : (high <= INT_MAX)) (PreH8 : (low <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : ((Znth (2 * j ) flat_cur 0) <= INT_MAX)) (PreH11 : ((Znth ((2 * j ) + 1 ) flat_cur 0) <= INT_MAX)) (PreH12 : (pivot_x >= INT_MIN)) (PreH13 : (pivot_y >= INT_MIN)) (PreH14 : (j >= INT_MIN)) (PreH15 : (i >= INT_MIN)) (PreH16 : (gy >= INT_MIN)) (PreH17 : (gx >= INT_MIN)) (PreH18 : (high >= INT_MIN)) (PreH19 : (low >= INT_MIN)) (PreH20 : (n >= INT_MIN)) (PreH21 : ((Znth (2 * j ) flat_cur 0) >= INT_MIN)) (PreH22 : ((Znth ((2 * j ) + 1 ) flat_cur 0) >= INT_MIN)) (PreH23 : (j < high)) (PreH24 : (0 <= low)) (PreH25 : (low <= high)) (PreH26 : (high < n)) (PreH27 : (0 <= n)) (PreH28 : (n <= 50000)) (PreH29 : ((low - 1 ) <= i)) (PreH30 : (i < j)) (PreH31 : (j <= high)) (PreH32 : (((@Zlength point) (pts_l)) = n)) (PreH33 : (((@Zlength point) (pts_cur)) = n)) (PreH34 : ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur) (default_point)))) (PreH35 : (FlatPoints flat_cur pts_cur )) (PreH36 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (pts_cur)) )) (PreH37 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (pts_cur)) )) (PreH38 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (pts_cur)) )) (PreH39 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (pts_cur)) )) (PreH40 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH41 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH42 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH43 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH44 : (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point (pivot_x) (pivot_y)) i j )),
  ((( &( "c" ) )) # Int  |->_)
  **  (IntArray.full coords (2 * n ) flat_cur )
  **  ((( &( "ay" ) )) # Int  |-> (Znth ((2 * j ) + 1 ) flat_cur 0))
  **  ((( &( "ax" ) )) # Int  |-> (Znth (2 * j ) flat_cur 0))
  **  ((( &( "coords" ) )) # Ptr  |-> coords)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "pivot_y" ) )) # Int  |-> pivot_y)
  **  ((( &( "pivot_x" ) )) # Int  |-> pivot_x)
|--
  “ ((-10000) <= gx) ”
  &&  “ (gx <= 10000) ”
  &&  “ ((-10000) <= gy) ”
  &&  “ (gy <= 10000) ”
  &&  “ ((-10000) <= (Znth (2 * j ) flat_cur 0)) ”
  &&  “ ((Znth (2 * j ) flat_cur 0) <= 10000) ”
  &&  “ ((-10000) <= (Znth ((2 * j ) + 1 ) flat_cur 0)) ”
  &&  “ ((Znth ((2 * j ) + 1 ) flat_cur 0) <= 10000) ”
  &&  “ ((-10000) <= pivot_x) ”
  &&  “ (pivot_x <= 10000) ”
  &&  “ ((-10000) <= pivot_y) ”
  &&  “ (pivot_y <= 10000) ”
).

Definition partition_points_partial_solve_wit_5_pure_split_goal_1 :=
forall (pts_l: (@list point)) (coords: Z) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (flat_cur: (@list Z)) (pts_cur: (@list point)) (i: Z) (j: Z) (pivot_y: Z) (pivot_x: Z)  (PreH1 : (pivot_x <= INT_MAX)) (PreH2 : (pivot_y <= INT_MAX)) (PreH3 : (j <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : (gy <= INT_MAX)) (PreH6 : (gx <= INT_MAX)) (PreH7 : (high <= INT_MAX)) (PreH8 : (low <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : ((Znth (2 * j ) flat_cur 0) <= INT_MAX)) (PreH11 : ((Znth ((2 * j ) + 1 ) flat_cur 0) <= INT_MAX)) (PreH12 : (pivot_x >= INT_MIN)) (PreH13 : (pivot_y >= INT_MIN)) (PreH14 : (j >= INT_MIN)) (PreH15 : (i >= INT_MIN)) (PreH16 : (gy >= INT_MIN)) (PreH17 : (gx >= INT_MIN)) (PreH18 : (high >= INT_MIN)) (PreH19 : (low >= INT_MIN)) (PreH20 : (n >= INT_MIN)) (PreH21 : ((Znth (2 * j ) flat_cur 0) >= INT_MIN)) (PreH22 : ((Znth ((2 * j ) + 1 ) flat_cur 0) >= INT_MIN)) (PreH23 : (j < high)) (PreH24 : (0 <= low)) (PreH25 : (low <= high)) (PreH26 : (high < n)) (PreH27 : (0 <= n)) (PreH28 : (n <= 50000)) (PreH29 : ((low - 1 ) <= i)) (PreH30 : (i < j)) (PreH31 : (j <= high)) (PreH32 : (((@Zlength point) (pts_l)) = n)) (PreH33 : (((@Zlength point) (pts_cur)) = n)) (PreH34 : ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur) (default_point)))) (PreH35 : (FlatPoints flat_cur pts_cur )) (PreH36 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (pts_cur)) )) (PreH37 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (pts_cur)) )) (PreH38 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (pts_cur)) )) (PreH39 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (pts_cur)) )) (PreH40 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH41 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH42 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH43 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH44 : (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point (pivot_x) (pivot_y)) i j )),
  ((( &( "c" ) )) # Int  |->_)
  **  (IntArray.full coords (2 * n ) flat_cur )
  **  ((( &( "ay" ) )) # Int  |-> (Znth ((2 * j ) + 1 ) flat_cur 0))
  **  ((( &( "ax" ) )) # Int  |-> (Znth (2 * j ) flat_cur 0))
  **  ((( &( "coords" ) )) # Ptr  |-> coords)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "pivot_y" ) )) # Int  |-> pivot_y)
  **  ((( &( "pivot_x" ) )) # Int  |-> pivot_x)
|--
  “ ((-10000) <= gx) ”
.

Definition partition_points_partial_solve_wit_5_pure_split_goal_2 :=
forall (pts_l: (@list point)) (coords: Z) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (flat_cur: (@list Z)) (pts_cur: (@list point)) (i: Z) (j: Z) (pivot_y: Z) (pivot_x: Z)  (PreH1 : (pivot_x <= INT_MAX)) (PreH2 : (pivot_y <= INT_MAX)) (PreH3 : (j <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : (gy <= INT_MAX)) (PreH6 : (gx <= INT_MAX)) (PreH7 : (high <= INT_MAX)) (PreH8 : (low <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : ((Znth (2 * j ) flat_cur 0) <= INT_MAX)) (PreH11 : ((Znth ((2 * j ) + 1 ) flat_cur 0) <= INT_MAX)) (PreH12 : (pivot_x >= INT_MIN)) (PreH13 : (pivot_y >= INT_MIN)) (PreH14 : (j >= INT_MIN)) (PreH15 : (i >= INT_MIN)) (PreH16 : (gy >= INT_MIN)) (PreH17 : (gx >= INT_MIN)) (PreH18 : (high >= INT_MIN)) (PreH19 : (low >= INT_MIN)) (PreH20 : (n >= INT_MIN)) (PreH21 : ((Znth (2 * j ) flat_cur 0) >= INT_MIN)) (PreH22 : ((Znth ((2 * j ) + 1 ) flat_cur 0) >= INT_MIN)) (PreH23 : (j < high)) (PreH24 : (0 <= low)) (PreH25 : (low <= high)) (PreH26 : (high < n)) (PreH27 : (0 <= n)) (PreH28 : (n <= 50000)) (PreH29 : ((low - 1 ) <= i)) (PreH30 : (i < j)) (PreH31 : (j <= high)) (PreH32 : (((@Zlength point) (pts_l)) = n)) (PreH33 : (((@Zlength point) (pts_cur)) = n)) (PreH34 : ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur) (default_point)))) (PreH35 : (FlatPoints flat_cur pts_cur )) (PreH36 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (pts_cur)) )) (PreH37 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (pts_cur)) )) (PreH38 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (pts_cur)) )) (PreH39 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (pts_cur)) )) (PreH40 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH41 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH42 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH43 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH44 : (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point (pivot_x) (pivot_y)) i j )),
  ((( &( "c" ) )) # Int  |->_)
  **  (IntArray.full coords (2 * n ) flat_cur )
  **  ((( &( "ay" ) )) # Int  |-> (Znth ((2 * j ) + 1 ) flat_cur 0))
  **  ((( &( "ax" ) )) # Int  |-> (Znth (2 * j ) flat_cur 0))
  **  ((( &( "coords" ) )) # Ptr  |-> coords)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "pivot_y" ) )) # Int  |-> pivot_y)
  **  ((( &( "pivot_x" ) )) # Int  |-> pivot_x)
|--
  “ (gx <= 10000) ”
.

Definition partition_points_partial_solve_wit_5_pure_split_goal_3 :=
forall (pts_l: (@list point)) (coords: Z) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (flat_cur: (@list Z)) (pts_cur: (@list point)) (i: Z) (j: Z) (pivot_y: Z) (pivot_x: Z)  (PreH1 : (pivot_x <= INT_MAX)) (PreH2 : (pivot_y <= INT_MAX)) (PreH3 : (j <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : (gy <= INT_MAX)) (PreH6 : (gx <= INT_MAX)) (PreH7 : (high <= INT_MAX)) (PreH8 : (low <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : ((Znth (2 * j ) flat_cur 0) <= INT_MAX)) (PreH11 : ((Znth ((2 * j ) + 1 ) flat_cur 0) <= INT_MAX)) (PreH12 : (pivot_x >= INT_MIN)) (PreH13 : (pivot_y >= INT_MIN)) (PreH14 : (j >= INT_MIN)) (PreH15 : (i >= INT_MIN)) (PreH16 : (gy >= INT_MIN)) (PreH17 : (gx >= INT_MIN)) (PreH18 : (high >= INT_MIN)) (PreH19 : (low >= INT_MIN)) (PreH20 : (n >= INT_MIN)) (PreH21 : ((Znth (2 * j ) flat_cur 0) >= INT_MIN)) (PreH22 : ((Znth ((2 * j ) + 1 ) flat_cur 0) >= INT_MIN)) (PreH23 : (j < high)) (PreH24 : (0 <= low)) (PreH25 : (low <= high)) (PreH26 : (high < n)) (PreH27 : (0 <= n)) (PreH28 : (n <= 50000)) (PreH29 : ((low - 1 ) <= i)) (PreH30 : (i < j)) (PreH31 : (j <= high)) (PreH32 : (((@Zlength point) (pts_l)) = n)) (PreH33 : (((@Zlength point) (pts_cur)) = n)) (PreH34 : ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur) (default_point)))) (PreH35 : (FlatPoints flat_cur pts_cur )) (PreH36 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (pts_cur)) )) (PreH37 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (pts_cur)) )) (PreH38 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (pts_cur)) )) (PreH39 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (pts_cur)) )) (PreH40 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH41 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH42 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH43 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH44 : (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point (pivot_x) (pivot_y)) i j )),
  ((( &( "c" ) )) # Int  |->_)
  **  (IntArray.full coords (2 * n ) flat_cur )
  **  ((( &( "ay" ) )) # Int  |-> (Znth ((2 * j ) + 1 ) flat_cur 0))
  **  ((( &( "ax" ) )) # Int  |-> (Znth (2 * j ) flat_cur 0))
  **  ((( &( "coords" ) )) # Ptr  |-> coords)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "pivot_y" ) )) # Int  |-> pivot_y)
  **  ((( &( "pivot_x" ) )) # Int  |-> pivot_x)
|--
  “ ((-10000) <= gy) ”
.

Definition partition_points_partial_solve_wit_5_pure_split_goal_4 :=
forall (pts_l: (@list point)) (coords: Z) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (flat_cur: (@list Z)) (pts_cur: (@list point)) (i: Z) (j: Z) (pivot_y: Z) (pivot_x: Z)  (PreH1 : (pivot_x <= INT_MAX)) (PreH2 : (pivot_y <= INT_MAX)) (PreH3 : (j <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : (gy <= INT_MAX)) (PreH6 : (gx <= INT_MAX)) (PreH7 : (high <= INT_MAX)) (PreH8 : (low <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : ((Znth (2 * j ) flat_cur 0) <= INT_MAX)) (PreH11 : ((Znth ((2 * j ) + 1 ) flat_cur 0) <= INT_MAX)) (PreH12 : (pivot_x >= INT_MIN)) (PreH13 : (pivot_y >= INT_MIN)) (PreH14 : (j >= INT_MIN)) (PreH15 : (i >= INT_MIN)) (PreH16 : (gy >= INT_MIN)) (PreH17 : (gx >= INT_MIN)) (PreH18 : (high >= INT_MIN)) (PreH19 : (low >= INT_MIN)) (PreH20 : (n >= INT_MIN)) (PreH21 : ((Znth (2 * j ) flat_cur 0) >= INT_MIN)) (PreH22 : ((Znth ((2 * j ) + 1 ) flat_cur 0) >= INT_MIN)) (PreH23 : (j < high)) (PreH24 : (0 <= low)) (PreH25 : (low <= high)) (PreH26 : (high < n)) (PreH27 : (0 <= n)) (PreH28 : (n <= 50000)) (PreH29 : ((low - 1 ) <= i)) (PreH30 : (i < j)) (PreH31 : (j <= high)) (PreH32 : (((@Zlength point) (pts_l)) = n)) (PreH33 : (((@Zlength point) (pts_cur)) = n)) (PreH34 : ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur) (default_point)))) (PreH35 : (FlatPoints flat_cur pts_cur )) (PreH36 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (pts_cur)) )) (PreH37 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (pts_cur)) )) (PreH38 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (pts_cur)) )) (PreH39 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (pts_cur)) )) (PreH40 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH41 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH42 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH43 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH44 : (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point (pivot_x) (pivot_y)) i j )),
  ((( &( "c" ) )) # Int  |->_)
  **  (IntArray.full coords (2 * n ) flat_cur )
  **  ((( &( "ay" ) )) # Int  |-> (Znth ((2 * j ) + 1 ) flat_cur 0))
  **  ((( &( "ax" ) )) # Int  |-> (Znth (2 * j ) flat_cur 0))
  **  ((( &( "coords" ) )) # Ptr  |-> coords)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "pivot_y" ) )) # Int  |-> pivot_y)
  **  ((( &( "pivot_x" ) )) # Int  |-> pivot_x)
|--
  “ (gy <= 10000) ”
.

Definition partition_points_partial_solve_wit_5_pure_split_goal_5 :=
forall (pts_l: (@list point)) (coords: Z) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (flat_cur: (@list Z)) (pts_cur: (@list point)) (i: Z) (j: Z) (pivot_y: Z) (pivot_x: Z)  (PreH1 : (pivot_x <= INT_MAX)) (PreH2 : (pivot_y <= INT_MAX)) (PreH3 : (j <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : (gy <= INT_MAX)) (PreH6 : (gx <= INT_MAX)) (PreH7 : (high <= INT_MAX)) (PreH8 : (low <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : ((Znth (2 * j ) flat_cur 0) <= INT_MAX)) (PreH11 : ((Znth ((2 * j ) + 1 ) flat_cur 0) <= INT_MAX)) (PreH12 : (pivot_x >= INT_MIN)) (PreH13 : (pivot_y >= INT_MIN)) (PreH14 : (j >= INT_MIN)) (PreH15 : (i >= INT_MIN)) (PreH16 : (gy >= INT_MIN)) (PreH17 : (gx >= INT_MIN)) (PreH18 : (high >= INT_MIN)) (PreH19 : (low >= INT_MIN)) (PreH20 : (n >= INT_MIN)) (PreH21 : ((Znth (2 * j ) flat_cur 0) >= INT_MIN)) (PreH22 : ((Znth ((2 * j ) + 1 ) flat_cur 0) >= INT_MIN)) (PreH23 : (j < high)) (PreH24 : (0 <= low)) (PreH25 : (low <= high)) (PreH26 : (high < n)) (PreH27 : (0 <= n)) (PreH28 : (n <= 50000)) (PreH29 : ((low - 1 ) <= i)) (PreH30 : (i < j)) (PreH31 : (j <= high)) (PreH32 : (((@Zlength point) (pts_l)) = n)) (PreH33 : (((@Zlength point) (pts_cur)) = n)) (PreH34 : ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur) (default_point)))) (PreH35 : (FlatPoints flat_cur pts_cur )) (PreH36 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (pts_cur)) )) (PreH37 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (pts_cur)) )) (PreH38 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (pts_cur)) )) (PreH39 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (pts_cur)) )) (PreH40 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH41 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH42 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH43 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH44 : (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point (pivot_x) (pivot_y)) i j )),
  ((( &( "c" ) )) # Int  |->_)
  **  (IntArray.full coords (2 * n ) flat_cur )
  **  ((( &( "ay" ) )) # Int  |-> (Znth ((2 * j ) + 1 ) flat_cur 0))
  **  ((( &( "ax" ) )) # Int  |-> (Znth (2 * j ) flat_cur 0))
  **  ((( &( "coords" ) )) # Ptr  |-> coords)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "pivot_y" ) )) # Int  |-> pivot_y)
  **  ((( &( "pivot_x" ) )) # Int  |-> pivot_x)
|--
  “ ((-10000) <= (Znth (2 * j ) flat_cur 0)) ”
.

Definition partition_points_partial_solve_wit_5_pure_split_goal_6 :=
forall (pts_l: (@list point)) (coords: Z) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (flat_cur: (@list Z)) (pts_cur: (@list point)) (i: Z) (j: Z) (pivot_y: Z) (pivot_x: Z)  (PreH1 : (pivot_x <= INT_MAX)) (PreH2 : (pivot_y <= INT_MAX)) (PreH3 : (j <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : (gy <= INT_MAX)) (PreH6 : (gx <= INT_MAX)) (PreH7 : (high <= INT_MAX)) (PreH8 : (low <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : ((Znth (2 * j ) flat_cur 0) <= INT_MAX)) (PreH11 : ((Znth ((2 * j ) + 1 ) flat_cur 0) <= INT_MAX)) (PreH12 : (pivot_x >= INT_MIN)) (PreH13 : (pivot_y >= INT_MIN)) (PreH14 : (j >= INT_MIN)) (PreH15 : (i >= INT_MIN)) (PreH16 : (gy >= INT_MIN)) (PreH17 : (gx >= INT_MIN)) (PreH18 : (high >= INT_MIN)) (PreH19 : (low >= INT_MIN)) (PreH20 : (n >= INT_MIN)) (PreH21 : ((Znth (2 * j ) flat_cur 0) >= INT_MIN)) (PreH22 : ((Znth ((2 * j ) + 1 ) flat_cur 0) >= INT_MIN)) (PreH23 : (j < high)) (PreH24 : (0 <= low)) (PreH25 : (low <= high)) (PreH26 : (high < n)) (PreH27 : (0 <= n)) (PreH28 : (n <= 50000)) (PreH29 : ((low - 1 ) <= i)) (PreH30 : (i < j)) (PreH31 : (j <= high)) (PreH32 : (((@Zlength point) (pts_l)) = n)) (PreH33 : (((@Zlength point) (pts_cur)) = n)) (PreH34 : ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur) (default_point)))) (PreH35 : (FlatPoints flat_cur pts_cur )) (PreH36 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (pts_cur)) )) (PreH37 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (pts_cur)) )) (PreH38 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (pts_cur)) )) (PreH39 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (pts_cur)) )) (PreH40 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH41 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH42 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH43 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH44 : (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point (pivot_x) (pivot_y)) i j )),
  ((( &( "c" ) )) # Int  |->_)
  **  (IntArray.full coords (2 * n ) flat_cur )
  **  ((( &( "ay" ) )) # Int  |-> (Znth ((2 * j ) + 1 ) flat_cur 0))
  **  ((( &( "ax" ) )) # Int  |-> (Znth (2 * j ) flat_cur 0))
  **  ((( &( "coords" ) )) # Ptr  |-> coords)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "pivot_y" ) )) # Int  |-> pivot_y)
  **  ((( &( "pivot_x" ) )) # Int  |-> pivot_x)
|--
  “ ((Znth (2 * j ) flat_cur 0) <= 10000) ”
.

Definition partition_points_partial_solve_wit_5_pure_split_goal_7 :=
forall (pts_l: (@list point)) (coords: Z) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (flat_cur: (@list Z)) (pts_cur: (@list point)) (i: Z) (j: Z) (pivot_y: Z) (pivot_x: Z)  (PreH1 : (pivot_x <= INT_MAX)) (PreH2 : (pivot_y <= INT_MAX)) (PreH3 : (j <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : (gy <= INT_MAX)) (PreH6 : (gx <= INT_MAX)) (PreH7 : (high <= INT_MAX)) (PreH8 : (low <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : ((Znth (2 * j ) flat_cur 0) <= INT_MAX)) (PreH11 : ((Znth ((2 * j ) + 1 ) flat_cur 0) <= INT_MAX)) (PreH12 : (pivot_x >= INT_MIN)) (PreH13 : (pivot_y >= INT_MIN)) (PreH14 : (j >= INT_MIN)) (PreH15 : (i >= INT_MIN)) (PreH16 : (gy >= INT_MIN)) (PreH17 : (gx >= INT_MIN)) (PreH18 : (high >= INT_MIN)) (PreH19 : (low >= INT_MIN)) (PreH20 : (n >= INT_MIN)) (PreH21 : ((Znth (2 * j ) flat_cur 0) >= INT_MIN)) (PreH22 : ((Znth ((2 * j ) + 1 ) flat_cur 0) >= INT_MIN)) (PreH23 : (j < high)) (PreH24 : (0 <= low)) (PreH25 : (low <= high)) (PreH26 : (high < n)) (PreH27 : (0 <= n)) (PreH28 : (n <= 50000)) (PreH29 : ((low - 1 ) <= i)) (PreH30 : (i < j)) (PreH31 : (j <= high)) (PreH32 : (((@Zlength point) (pts_l)) = n)) (PreH33 : (((@Zlength point) (pts_cur)) = n)) (PreH34 : ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur) (default_point)))) (PreH35 : (FlatPoints flat_cur pts_cur )) (PreH36 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (pts_cur)) )) (PreH37 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (pts_cur)) )) (PreH38 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (pts_cur)) )) (PreH39 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (pts_cur)) )) (PreH40 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH41 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH42 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH43 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH44 : (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point (pivot_x) (pivot_y)) i j )),
  ((( &( "c" ) )) # Int  |->_)
  **  (IntArray.full coords (2 * n ) flat_cur )
  **  ((( &( "ay" ) )) # Int  |-> (Znth ((2 * j ) + 1 ) flat_cur 0))
  **  ((( &( "ax" ) )) # Int  |-> (Znth (2 * j ) flat_cur 0))
  **  ((( &( "coords" ) )) # Ptr  |-> coords)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "pivot_y" ) )) # Int  |-> pivot_y)
  **  ((( &( "pivot_x" ) )) # Int  |-> pivot_x)
|--
  “ ((-10000) <= (Znth ((2 * j ) + 1 ) flat_cur 0)) ”
.

Definition partition_points_partial_solve_wit_5_pure_split_goal_8 :=
forall (pts_l: (@list point)) (coords: Z) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (flat_cur: (@list Z)) (pts_cur: (@list point)) (i: Z) (j: Z) (pivot_y: Z) (pivot_x: Z)  (PreH1 : (pivot_x <= INT_MAX)) (PreH2 : (pivot_y <= INT_MAX)) (PreH3 : (j <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : (gy <= INT_MAX)) (PreH6 : (gx <= INT_MAX)) (PreH7 : (high <= INT_MAX)) (PreH8 : (low <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : ((Znth (2 * j ) flat_cur 0) <= INT_MAX)) (PreH11 : ((Znth ((2 * j ) + 1 ) flat_cur 0) <= INT_MAX)) (PreH12 : (pivot_x >= INT_MIN)) (PreH13 : (pivot_y >= INT_MIN)) (PreH14 : (j >= INT_MIN)) (PreH15 : (i >= INT_MIN)) (PreH16 : (gy >= INT_MIN)) (PreH17 : (gx >= INT_MIN)) (PreH18 : (high >= INT_MIN)) (PreH19 : (low >= INT_MIN)) (PreH20 : (n >= INT_MIN)) (PreH21 : ((Znth (2 * j ) flat_cur 0) >= INT_MIN)) (PreH22 : ((Znth ((2 * j ) + 1 ) flat_cur 0) >= INT_MIN)) (PreH23 : (j < high)) (PreH24 : (0 <= low)) (PreH25 : (low <= high)) (PreH26 : (high < n)) (PreH27 : (0 <= n)) (PreH28 : (n <= 50000)) (PreH29 : ((low - 1 ) <= i)) (PreH30 : (i < j)) (PreH31 : (j <= high)) (PreH32 : (((@Zlength point) (pts_l)) = n)) (PreH33 : (((@Zlength point) (pts_cur)) = n)) (PreH34 : ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur) (default_point)))) (PreH35 : (FlatPoints flat_cur pts_cur )) (PreH36 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (pts_cur)) )) (PreH37 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (pts_cur)) )) (PreH38 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (pts_cur)) )) (PreH39 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (pts_cur)) )) (PreH40 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH41 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH42 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH43 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH44 : (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point (pivot_x) (pivot_y)) i j )),
  ((( &( "c" ) )) # Int  |->_)
  **  (IntArray.full coords (2 * n ) flat_cur )
  **  ((( &( "ay" ) )) # Int  |-> (Znth ((2 * j ) + 1 ) flat_cur 0))
  **  ((( &( "ax" ) )) # Int  |-> (Znth (2 * j ) flat_cur 0))
  **  ((( &( "coords" ) )) # Ptr  |-> coords)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "pivot_y" ) )) # Int  |-> pivot_y)
  **  ((( &( "pivot_x" ) )) # Int  |-> pivot_x)
|--
  “ ((Znth ((2 * j ) + 1 ) flat_cur 0) <= 10000) ”
.

Definition partition_points_partial_solve_wit_5_pure_split_goal_9 :=
forall (pts_l: (@list point)) (coords: Z) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (flat_cur: (@list Z)) (pts_cur: (@list point)) (i: Z) (j: Z) (pivot_y: Z) (pivot_x: Z)  (PreH1 : (pivot_x <= INT_MAX)) (PreH2 : (pivot_y <= INT_MAX)) (PreH3 : (j <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : (gy <= INT_MAX)) (PreH6 : (gx <= INT_MAX)) (PreH7 : (high <= INT_MAX)) (PreH8 : (low <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : ((Znth (2 * j ) flat_cur 0) <= INT_MAX)) (PreH11 : ((Znth ((2 * j ) + 1 ) flat_cur 0) <= INT_MAX)) (PreH12 : (pivot_x >= INT_MIN)) (PreH13 : (pivot_y >= INT_MIN)) (PreH14 : (j >= INT_MIN)) (PreH15 : (i >= INT_MIN)) (PreH16 : (gy >= INT_MIN)) (PreH17 : (gx >= INT_MIN)) (PreH18 : (high >= INT_MIN)) (PreH19 : (low >= INT_MIN)) (PreH20 : (n >= INT_MIN)) (PreH21 : ((Znth (2 * j ) flat_cur 0) >= INT_MIN)) (PreH22 : ((Znth ((2 * j ) + 1 ) flat_cur 0) >= INT_MIN)) (PreH23 : (j < high)) (PreH24 : (0 <= low)) (PreH25 : (low <= high)) (PreH26 : (high < n)) (PreH27 : (0 <= n)) (PreH28 : (n <= 50000)) (PreH29 : ((low - 1 ) <= i)) (PreH30 : (i < j)) (PreH31 : (j <= high)) (PreH32 : (((@Zlength point) (pts_l)) = n)) (PreH33 : (((@Zlength point) (pts_cur)) = n)) (PreH34 : ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur) (default_point)))) (PreH35 : (FlatPoints flat_cur pts_cur )) (PreH36 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (pts_cur)) )) (PreH37 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (pts_cur)) )) (PreH38 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (pts_cur)) )) (PreH39 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (pts_cur)) )) (PreH40 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH41 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH42 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH43 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH44 : (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point (pivot_x) (pivot_y)) i j )),
  ((( &( "c" ) )) # Int  |->_)
  **  (IntArray.full coords (2 * n ) flat_cur )
  **  ((( &( "ay" ) )) # Int  |-> (Znth ((2 * j ) + 1 ) flat_cur 0))
  **  ((( &( "ax" ) )) # Int  |-> (Znth (2 * j ) flat_cur 0))
  **  ((( &( "coords" ) )) # Ptr  |-> coords)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "pivot_y" ) )) # Int  |-> pivot_y)
  **  ((( &( "pivot_x" ) )) # Int  |-> pivot_x)
|--
  “ ((-10000) <= pivot_x) ”
.

Definition partition_points_partial_solve_wit_5_pure_split_goal_10 :=
forall (pts_l: (@list point)) (coords: Z) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (flat_cur: (@list Z)) (pts_cur: (@list point)) (i: Z) (j: Z) (pivot_y: Z) (pivot_x: Z)  (PreH1 : (pivot_x <= INT_MAX)) (PreH2 : (pivot_y <= INT_MAX)) (PreH3 : (j <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : (gy <= INT_MAX)) (PreH6 : (gx <= INT_MAX)) (PreH7 : (high <= INT_MAX)) (PreH8 : (low <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : ((Znth (2 * j ) flat_cur 0) <= INT_MAX)) (PreH11 : ((Znth ((2 * j ) + 1 ) flat_cur 0) <= INT_MAX)) (PreH12 : (pivot_x >= INT_MIN)) (PreH13 : (pivot_y >= INT_MIN)) (PreH14 : (j >= INT_MIN)) (PreH15 : (i >= INT_MIN)) (PreH16 : (gy >= INT_MIN)) (PreH17 : (gx >= INT_MIN)) (PreH18 : (high >= INT_MIN)) (PreH19 : (low >= INT_MIN)) (PreH20 : (n >= INT_MIN)) (PreH21 : ((Znth (2 * j ) flat_cur 0) >= INT_MIN)) (PreH22 : ((Znth ((2 * j ) + 1 ) flat_cur 0) >= INT_MIN)) (PreH23 : (j < high)) (PreH24 : (0 <= low)) (PreH25 : (low <= high)) (PreH26 : (high < n)) (PreH27 : (0 <= n)) (PreH28 : (n <= 50000)) (PreH29 : ((low - 1 ) <= i)) (PreH30 : (i < j)) (PreH31 : (j <= high)) (PreH32 : (((@Zlength point) (pts_l)) = n)) (PreH33 : (((@Zlength point) (pts_cur)) = n)) (PreH34 : ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur) (default_point)))) (PreH35 : (FlatPoints flat_cur pts_cur )) (PreH36 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (pts_cur)) )) (PreH37 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (pts_cur)) )) (PreH38 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (pts_cur)) )) (PreH39 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (pts_cur)) )) (PreH40 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH41 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH42 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH43 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH44 : (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point (pivot_x) (pivot_y)) i j )),
  ((( &( "c" ) )) # Int  |->_)
  **  (IntArray.full coords (2 * n ) flat_cur )
  **  ((( &( "ay" ) )) # Int  |-> (Znth ((2 * j ) + 1 ) flat_cur 0))
  **  ((( &( "ax" ) )) # Int  |-> (Znth (2 * j ) flat_cur 0))
  **  ((( &( "coords" ) )) # Ptr  |-> coords)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "pivot_y" ) )) # Int  |-> pivot_y)
  **  ((( &( "pivot_x" ) )) # Int  |-> pivot_x)
|--
  “ (pivot_x <= 10000) ”
.

Definition partition_points_partial_solve_wit_5_pure_split_goal_11 :=
forall (pts_l: (@list point)) (coords: Z) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (flat_cur: (@list Z)) (pts_cur: (@list point)) (i: Z) (j: Z) (pivot_y: Z) (pivot_x: Z)  (PreH1 : (pivot_x <= INT_MAX)) (PreH2 : (pivot_y <= INT_MAX)) (PreH3 : (j <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : (gy <= INT_MAX)) (PreH6 : (gx <= INT_MAX)) (PreH7 : (high <= INT_MAX)) (PreH8 : (low <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : ((Znth (2 * j ) flat_cur 0) <= INT_MAX)) (PreH11 : ((Znth ((2 * j ) + 1 ) flat_cur 0) <= INT_MAX)) (PreH12 : (pivot_x >= INT_MIN)) (PreH13 : (pivot_y >= INT_MIN)) (PreH14 : (j >= INT_MIN)) (PreH15 : (i >= INT_MIN)) (PreH16 : (gy >= INT_MIN)) (PreH17 : (gx >= INT_MIN)) (PreH18 : (high >= INT_MIN)) (PreH19 : (low >= INT_MIN)) (PreH20 : (n >= INT_MIN)) (PreH21 : ((Znth (2 * j ) flat_cur 0) >= INT_MIN)) (PreH22 : ((Znth ((2 * j ) + 1 ) flat_cur 0) >= INT_MIN)) (PreH23 : (j < high)) (PreH24 : (0 <= low)) (PreH25 : (low <= high)) (PreH26 : (high < n)) (PreH27 : (0 <= n)) (PreH28 : (n <= 50000)) (PreH29 : ((low - 1 ) <= i)) (PreH30 : (i < j)) (PreH31 : (j <= high)) (PreH32 : (((@Zlength point) (pts_l)) = n)) (PreH33 : (((@Zlength point) (pts_cur)) = n)) (PreH34 : ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur) (default_point)))) (PreH35 : (FlatPoints flat_cur pts_cur )) (PreH36 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (pts_cur)) )) (PreH37 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (pts_cur)) )) (PreH38 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (pts_cur)) )) (PreH39 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (pts_cur)) )) (PreH40 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH41 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH42 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH43 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH44 : (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point (pivot_x) (pivot_y)) i j )),
  ((( &( "c" ) )) # Int  |->_)
  **  (IntArray.full coords (2 * n ) flat_cur )
  **  ((( &( "ay" ) )) # Int  |-> (Znth ((2 * j ) + 1 ) flat_cur 0))
  **  ((( &( "ax" ) )) # Int  |-> (Znth (2 * j ) flat_cur 0))
  **  ((( &( "coords" ) )) # Ptr  |-> coords)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "pivot_y" ) )) # Int  |-> pivot_y)
  **  ((( &( "pivot_x" ) )) # Int  |-> pivot_x)
|--
  “ ((-10000) <= pivot_y) ”
.

Definition partition_points_partial_solve_wit_5_pure_split_goal_12 :=
forall (pts_l: (@list point)) (coords: Z) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (flat_cur: (@list Z)) (pts_cur: (@list point)) (i: Z) (j: Z) (pivot_y: Z) (pivot_x: Z)  (PreH1 : (pivot_x <= INT_MAX)) (PreH2 : (pivot_y <= INT_MAX)) (PreH3 : (j <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : (gy <= INT_MAX)) (PreH6 : (gx <= INT_MAX)) (PreH7 : (high <= INT_MAX)) (PreH8 : (low <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : ((Znth (2 * j ) flat_cur 0) <= INT_MAX)) (PreH11 : ((Znth ((2 * j ) + 1 ) flat_cur 0) <= INT_MAX)) (PreH12 : (pivot_x >= INT_MIN)) (PreH13 : (pivot_y >= INT_MIN)) (PreH14 : (j >= INT_MIN)) (PreH15 : (i >= INT_MIN)) (PreH16 : (gy >= INT_MIN)) (PreH17 : (gx >= INT_MIN)) (PreH18 : (high >= INT_MIN)) (PreH19 : (low >= INT_MIN)) (PreH20 : (n >= INT_MIN)) (PreH21 : ((Znth (2 * j ) flat_cur 0) >= INT_MIN)) (PreH22 : ((Znth ((2 * j ) + 1 ) flat_cur 0) >= INT_MIN)) (PreH23 : (j < high)) (PreH24 : (0 <= low)) (PreH25 : (low <= high)) (PreH26 : (high < n)) (PreH27 : (0 <= n)) (PreH28 : (n <= 50000)) (PreH29 : ((low - 1 ) <= i)) (PreH30 : (i < j)) (PreH31 : (j <= high)) (PreH32 : (((@Zlength point) (pts_l)) = n)) (PreH33 : (((@Zlength point) (pts_cur)) = n)) (PreH34 : ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur) (default_point)))) (PreH35 : (FlatPoints flat_cur pts_cur )) (PreH36 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (pts_cur)) )) (PreH37 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (pts_cur)) )) (PreH38 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (pts_cur)) )) (PreH39 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (pts_cur)) )) (PreH40 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH41 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH42 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH43 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH44 : (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point (pivot_x) (pivot_y)) i j )),
  ((( &( "c" ) )) # Int  |->_)
  **  (IntArray.full coords (2 * n ) flat_cur )
  **  ((( &( "ay" ) )) # Int  |-> (Znth ((2 * j ) + 1 ) flat_cur 0))
  **  ((( &( "ax" ) )) # Int  |-> (Znth (2 * j ) flat_cur 0))
  **  ((( &( "coords" ) )) # Ptr  |-> coords)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "pivot_y" ) )) # Int  |-> pivot_y)
  **  ((( &( "pivot_x" ) )) # Int  |-> pivot_x)
|--
  “ (pivot_y <= 10000) ”
.

Definition partition_points_partial_solve_wit_5_aux :=
forall (pts_l: (@list point)) (coords: Z) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (flat_cur: (@list Z)) (pts_cur: (@list point)) (i: Z) (j: Z) (pivot_y: Z) (pivot_x: Z)  (PreH1 : (j < high)) (PreH2 : (0 <= low)) (PreH3 : (low <= high)) (PreH4 : (high < n)) (PreH5 : (0 <= n)) (PreH6 : (n <= 50000)) (PreH7 : ((low - 1 ) <= i)) (PreH8 : (i < j)) (PreH9 : (j <= high)) (PreH10 : (((@Zlength point) (pts_l)) = n)) (PreH11 : (((@Zlength point) (pts_cur)) = n)) (PreH12 : ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur) (default_point)))) (PreH13 : (FlatPoints flat_cur pts_cur )) (PreH14 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (pts_cur)) )) (PreH15 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (pts_cur)) )) (PreH16 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (pts_cur)) )) (PreH17 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (pts_cur)) )) (PreH18 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH19 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH20 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH21 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH22 : (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point (pivot_x) (pivot_y)) i j )),
  (IntArray.full coords (2 * n ) flat_cur )
|--
  “ ((-10000) <= gx) ”
  &&  “ (gx <= 10000) ”
  &&  “ ((-10000) <= gy) ”
  &&  “ (gy <= 10000) ”
  &&  “ ((-10000) <= (Znth (2 * j ) flat_cur 0)) ”
  &&  “ ((Znth (2 * j ) flat_cur 0) <= 10000) ”
  &&  “ ((-10000) <= (Znth ((2 * j ) + 1 ) flat_cur 0)) ”
  &&  “ ((Znth ((2 * j ) + 1 ) flat_cur 0) <= 10000) ”
  &&  “ ((-10000) <= pivot_x) ”
  &&  “ (pivot_x <= 10000) ”
  &&  “ ((-10000) <= pivot_y) ”
  &&  “ (pivot_y <= 10000) ”
  &&  “ (j < high) ”
  &&  “ (0 <= low) ”
  &&  “ (low <= high) ”
  &&  “ (high < n) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ ((low - 1 ) <= i) ”
  &&  “ (i < j) ”
  &&  “ (j <= high) ”
  &&  “ (((@Zlength point) (pts_l)) = n) ”
  &&  “ (((@Zlength point) (pts_cur)) = n) ”
  &&  “ ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur) (default_point))) ”
  &&  “ (FlatPoints flat_cur pts_cur ) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (pts_cur)) ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (pts_cur)) ) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (pts_cur)) ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (pts_cur)) ) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) ) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) ) ”
  &&  “ (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point (pivot_x) (pivot_y)) i j ) ”
  &&  (IntArray.full coords (2 * n ) flat_cur )
.

Definition partition_points_partial_solve_wit_5 := partition_points_partial_solve_wit_5_pure -> partition_points_partial_solve_wit_5_aux.

Definition partition_points_partial_solve_wit_6 :=
forall (pts_l: (@list point)) (coords: Z) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (flat_cur: (@list Z)) (pts_cur: (@list point)) (i: Z) (j: Z) (pivot_y: Z) (pivot_x: Z) (retval: Z)  (PreH1 : (retval <= 0)) (PreH2 : (PolarCmpResult (mk_point (gx) (gy)) (mk_point ((Znth (2 * j ) flat_cur 0)) ((Znth ((2 * j ) + 1 ) flat_cur 0))) (mk_point (pivot_x) (pivot_y)) retval )) (PreH3 : (j < high)) (PreH4 : (0 <= low)) (PreH5 : (low <= high)) (PreH6 : (high < n)) (PreH7 : (0 <= n)) (PreH8 : (n <= 50000)) (PreH9 : ((low - 1 ) <= i)) (PreH10 : (i < j)) (PreH11 : (j <= high)) (PreH12 : (((@Zlength point) (pts_l)) = n)) (PreH13 : (((@Zlength point) (pts_cur)) = n)) (PreH14 : ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur) (default_point)))) (PreH15 : (FlatPoints flat_cur pts_cur )) (PreH16 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (pts_cur)) )) (PreH17 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (pts_cur)) )) (PreH18 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (pts_cur)) )) (PreH19 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (pts_cur)) )) (PreH20 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH21 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH22 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH23 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH24 : (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point (pivot_x) (pivot_y)) i j )),
  (IntArray.full coords (2 * n ) flat_cur )
|--
  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < n) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (((@Zlength point) (pts_cur)) = n) ”
  &&  “ (FlatPoints flat_cur pts_cur ) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (pts_cur)) ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (pts_cur)) ) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (pts_cur)) ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (pts_cur)) ) ”
  &&  “ (retval <= 0) ”
  &&  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point ((Znth (2 * j ) flat_cur 0)) ((Znth ((2 * j ) + 1 ) flat_cur 0))) (mk_point (pivot_x) (pivot_y)) retval ) ”
  &&  “ (j < high) ”
  &&  “ (0 <= low) ”
  &&  “ (low <= high) ”
  &&  “ (high < n) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ ((low - 1 ) <= i) ”
  &&  “ (i < j) ”
  &&  “ (j <= high) ”
  &&  “ (((@Zlength point) (pts_l)) = n) ”
  &&  “ (((@Zlength point) (pts_cur)) = n) ”
  &&  “ ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur) (default_point))) ”
  &&  “ (FlatPoints flat_cur pts_cur ) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (pts_cur)) ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (pts_cur)) ) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (pts_cur)) ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (pts_cur)) ) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) ) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) ) ”
  &&  “ (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point (pivot_x) (pivot_y)) i j ) ”
  &&  (IntArray.full coords (2 * n ) flat_cur )
.

Definition partition_points_partial_solve_wit_7 :=
forall (pts_l: (@list point)) (coords: Z) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (flat_cur: (@list Z)) (pts_cur: (@list point)) (i: Z) (j: Z) (pivot_y: Z) (pivot_x: Z)  (PreH1 : (j >= high)) (PreH2 : (0 <= low)) (PreH3 : (low <= high)) (PreH4 : (high < n)) (PreH5 : (0 <= n)) (PreH6 : (n <= 50000)) (PreH7 : ((low - 1 ) <= i)) (PreH8 : (i < j)) (PreH9 : (j <= high)) (PreH10 : (((@Zlength point) (pts_l)) = n)) (PreH11 : (((@Zlength point) (pts_cur)) = n)) (PreH12 : ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur) (default_point)))) (PreH13 : (FlatPoints flat_cur pts_cur )) (PreH14 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (pts_cur)) )) (PreH15 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (pts_cur)) )) (PreH16 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (pts_cur)) )) (PreH17 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (pts_cur)) )) (PreH18 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH19 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH20 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH21 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) )) (PreH22 : (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point (pivot_x) (pivot_y)) i j )),
  (IntArray.full coords (2 * n ) flat_cur )
|--
  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) < n) ”
  &&  “ (0 <= high) ”
  &&  “ (high < n) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (((@Zlength point) (pts_cur)) = n) ”
  &&  “ (FlatPoints flat_cur pts_cur ) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (pts_cur)) ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (pts_cur)) ) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (pts_cur)) ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (pts_cur)) ) ”
  &&  “ (j >= high) ”
  &&  “ (0 <= low) ”
  &&  “ (low <= high) ”
  &&  “ (high < n) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ ((low - 1 ) <= i) ”
  &&  “ (i < j) ”
  &&  “ (j <= high) ”
  &&  “ (((@Zlength point) (pts_l)) = n) ”
  &&  “ (((@Zlength point) (pts_cur)) = n) ”
  &&  “ ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur) (default_point))) ”
  &&  “ (FlatPoints flat_cur pts_cur ) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (pts_cur)) ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (pts_cur)) ) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (pts_cur)) ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (pts_cur)) ) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) ) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_cur)))) ) ”
  &&  “ (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point (pivot_x) (pivot_y)) i j ) ”
  &&  (IntArray.full coords (2 * n ) flat_cur )
.

(*----- Function quicksort_points_range -----*)

Definition quicksort_points_range_safety_wit_1 :=
forall (flat: (@list Z)) (coords: Z) (n: Z) (left: Z) (right: Z) (gx: Z) (gy: Z) (pts_l: (@list point)) (retval: Z) (flat_out: (@list Z)) (pts_out: (@list point))  (PreH1 : (retval > left)) (PreH2 : (left <= retval)) (PreH3 : (retval <= right)) (PreH4 : (FlatPoints flat_out pts_out )) (PreH5 : (PointPermutation pts_l pts_out )) (PreH6 : (PointSameOutsideRange pts_l pts_out left right )) (PreH7 : (PointPartitionedAt (mk_point (gx) (gy)) pts_out left right retval )) (PreH8 : (0 <= n)) (PreH9 : (n <= 50000)) (PreH10 : (0 <= left)) (PreH11 : (left < right)) (PreH12 : (right < n)) (PreH13 : (PointFlatModel flat )) (PreH14 : (((@Zlength Z) (flat)) = (2 * n ))) (PreH15 : ((-10000) <= gx)) (PreH16 : (gx <= 10000)) (PreH17 : ((-10000) <= gy)) (PreH18 : (gy <= 10000)) (PreH19 : ((@Forall Z) (Z.le ((-10000))) flat )) (PreH20 : ((@Forall Z) (Z.ge (10000)) flat )) (PreH21 : (((@Zlength point) (pts_l)) = n)) (PreH22 : (FlatPoints flat pts_l )) (PreH23 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH24 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH25 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH26 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )),
  (IntArray.full coords (2 * n ) flat_out )
  **  ((( &( "p" ) )) # Int  |-> retval)
  **  ((( &( "coords" ) )) # Ptr  |-> coords)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
|--
  “ ((retval - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (retval - 1 )) ”
.

Definition quicksort_points_range_safety_wit_2 :=
forall (flat: (@list Z)) (coords: Z) (n: Z) (left: Z) (right: Z) (gx: Z) (gy: Z) (pts_l: (@list point)) (retval: Z) (flat_out: (@list Z)) (pts_out: (@list point))  (PreH1 : (retval > left)) (PreH2 : (left <= retval)) (PreH3 : (retval <= right)) (PreH4 : (FlatPoints flat_out pts_out )) (PreH5 : (PointPermutation pts_l pts_out )) (PreH6 : (PointSameOutsideRange pts_l pts_out left right )) (PreH7 : (PointPartitionedAt (mk_point (gx) (gy)) pts_out left right retval )) (PreH8 : (0 <= n)) (PreH9 : (n <= 50000)) (PreH10 : (0 <= left)) (PreH11 : (left < right)) (PreH12 : (right < n)) (PreH13 : (PointFlatModel flat )) (PreH14 : (((@Zlength Z) (flat)) = (2 * n ))) (PreH15 : ((-10000) <= gx)) (PreH16 : (gx <= 10000)) (PreH17 : ((-10000) <= gy)) (PreH18 : (gy <= 10000)) (PreH19 : ((@Forall Z) (Z.le ((-10000))) flat )) (PreH20 : ((@Forall Z) (Z.ge (10000)) flat )) (PreH21 : (((@Zlength point) (pts_l)) = n)) (PreH22 : (FlatPoints flat pts_l )) (PreH23 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH24 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH25 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH26 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )),
  (IntArray.full coords (2 * n ) flat_out )
  **  ((( &( "p" ) )) # Int  |-> retval)
  **  ((( &( "coords" ) )) # Ptr  |-> coords)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition quicksort_points_range_safety_wit_3 :=
forall (flat: (@list Z)) (coords: Z) (n: Z) (left: Z) (right: Z) (gx: Z) (gy: Z) (pts_l: (@list point)) (retval: Z) (flat_out: (@list Z)) (pts_out: (@list point))  (PreH1 : (retval >= right)) (PreH2 : (retval <= left)) (PreH3 : (left <= retval)) (PreH4 : (retval <= right)) (PreH5 : (FlatPoints flat_out pts_out )) (PreH6 : (PointPermutation pts_l pts_out )) (PreH7 : (PointSameOutsideRange pts_l pts_out left right )) (PreH8 : (PointPartitionedAt (mk_point (gx) (gy)) pts_out left right retval )) (PreH9 : (0 <= n)) (PreH10 : (n <= 50000)) (PreH11 : (0 <= left)) (PreH12 : (left < right)) (PreH13 : (right < n)) (PreH14 : (PointFlatModel flat )) (PreH15 : (((@Zlength Z) (flat)) = (2 * n ))) (PreH16 : ((-10000) <= gx)) (PreH17 : (gx <= 10000)) (PreH18 : ((-10000) <= gy)) (PreH19 : (gy <= 10000)) (PreH20 : ((@Forall Z) (Z.le ((-10000))) flat )) (PreH21 : ((@Forall Z) (Z.ge (10000)) flat )) (PreH22 : (((@Zlength point) (pts_l)) = n)) (PreH23 : (FlatPoints flat pts_l )) (PreH24 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH25 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH26 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH27 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )),
  (IntArray.full coords (2 * n ) flat_out )
  **  ((( &( "p" ) )) # Int  |-> retval)
  **  ((( &( "coords" ) )) # Ptr  |-> coords)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
|--
  “ False ”
.

Definition quicksort_points_range_safety_wit_4 :=
forall (flat: (@list Z)) (coords: Z) (n: Z) (left: Z) (right: Z) (gx: Z) (gy: Z) (pts_l: (@list point)) (retval: Z) (flat_out: (@list Z)) (pts_out: (@list point)) (flat_out_2: (@list Z)) (pts_out_2: (@list point))  (PreH1 : (retval < right)) (PreH2 : (FlatPoints flat_out_2 pts_out_2 )) (PreH3 : (PointRangeSortResult (mk_point (gx) (gy)) flat_out pts_out_2 left (retval - 1 ) )) (PreH4 : (retval > left)) (PreH5 : (left <= retval)) (PreH6 : (retval <= right)) (PreH7 : (FlatPoints flat_out pts_out )) (PreH8 : (PointPermutation pts_l pts_out )) (PreH9 : (PointSameOutsideRange pts_l pts_out left right )) (PreH10 : (PointPartitionedAt (mk_point (gx) (gy)) pts_out left right retval )) (PreH11 : (0 <= n)) (PreH12 : (n <= 50000)) (PreH13 : (0 <= left)) (PreH14 : (left < right)) (PreH15 : (right < n)) (PreH16 : (PointFlatModel flat )) (PreH17 : (((@Zlength Z) (flat)) = (2 * n ))) (PreH18 : ((-10000) <= gx)) (PreH19 : (gx <= 10000)) (PreH20 : ((-10000) <= gy)) (PreH21 : (gy <= 10000)) (PreH22 : ((@Forall Z) (Z.le ((-10000))) flat )) (PreH23 : ((@Forall Z) (Z.ge (10000)) flat )) (PreH24 : (((@Zlength point) (pts_l)) = n)) (PreH25 : (FlatPoints flat pts_l )) (PreH26 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH27 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH28 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH29 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )),
  (IntArray.full coords (2 * n ) flat_out_2 )
  **  ((( &( "p" ) )) # Int  |-> retval)
  **  ((( &( "coords" ) )) # Ptr  |-> coords)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
|--
  “ ((retval + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (retval + 1 )) ”
.

Definition quicksort_points_range_safety_wit_5 :=
forall (flat: (@list Z)) (coords: Z) (n: Z) (left: Z) (right: Z) (gx: Z) (gy: Z) (pts_l: (@list point)) (retval: Z) (flat_out: (@list Z)) (pts_out: (@list point)) (flat_out_2: (@list Z)) (pts_out_2: (@list point))  (PreH1 : (retval < right)) (PreH2 : (FlatPoints flat_out_2 pts_out_2 )) (PreH3 : (PointRangeSortResult (mk_point (gx) (gy)) flat_out pts_out_2 left (retval - 1 ) )) (PreH4 : (retval > left)) (PreH5 : (left <= retval)) (PreH6 : (retval <= right)) (PreH7 : (FlatPoints flat_out pts_out )) (PreH8 : (PointPermutation pts_l pts_out )) (PreH9 : (PointSameOutsideRange pts_l pts_out left right )) (PreH10 : (PointPartitionedAt (mk_point (gx) (gy)) pts_out left right retval )) (PreH11 : (0 <= n)) (PreH12 : (n <= 50000)) (PreH13 : (0 <= left)) (PreH14 : (left < right)) (PreH15 : (right < n)) (PreH16 : (PointFlatModel flat )) (PreH17 : (((@Zlength Z) (flat)) = (2 * n ))) (PreH18 : ((-10000) <= gx)) (PreH19 : (gx <= 10000)) (PreH20 : ((-10000) <= gy)) (PreH21 : (gy <= 10000)) (PreH22 : ((@Forall Z) (Z.le ((-10000))) flat )) (PreH23 : ((@Forall Z) (Z.ge (10000)) flat )) (PreH24 : (((@Zlength point) (pts_l)) = n)) (PreH25 : (FlatPoints flat pts_l )) (PreH26 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH27 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH28 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH29 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )),
  (IntArray.full coords (2 * n ) flat_out_2 )
  **  ((( &( "p" ) )) # Int  |-> retval)
  **  ((( &( "coords" ) )) # Ptr  |-> coords)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition quicksort_points_range_safety_wit_6 :=
forall (flat: (@list Z)) (coords: Z) (n: Z) (left: Z) (right: Z) (gx: Z) (gy: Z) (pts_l: (@list point)) (retval: Z) (flat_out: (@list Z)) (pts_out: (@list point))  (PreH1 : (retval < right)) (PreH2 : (retval <= left)) (PreH3 : (left <= retval)) (PreH4 : (retval <= right)) (PreH5 : (FlatPoints flat_out pts_out )) (PreH6 : (PointPermutation pts_l pts_out )) (PreH7 : (PointSameOutsideRange pts_l pts_out left right )) (PreH8 : (PointPartitionedAt (mk_point (gx) (gy)) pts_out left right retval )) (PreH9 : (0 <= n)) (PreH10 : (n <= 50000)) (PreH11 : (0 <= left)) (PreH12 : (left < right)) (PreH13 : (right < n)) (PreH14 : (PointFlatModel flat )) (PreH15 : (((@Zlength Z) (flat)) = (2 * n ))) (PreH16 : ((-10000) <= gx)) (PreH17 : (gx <= 10000)) (PreH18 : ((-10000) <= gy)) (PreH19 : (gy <= 10000)) (PreH20 : ((@Forall Z) (Z.le ((-10000))) flat )) (PreH21 : ((@Forall Z) (Z.ge (10000)) flat )) (PreH22 : (((@Zlength point) (pts_l)) = n)) (PreH23 : (FlatPoints flat pts_l )) (PreH24 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH25 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH26 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH27 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )),
  (IntArray.full coords (2 * n ) flat_out )
  **  ((( &( "p" ) )) # Int  |-> retval)
  **  ((( &( "coords" ) )) # Ptr  |-> coords)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
|--
  “ ((retval + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (retval + 1 )) ”
.

Definition quicksort_points_range_safety_wit_7 :=
forall (flat: (@list Z)) (coords: Z) (n: Z) (left: Z) (right: Z) (gx: Z) (gy: Z) (pts_l: (@list point)) (retval: Z) (flat_out: (@list Z)) (pts_out: (@list point))  (PreH1 : (retval < right)) (PreH2 : (retval <= left)) (PreH3 : (left <= retval)) (PreH4 : (retval <= right)) (PreH5 : (FlatPoints flat_out pts_out )) (PreH6 : (PointPermutation pts_l pts_out )) (PreH7 : (PointSameOutsideRange pts_l pts_out left right )) (PreH8 : (PointPartitionedAt (mk_point (gx) (gy)) pts_out left right retval )) (PreH9 : (0 <= n)) (PreH10 : (n <= 50000)) (PreH11 : (0 <= left)) (PreH12 : (left < right)) (PreH13 : (right < n)) (PreH14 : (PointFlatModel flat )) (PreH15 : (((@Zlength Z) (flat)) = (2 * n ))) (PreH16 : ((-10000) <= gx)) (PreH17 : (gx <= 10000)) (PreH18 : ((-10000) <= gy)) (PreH19 : (gy <= 10000)) (PreH20 : ((@Forall Z) (Z.le ((-10000))) flat )) (PreH21 : ((@Forall Z) (Z.ge (10000)) flat )) (PreH22 : (((@Zlength point) (pts_l)) = n)) (PreH23 : (FlatPoints flat pts_l )) (PreH24 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH25 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH26 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH27 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )),
  (IntArray.full coords (2 * n ) flat_out )
  **  ((( &( "p" ) )) # Int  |-> retval)
  **  ((( &( "coords" ) )) # Ptr  |-> coords)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition quicksort_points_range_entail_wit_1 :=
(
forall (flat: (@list Z)) (coords: Z) (n: Z) (left: Z) (right: Z) (gx: Z) (gy: Z)  (PreH1 : (left < right)) (PreH2 : (0 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= left)) (PreH5 : ((-1) <= right)) (PreH6 : (right < n)) (PreH7 : (PointFlatModel flat )) (PreH8 : (((@Zlength Z) (flat)) = (2 * n ))) (PreH9 : ((-10000) <= gx)) (PreH10 : (gx <= 10000)) (PreH11 : ((-10000) <= gy)) (PreH12 : (gy <= 10000)) (PreH13 : ((@Forall Z) (Z.le ((-10000))) flat )) (PreH14 : ((@Forall Z) (Z.ge (10000)) flat )),
  (IntArray.full coords (2 * n ) flat )
|--
  EX (pts_l: (@list point)) ,
  “ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= left) ”
  &&  “ (left < right) ”
  &&  “ (right < n) ”
  &&  “ (PointFlatModel flat ) ”
  &&  “ (((@Zlength Z) (flat)) = (2 * n )) ”
  &&  “ ((-10000) <= gx) ”
  &&  “ (gx <= 10000) ”
  &&  “ ((-10000) <= gy) ”
  &&  “ (gy <= 10000) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) flat ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) flat ) ”
  &&  “ (((@Zlength point) (pts_l)) = n) ”
  &&  “ (FlatPoints flat pts_l ) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) ) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) ) ”
  &&  (IntArray.full coords (2 * n ) flat )
) \/
(
forall (flat: (@list Z)) (n: Z) (left: Z) (right: Z) (gx: Z) (gy: Z)  (PreH1 : (left < right)) (PreH2 : (0 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= left)) (PreH5 : ((-1) <= right)) (PreH6 : (right < n)) (PreH7 : (PointFlatModel flat )) (PreH8 : (((@Zlength Z) (flat)) = (2 * n ))) (PreH9 : ((-10000) <= gx)) (PreH10 : (gx <= 10000)) (PreH11 : ((-10000) <= gy)) (PreH12 : (gy <= 10000)) (PreH13 : ((@Forall Z) (Z.le ((-10000))) flat )) (PreH14 : ((@Forall Z) (Z.ge (10000)) flat )),
  TT && emp 
|--
  EX (pts_l: (@list point)) ,
  “ (((@Zlength point) (pts_l)) = n) ”
  &&  “ (FlatPoints flat pts_l ) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) ) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) ) ”
  &&  emp
).

Definition quicksort_points_range_return_wit_1 :=
(
forall (flat: (@list Z)) (coords: Z) (n: Z) (left: Z) (right: Z) (gx: Z) (gy: Z) (pts_l: (@list point)) (retval: Z) (flat_out: (@list Z)) (pts_out: (@list point)) (flat_out_2: (@list Z)) (pts_out_2: (@list point)) (flat_out_3: (@list Z)) (pts_out_3: (@list point))  (PreH1 : (FlatPoints flat_out_3 pts_out_3 )) (PreH2 : (PointRangeSortResult (mk_point (gx) (gy)) flat_out_2 pts_out_3 (retval + 1 ) right )) (PreH3 : (retval < right)) (PreH4 : (FlatPoints flat_out_2 pts_out_2 )) (PreH5 : (PointRangeSortResult (mk_point (gx) (gy)) flat_out pts_out_2 left (retval - 1 ) )) (PreH6 : (retval > left)) (PreH7 : (left <= retval)) (PreH8 : (retval <= right)) (PreH9 : (FlatPoints flat_out pts_out )) (PreH10 : (PointPermutation pts_l pts_out )) (PreH11 : (PointSameOutsideRange pts_l pts_out left right )) (PreH12 : (PointPartitionedAt (mk_point (gx) (gy)) pts_out left right retval )) (PreH13 : (0 <= n)) (PreH14 : (n <= 50000)) (PreH15 : (0 <= left)) (PreH16 : (left < right)) (PreH17 : (right < n)) (PreH18 : (PointFlatModel flat )) (PreH19 : (((@Zlength Z) (flat)) = (2 * n ))) (PreH20 : ((-10000) <= gx)) (PreH21 : (gx <= 10000)) (PreH22 : ((-10000) <= gy)) (PreH23 : (gy <= 10000)) (PreH24 : ((@Forall Z) (Z.le ((-10000))) flat )) (PreH25 : ((@Forall Z) (Z.ge (10000)) flat )) (PreH26 : (((@Zlength point) (pts_l)) = n)) (PreH27 : (FlatPoints flat pts_l )) (PreH28 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH29 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH30 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH31 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )),
  (IntArray.full coords (2 * n ) flat_out_3 )
|--
  EX (flat_out_4: (@list Z))  (pts_out_4: (@list point)) ,
  “ (FlatPoints flat_out_4 pts_out_4 ) ”
  &&  “ (PointRangeSortResult (mk_point (gx) (gy)) flat pts_out_4 left right ) ”
  &&  (IntArray.full coords (2 * n ) flat_out_4 )
) \/
(
forall (flat: (@list Z)) (n: Z) (left: Z) (right: Z) (gx: Z) (gy: Z) (pts_l: (@list point)) (retval: Z) (flat_out: (@list Z)) (pts_out: (@list point)) (flat_out_2: (@list Z)) (pts_out_2: (@list point)) (flat_out_3: (@list Z)) (pts_out_3: (@list point))  (PreH1 : (FlatPoints flat_out_3 pts_out_3 )) (PreH2 : (PointRangeSortResult (mk_point (gx) (gy)) flat_out_2 pts_out_3 (retval + 1 ) right )) (PreH3 : (retval < right)) (PreH4 : (FlatPoints flat_out_2 pts_out_2 )) (PreH5 : (PointRangeSortResult (mk_point (gx) (gy)) flat_out pts_out_2 left (retval - 1 ) )) (PreH6 : (retval > left)) (PreH7 : (left <= retval)) (PreH8 : (retval <= right)) (PreH9 : (FlatPoints flat_out pts_out )) (PreH10 : (PointPermutation pts_l pts_out )) (PreH11 : (PointSameOutsideRange pts_l pts_out left right )) (PreH12 : (PointPartitionedAt (mk_point (gx) (gy)) pts_out left right retval )) (PreH13 : (0 <= n)) (PreH14 : (n <= 50000)) (PreH15 : (0 <= left)) (PreH16 : (left < right)) (PreH17 : (right < n)) (PreH18 : (PointFlatModel flat )) (PreH19 : (((@Zlength Z) (flat)) = (2 * n ))) (PreH20 : ((-10000) <= gx)) (PreH21 : (gx <= 10000)) (PreH22 : ((-10000) <= gy)) (PreH23 : (gy <= 10000)) (PreH24 : ((@Forall Z) (Z.le ((-10000))) flat )) (PreH25 : ((@Forall Z) (Z.ge (10000)) flat )) (PreH26 : (((@Zlength point) (pts_l)) = n)) (PreH27 : (FlatPoints flat pts_l )) (PreH28 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH29 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH30 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH31 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )),
  TT && emp 
|--
  EX (pts_out_4: (@list point)) ,
  “ (FlatPoints flat_out_3 pts_out_4 ) ”
  &&  “ (PointRangeSortResult (mk_point (gx) (gy)) flat pts_out_4 left right ) ”
  &&  emp
).

Definition quicksort_points_range_return_wit_2 :=
(
forall (flat: (@list Z)) (coords: Z) (n: Z) (left: Z) (right: Z) (gx: Z) (gy: Z) (pts_l: (@list point)) (retval: Z) (flat_out: (@list Z)) (pts_out: (@list point)) (flat_out_2: (@list Z)) (pts_out_2: (@list point))  (PreH1 : (FlatPoints flat_out_2 pts_out_2 )) (PreH2 : (PointRangeSortResult (mk_point (gx) (gy)) flat_out pts_out_2 (retval + 1 ) right )) (PreH3 : (retval < right)) (PreH4 : (retval <= left)) (PreH5 : (left <= retval)) (PreH6 : (retval <= right)) (PreH7 : (FlatPoints flat_out pts_out )) (PreH8 : (PointPermutation pts_l pts_out )) (PreH9 : (PointSameOutsideRange pts_l pts_out left right )) (PreH10 : (PointPartitionedAt (mk_point (gx) (gy)) pts_out left right retval )) (PreH11 : (0 <= n)) (PreH12 : (n <= 50000)) (PreH13 : (0 <= left)) (PreH14 : (left < right)) (PreH15 : (right < n)) (PreH16 : (PointFlatModel flat )) (PreH17 : (((@Zlength Z) (flat)) = (2 * n ))) (PreH18 : ((-10000) <= gx)) (PreH19 : (gx <= 10000)) (PreH20 : ((-10000) <= gy)) (PreH21 : (gy <= 10000)) (PreH22 : ((@Forall Z) (Z.le ((-10000))) flat )) (PreH23 : ((@Forall Z) (Z.ge (10000)) flat )) (PreH24 : (((@Zlength point) (pts_l)) = n)) (PreH25 : (FlatPoints flat pts_l )) (PreH26 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH27 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH28 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH29 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )),
  (IntArray.full coords (2 * n ) flat_out_2 )
|--
  EX (flat_out_3: (@list Z))  (pts_out_3: (@list point)) ,
  “ (FlatPoints flat_out_3 pts_out_3 ) ”
  &&  “ (PointRangeSortResult (mk_point (gx) (gy)) flat pts_out_3 left right ) ”
  &&  (IntArray.full coords (2 * n ) flat_out_3 )
) \/
(
forall (flat: (@list Z)) (n: Z) (left: Z) (right: Z) (gx: Z) (gy: Z) (pts_l: (@list point)) (retval: Z) (flat_out: (@list Z)) (pts_out: (@list point)) (flat_out_2: (@list Z)) (pts_out_2: (@list point))  (PreH1 : (FlatPoints flat_out_2 pts_out_2 )) (PreH2 : (PointRangeSortResult (mk_point (gx) (gy)) flat_out pts_out_2 (retval + 1 ) right )) (PreH3 : (retval < right)) (PreH4 : (retval <= left)) (PreH5 : (left <= retval)) (PreH6 : (retval <= right)) (PreH7 : (FlatPoints flat_out pts_out )) (PreH8 : (PointPermutation pts_l pts_out )) (PreH9 : (PointSameOutsideRange pts_l pts_out left right )) (PreH10 : (PointPartitionedAt (mk_point (gx) (gy)) pts_out left right retval )) (PreH11 : (0 <= n)) (PreH12 : (n <= 50000)) (PreH13 : (0 <= left)) (PreH14 : (left < right)) (PreH15 : (right < n)) (PreH16 : (PointFlatModel flat )) (PreH17 : (((@Zlength Z) (flat)) = (2 * n ))) (PreH18 : ((-10000) <= gx)) (PreH19 : (gx <= 10000)) (PreH20 : ((-10000) <= gy)) (PreH21 : (gy <= 10000)) (PreH22 : ((@Forall Z) (Z.le ((-10000))) flat )) (PreH23 : ((@Forall Z) (Z.ge (10000)) flat )) (PreH24 : (((@Zlength point) (pts_l)) = n)) (PreH25 : (FlatPoints flat pts_l )) (PreH26 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH27 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH28 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH29 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )),
  TT && emp 
|--
  EX (pts_out_3: (@list point)) ,
  “ (FlatPoints flat_out_2 pts_out_3 ) ”
  &&  “ (PointRangeSortResult (mk_point (gx) (gy)) flat pts_out_3 left right ) ”
  &&  emp
).

Definition quicksort_points_range_return_wit_3 :=
(
forall (flat: (@list Z)) (coords: Z) (n: Z) (left: Z) (right: Z) (gx: Z) (gy: Z) (pts_l: (@list point)) (retval: Z) (flat_out: (@list Z)) (pts_out: (@list point)) (flat_out_2: (@list Z)) (pts_out_2: (@list point))  (PreH1 : (retval >= right)) (PreH2 : (FlatPoints flat_out_2 pts_out_2 )) (PreH3 : (PointRangeSortResult (mk_point (gx) (gy)) flat_out pts_out_2 left (retval - 1 ) )) (PreH4 : (retval > left)) (PreH5 : (left <= retval)) (PreH6 : (retval <= right)) (PreH7 : (FlatPoints flat_out pts_out )) (PreH8 : (PointPermutation pts_l pts_out )) (PreH9 : (PointSameOutsideRange pts_l pts_out left right )) (PreH10 : (PointPartitionedAt (mk_point (gx) (gy)) pts_out left right retval )) (PreH11 : (0 <= n)) (PreH12 : (n <= 50000)) (PreH13 : (0 <= left)) (PreH14 : (left < right)) (PreH15 : (right < n)) (PreH16 : (PointFlatModel flat )) (PreH17 : (((@Zlength Z) (flat)) = (2 * n ))) (PreH18 : ((-10000) <= gx)) (PreH19 : (gx <= 10000)) (PreH20 : ((-10000) <= gy)) (PreH21 : (gy <= 10000)) (PreH22 : ((@Forall Z) (Z.le ((-10000))) flat )) (PreH23 : ((@Forall Z) (Z.ge (10000)) flat )) (PreH24 : (((@Zlength point) (pts_l)) = n)) (PreH25 : (FlatPoints flat pts_l )) (PreH26 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH27 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH28 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH29 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )),
  (IntArray.full coords (2 * n ) flat_out_2 )
|--
  EX (flat_out_3: (@list Z))  (pts_out_3: (@list point)) ,
  “ (FlatPoints flat_out_3 pts_out_3 ) ”
  &&  “ (PointRangeSortResult (mk_point (gx) (gy)) flat pts_out_3 left right ) ”
  &&  (IntArray.full coords (2 * n ) flat_out_3 )
) \/
(
forall (flat: (@list Z)) (n: Z) (left: Z) (right: Z) (gx: Z) (gy: Z) (pts_l: (@list point)) (retval: Z) (flat_out: (@list Z)) (pts_out: (@list point)) (flat_out_2: (@list Z)) (pts_out_2: (@list point))  (PreH1 : (retval >= right)) (PreH2 : (FlatPoints flat_out_2 pts_out_2 )) (PreH3 : (PointRangeSortResult (mk_point (gx) (gy)) flat_out pts_out_2 left (retval - 1 ) )) (PreH4 : (retval > left)) (PreH5 : (left <= retval)) (PreH6 : (retval <= right)) (PreH7 : (FlatPoints flat_out pts_out )) (PreH8 : (PointPermutation pts_l pts_out )) (PreH9 : (PointSameOutsideRange pts_l pts_out left right )) (PreH10 : (PointPartitionedAt (mk_point (gx) (gy)) pts_out left right retval )) (PreH11 : (0 <= n)) (PreH12 : (n <= 50000)) (PreH13 : (0 <= left)) (PreH14 : (left < right)) (PreH15 : (right < n)) (PreH16 : (PointFlatModel flat )) (PreH17 : (((@Zlength Z) (flat)) = (2 * n ))) (PreH18 : ((-10000) <= gx)) (PreH19 : (gx <= 10000)) (PreH20 : ((-10000) <= gy)) (PreH21 : (gy <= 10000)) (PreH22 : ((@Forall Z) (Z.le ((-10000))) flat )) (PreH23 : ((@Forall Z) (Z.ge (10000)) flat )) (PreH24 : (((@Zlength point) (pts_l)) = n)) (PreH25 : (FlatPoints flat pts_l )) (PreH26 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH27 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH28 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH29 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )),
  TT && emp 
|--
  EX (pts_out_3: (@list point)) ,
  “ (FlatPoints flat_out_2 pts_out_3 ) ”
  &&  “ (PointRangeSortResult (mk_point (gx) (gy)) flat pts_out_3 left right ) ”
  &&  emp
).

Definition quicksort_points_range_return_wit_4 :=
(
forall (flat: (@list Z)) (coords: Z) (n: Z) (left: Z) (right: Z) (gx: Z) (gy: Z)  (PreH1 : (left >= right)) (PreH2 : (0 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= left)) (PreH5 : ((-1) <= right)) (PreH6 : (right < n)) (PreH7 : (PointFlatModel flat )) (PreH8 : (((@Zlength Z) (flat)) = (2 * n ))) (PreH9 : ((-10000) <= gx)) (PreH10 : (gx <= 10000)) (PreH11 : ((-10000) <= gy)) (PreH12 : (gy <= 10000)) (PreH13 : ((@Forall Z) (Z.le ((-10000))) flat )) (PreH14 : ((@Forall Z) (Z.ge (10000)) flat )),
  (IntArray.full coords (2 * n ) flat )
|--
  EX (flat_out: (@list Z))  (pts_out: (@list point)) ,
  “ (FlatPoints flat_out pts_out ) ”
  &&  “ (PointRangeSortResult (mk_point (gx) (gy)) flat pts_out left right ) ”
  &&  (IntArray.full coords (2 * n ) flat_out )
) \/
(
forall (flat: (@list Z)) (n: Z) (left: Z) (right: Z) (gx: Z) (gy: Z)  (PreH1 : (left >= right)) (PreH2 : (0 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= left)) (PreH5 : ((-1) <= right)) (PreH6 : (right < n)) (PreH7 : (PointFlatModel flat )) (PreH8 : (((@Zlength Z) (flat)) = (2 * n ))) (PreH9 : ((-10000) <= gx)) (PreH10 : (gx <= 10000)) (PreH11 : ((-10000) <= gy)) (PreH12 : (gy <= 10000)) (PreH13 : ((@Forall Z) (Z.le ((-10000))) flat )) (PreH14 : ((@Forall Z) (Z.ge (10000)) flat )),
  TT && emp 
|--
  EX (pts_out: (@list point)) ,
  “ (FlatPoints flat pts_out ) ”
  &&  “ (PointRangeSortResult (mk_point (gx) (gy)) flat pts_out left right ) ”
  &&  emp
).

Definition quicksort_points_range_partial_solve_wit_1 :=
forall (flat: (@list Z)) (coords: Z) (n: Z) (left: Z) (right: Z) (gx: Z) (gy: Z) (pts_l: (@list point))  (PreH1 : (0 <= n)) (PreH2 : (n <= 50000)) (PreH3 : (0 <= left)) (PreH4 : (left < right)) (PreH5 : (right < n)) (PreH6 : (PointFlatModel flat )) (PreH7 : (((@Zlength Z) (flat)) = (2 * n ))) (PreH8 : ((-10000) <= gx)) (PreH9 : (gx <= 10000)) (PreH10 : ((-10000) <= gy)) (PreH11 : (gy <= 10000)) (PreH12 : ((@Forall Z) (Z.le ((-10000))) flat )) (PreH13 : ((@Forall Z) (Z.ge (10000)) flat )) (PreH14 : (((@Zlength point) (pts_l)) = n)) (PreH15 : (FlatPoints flat pts_l )) (PreH16 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH17 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH18 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH19 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )),
  (IntArray.full coords (2 * n ) flat )
|--
  “ (0 <= left) ”
  &&  “ (left <= right) ”
  &&  “ (right < n) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (((@Zlength point) (pts_l)) = n) ”
  &&  “ (FlatPoints flat pts_l ) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) ) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) ) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= left) ”
  &&  “ (left < right) ”
  &&  “ (right < n) ”
  &&  “ (PointFlatModel flat ) ”
  &&  “ (((@Zlength Z) (flat)) = (2 * n )) ”
  &&  “ ((-10000) <= gx) ”
  &&  “ (gx <= 10000) ”
  &&  “ ((-10000) <= gy) ”
  &&  “ (gy <= 10000) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) flat ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) flat ) ”
  &&  “ (((@Zlength point) (pts_l)) = n) ”
  &&  “ (FlatPoints flat pts_l ) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) ) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) ) ”
  &&  (IntArray.full coords (2 * n ) flat )
.

Definition quicksort_points_range_partial_solve_wit_2_pure :=
(
forall (flat: (@list Z)) (coords: Z) (n: Z) (left: Z) (right: Z) (gx: Z) (gy: Z) (pts_l: (@list point)) (retval: Z) (flat_out: (@list Z)) (pts_out: (@list point))  (PreH1 : (retval > left)) (PreH2 : (left <= retval)) (PreH3 : (retval <= right)) (PreH4 : (FlatPoints flat_out pts_out )) (PreH5 : (PointPermutation pts_l pts_out )) (PreH6 : (PointSameOutsideRange pts_l pts_out left right )) (PreH7 : (PointPartitionedAt (mk_point (gx) (gy)) pts_out left right retval )) (PreH8 : (0 <= n)) (PreH9 : (n <= 50000)) (PreH10 : (0 <= left)) (PreH11 : (left < right)) (PreH12 : (right < n)) (PreH13 : (PointFlatModel flat )) (PreH14 : (((@Zlength Z) (flat)) = (2 * n ))) (PreH15 : ((-10000) <= gx)) (PreH16 : (gx <= 10000)) (PreH17 : ((-10000) <= gy)) (PreH18 : (gy <= 10000)) (PreH19 : ((@Forall Z) (Z.le ((-10000))) flat )) (PreH20 : ((@Forall Z) (Z.ge (10000)) flat )) (PreH21 : (((@Zlength point) (pts_l)) = n)) (PreH22 : (FlatPoints flat pts_l )) (PreH23 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH24 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH25 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH26 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )),
  (IntArray.full coords (2 * n ) flat_out )
  **  ((( &( "p" ) )) # Int  |-> retval)
  **  ((( &( "coords" ) )) # Ptr  |-> coords)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
|--
  “ ((@Forall Z) (Z.ge (10000)) flat_out ) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) flat_out ) ”
  &&  “ (((@Zlength Z) (flat_out)) = (2 * n )) ”
  &&  “ (PointFlatModel flat_out ) ”
) \/
(
forall (flat: (@list Z)) (coords: Z) (n: Z) (left: Z) (right: Z) (gx: Z) (gy: Z) (pts_l: (@list point)) (retval: Z) (flat_out: (@list Z)) (pts_out: (@list point))  (PreH1 : (gy <= INT_MAX)) (PreH2 : (gx <= INT_MAX)) (PreH3 : (right <= INT_MAX)) (PreH4 : (left <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (retval <= INT_MAX)) (PreH7 : (gy >= INT_MIN)) (PreH8 : (gx >= INT_MIN)) (PreH9 : (right >= INT_MIN)) (PreH10 : (left >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (retval >= INT_MIN)) (PreH13 : (retval > left)) (PreH14 : (left <= retval)) (PreH15 : (retval <= right)) (PreH16 : (FlatPoints flat_out pts_out )) (PreH17 : (PointPermutation pts_l pts_out )) (PreH18 : (PointSameOutsideRange pts_l pts_out left right )) (PreH19 : (PointPartitionedAt (mk_point (gx) (gy)) pts_out left right retval )) (PreH20 : (0 <= n)) (PreH21 : (n <= 50000)) (PreH22 : (0 <= left)) (PreH23 : (left < right)) (PreH24 : (right < n)) (PreH25 : (PointFlatModel flat )) (PreH26 : (((@Zlength Z) (flat)) = (2 * n ))) (PreH27 : ((-10000) <= gx)) (PreH28 : (gx <= 10000)) (PreH29 : ((-10000) <= gy)) (PreH30 : (gy <= 10000)) (PreH31 : ((@Forall Z) (Z.le ((-10000))) flat )) (PreH32 : ((@Forall Z) (Z.ge (10000)) flat )) (PreH33 : (((@Zlength point) (pts_l)) = n)) (PreH34 : (FlatPoints flat pts_l )) (PreH35 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH36 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH37 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH38 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )),
  (IntArray.full coords (2 * n ) flat_out )
  **  ((( &( "p" ) )) # Int  |-> retval)
  **  ((( &( "coords" ) )) # Ptr  |-> coords)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
|--
  “ (PointFlatModel flat_out ) ”
  &&  “ (((@Zlength Z) (flat_out)) = (2 * n )) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) flat_out ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) flat_out ) ”
).

Definition quicksort_points_range_partial_solve_wit_2_pure_split_goal_1 :=
forall (flat: (@list Z)) (coords: Z) (n: Z) (left: Z) (right: Z) (gx: Z) (gy: Z) (pts_l: (@list point)) (retval: Z) (flat_out: (@list Z)) (pts_out: (@list point))  (PreH1 : (gy <= INT_MAX)) (PreH2 : (gx <= INT_MAX)) (PreH3 : (right <= INT_MAX)) (PreH4 : (left <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (retval <= INT_MAX)) (PreH7 : (gy >= INT_MIN)) (PreH8 : (gx >= INT_MIN)) (PreH9 : (right >= INT_MIN)) (PreH10 : (left >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (retval >= INT_MIN)) (PreH13 : (retval > left)) (PreH14 : (left <= retval)) (PreH15 : (retval <= right)) (PreH16 : (FlatPoints flat_out pts_out )) (PreH17 : (PointPermutation pts_l pts_out )) (PreH18 : (PointSameOutsideRange pts_l pts_out left right )) (PreH19 : (PointPartitionedAt (mk_point (gx) (gy)) pts_out left right retval )) (PreH20 : (0 <= n)) (PreH21 : (n <= 50000)) (PreH22 : (0 <= left)) (PreH23 : (left < right)) (PreH24 : (right < n)) (PreH25 : (PointFlatModel flat )) (PreH26 : (((@Zlength Z) (flat)) = (2 * n ))) (PreH27 : ((-10000) <= gx)) (PreH28 : (gx <= 10000)) (PreH29 : ((-10000) <= gy)) (PreH30 : (gy <= 10000)) (PreH31 : ((@Forall Z) (Z.le ((-10000))) flat )) (PreH32 : ((@Forall Z) (Z.ge (10000)) flat )) (PreH33 : (((@Zlength point) (pts_l)) = n)) (PreH34 : (FlatPoints flat pts_l )) (PreH35 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH36 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH37 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH38 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )),
  (IntArray.full coords (2 * n ) flat_out )
  **  ((( &( "p" ) )) # Int  |-> retval)
  **  ((( &( "coords" ) )) # Ptr  |-> coords)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
|--
  “ (PointFlatModel flat_out ) ”
.

Definition quicksort_points_range_partial_solve_wit_2_pure_split_goal_2 :=
forall (flat: (@list Z)) (coords: Z) (n: Z) (left: Z) (right: Z) (gx: Z) (gy: Z) (pts_l: (@list point)) (retval: Z) (flat_out: (@list Z)) (pts_out: (@list point))  (PreH1 : (gy <= INT_MAX)) (PreH2 : (gx <= INT_MAX)) (PreH3 : (right <= INT_MAX)) (PreH4 : (left <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (retval <= INT_MAX)) (PreH7 : (gy >= INT_MIN)) (PreH8 : (gx >= INT_MIN)) (PreH9 : (right >= INT_MIN)) (PreH10 : (left >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (retval >= INT_MIN)) (PreH13 : (retval > left)) (PreH14 : (left <= retval)) (PreH15 : (retval <= right)) (PreH16 : (FlatPoints flat_out pts_out )) (PreH17 : (PointPermutation pts_l pts_out )) (PreH18 : (PointSameOutsideRange pts_l pts_out left right )) (PreH19 : (PointPartitionedAt (mk_point (gx) (gy)) pts_out left right retval )) (PreH20 : (0 <= n)) (PreH21 : (n <= 50000)) (PreH22 : (0 <= left)) (PreH23 : (left < right)) (PreH24 : (right < n)) (PreH25 : (PointFlatModel flat )) (PreH26 : (((@Zlength Z) (flat)) = (2 * n ))) (PreH27 : ((-10000) <= gx)) (PreH28 : (gx <= 10000)) (PreH29 : ((-10000) <= gy)) (PreH30 : (gy <= 10000)) (PreH31 : ((@Forall Z) (Z.le ((-10000))) flat )) (PreH32 : ((@Forall Z) (Z.ge (10000)) flat )) (PreH33 : (((@Zlength point) (pts_l)) = n)) (PreH34 : (FlatPoints flat pts_l )) (PreH35 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH36 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH37 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH38 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )),
  (IntArray.full coords (2 * n ) flat_out )
  **  ((( &( "p" ) )) # Int  |-> retval)
  **  ((( &( "coords" ) )) # Ptr  |-> coords)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
|--
  “ (((@Zlength Z) (flat_out)) = (2 * n )) ”
.

Definition quicksort_points_range_partial_solve_wit_2_pure_split_goal_3 :=
forall (flat: (@list Z)) (coords: Z) (n: Z) (left: Z) (right: Z) (gx: Z) (gy: Z) (pts_l: (@list point)) (retval: Z) (flat_out: (@list Z)) (pts_out: (@list point))  (PreH1 : (gy <= INT_MAX)) (PreH2 : (gx <= INT_MAX)) (PreH3 : (right <= INT_MAX)) (PreH4 : (left <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (retval <= INT_MAX)) (PreH7 : (gy >= INT_MIN)) (PreH8 : (gx >= INT_MIN)) (PreH9 : (right >= INT_MIN)) (PreH10 : (left >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (retval >= INT_MIN)) (PreH13 : (retval > left)) (PreH14 : (left <= retval)) (PreH15 : (retval <= right)) (PreH16 : (FlatPoints flat_out pts_out )) (PreH17 : (PointPermutation pts_l pts_out )) (PreH18 : (PointSameOutsideRange pts_l pts_out left right )) (PreH19 : (PointPartitionedAt (mk_point (gx) (gy)) pts_out left right retval )) (PreH20 : (0 <= n)) (PreH21 : (n <= 50000)) (PreH22 : (0 <= left)) (PreH23 : (left < right)) (PreH24 : (right < n)) (PreH25 : (PointFlatModel flat )) (PreH26 : (((@Zlength Z) (flat)) = (2 * n ))) (PreH27 : ((-10000) <= gx)) (PreH28 : (gx <= 10000)) (PreH29 : ((-10000) <= gy)) (PreH30 : (gy <= 10000)) (PreH31 : ((@Forall Z) (Z.le ((-10000))) flat )) (PreH32 : ((@Forall Z) (Z.ge (10000)) flat )) (PreH33 : (((@Zlength point) (pts_l)) = n)) (PreH34 : (FlatPoints flat pts_l )) (PreH35 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH36 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH37 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH38 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )),
  (IntArray.full coords (2 * n ) flat_out )
  **  ((( &( "p" ) )) # Int  |-> retval)
  **  ((( &( "coords" ) )) # Ptr  |-> coords)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
|--
  “ ((@Forall Z) (Z.le ((-10000))) flat_out ) ”
.

Definition quicksort_points_range_partial_solve_wit_2_pure_split_goal_4 :=
forall (flat: (@list Z)) (coords: Z) (n: Z) (left: Z) (right: Z) (gx: Z) (gy: Z) (pts_l: (@list point)) (retval: Z) (flat_out: (@list Z)) (pts_out: (@list point))  (PreH1 : (gy <= INT_MAX)) (PreH2 : (gx <= INT_MAX)) (PreH3 : (right <= INT_MAX)) (PreH4 : (left <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (retval <= INT_MAX)) (PreH7 : (gy >= INT_MIN)) (PreH8 : (gx >= INT_MIN)) (PreH9 : (right >= INT_MIN)) (PreH10 : (left >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (retval >= INT_MIN)) (PreH13 : (retval > left)) (PreH14 : (left <= retval)) (PreH15 : (retval <= right)) (PreH16 : (FlatPoints flat_out pts_out )) (PreH17 : (PointPermutation pts_l pts_out )) (PreH18 : (PointSameOutsideRange pts_l pts_out left right )) (PreH19 : (PointPartitionedAt (mk_point (gx) (gy)) pts_out left right retval )) (PreH20 : (0 <= n)) (PreH21 : (n <= 50000)) (PreH22 : (0 <= left)) (PreH23 : (left < right)) (PreH24 : (right < n)) (PreH25 : (PointFlatModel flat )) (PreH26 : (((@Zlength Z) (flat)) = (2 * n ))) (PreH27 : ((-10000) <= gx)) (PreH28 : (gx <= 10000)) (PreH29 : ((-10000) <= gy)) (PreH30 : (gy <= 10000)) (PreH31 : ((@Forall Z) (Z.le ((-10000))) flat )) (PreH32 : ((@Forall Z) (Z.ge (10000)) flat )) (PreH33 : (((@Zlength point) (pts_l)) = n)) (PreH34 : (FlatPoints flat pts_l )) (PreH35 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH36 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH37 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH38 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )),
  (IntArray.full coords (2 * n ) flat_out )
  **  ((( &( "p" ) )) # Int  |-> retval)
  **  ((( &( "coords" ) )) # Ptr  |-> coords)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
|--
  “ ((@Forall Z) (Z.ge (10000)) flat_out ) ”
.

Definition quicksort_points_range_partial_solve_wit_2_aux :=
forall (flat: (@list Z)) (coords: Z) (n: Z) (left: Z) (right: Z) (gx: Z) (gy: Z) (pts_l: (@list point)) (retval: Z) (flat_out: (@list Z)) (pts_out: (@list point))  (PreH1 : (retval > left)) (PreH2 : (left <= retval)) (PreH3 : (retval <= right)) (PreH4 : (FlatPoints flat_out pts_out )) (PreH5 : (PointPermutation pts_l pts_out )) (PreH6 : (PointSameOutsideRange pts_l pts_out left right )) (PreH7 : (PointPartitionedAt (mk_point (gx) (gy)) pts_out left right retval )) (PreH8 : (0 <= n)) (PreH9 : (n <= 50000)) (PreH10 : (0 <= left)) (PreH11 : (left < right)) (PreH12 : (right < n)) (PreH13 : (PointFlatModel flat )) (PreH14 : (((@Zlength Z) (flat)) = (2 * n ))) (PreH15 : ((-10000) <= gx)) (PreH16 : (gx <= 10000)) (PreH17 : ((-10000) <= gy)) (PreH18 : (gy <= 10000)) (PreH19 : ((@Forall Z) (Z.le ((-10000))) flat )) (PreH20 : ((@Forall Z) (Z.ge (10000)) flat )) (PreH21 : (((@Zlength point) (pts_l)) = n)) (PreH22 : (FlatPoints flat pts_l )) (PreH23 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH24 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH25 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH26 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )),
  (IntArray.full coords (2 * n ) flat_out )
|--
  “ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= left) ”
  &&  “ ((-1) <= (retval - 1 )) ”
  &&  “ ((retval - 1 ) < n) ”
  &&  “ (PointFlatModel flat_out ) ”
  &&  “ (((@Zlength Z) (flat_out)) = (2 * n )) ”
  &&  “ ((-10000) <= gx) ”
  &&  “ (gx <= 10000) ”
  &&  “ ((-10000) <= gy) ”
  &&  “ (gy <= 10000) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) flat_out ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) flat_out ) ”
  &&  “ (retval > left) ”
  &&  “ (left <= retval) ”
  &&  “ (retval <= right) ”
  &&  “ (FlatPoints flat_out pts_out ) ”
  &&  “ (PointPermutation pts_l pts_out ) ”
  &&  “ (PointSameOutsideRange pts_l pts_out left right ) ”
  &&  “ (PointPartitionedAt (mk_point (gx) (gy)) pts_out left right retval ) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= left) ”
  &&  “ (left < right) ”
  &&  “ (right < n) ”
  &&  “ (PointFlatModel flat ) ”
  &&  “ (((@Zlength Z) (flat)) = (2 * n )) ”
  &&  “ ((-10000) <= gx) ”
  &&  “ (gx <= 10000) ”
  &&  “ ((-10000) <= gy) ”
  &&  “ (gy <= 10000) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) flat ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) flat ) ”
  &&  “ (((@Zlength point) (pts_l)) = n) ”
  &&  “ (FlatPoints flat pts_l ) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) ) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) ) ”
  &&  (IntArray.full coords (2 * n ) flat_out )
.

Definition quicksort_points_range_partial_solve_wit_2 := quicksort_points_range_partial_solve_wit_2_pure -> quicksort_points_range_partial_solve_wit_2_aux.

Definition quicksort_points_range_partial_solve_wit_3_pure :=
(
forall (flat: (@list Z)) (coords: Z) (n: Z) (left: Z) (right: Z) (gx: Z) (gy: Z) (pts_l: (@list point)) (retval: Z) (flat_out: (@list Z)) (pts_out: (@list point)) (flat_out_2: (@list Z)) (pts_out_2: (@list point))  (PreH1 : (retval < right)) (PreH2 : (FlatPoints flat_out_2 pts_out_2 )) (PreH3 : (PointRangeSortResult (mk_point (gx) (gy)) flat_out pts_out_2 left (retval - 1 ) )) (PreH4 : (retval > left)) (PreH5 : (left <= retval)) (PreH6 : (retval <= right)) (PreH7 : (FlatPoints flat_out pts_out )) (PreH8 : (PointPermutation pts_l pts_out )) (PreH9 : (PointSameOutsideRange pts_l pts_out left right )) (PreH10 : (PointPartitionedAt (mk_point (gx) (gy)) pts_out left right retval )) (PreH11 : (0 <= n)) (PreH12 : (n <= 50000)) (PreH13 : (0 <= left)) (PreH14 : (left < right)) (PreH15 : (right < n)) (PreH16 : (PointFlatModel flat )) (PreH17 : (((@Zlength Z) (flat)) = (2 * n ))) (PreH18 : ((-10000) <= gx)) (PreH19 : (gx <= 10000)) (PreH20 : ((-10000) <= gy)) (PreH21 : (gy <= 10000)) (PreH22 : ((@Forall Z) (Z.le ((-10000))) flat )) (PreH23 : ((@Forall Z) (Z.ge (10000)) flat )) (PreH24 : (((@Zlength point) (pts_l)) = n)) (PreH25 : (FlatPoints flat pts_l )) (PreH26 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH27 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH28 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH29 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )),
  (IntArray.full coords (2 * n ) flat_out_2 )
  **  ((( &( "p" ) )) # Int  |-> retval)
  **  ((( &( "coords" ) )) # Ptr  |-> coords)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
|--
  “ ((@Forall Z) (Z.ge (10000)) flat_out_2 ) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) flat_out_2 ) ”
  &&  “ (((@Zlength Z) (flat_out_2)) = (2 * n )) ”
  &&  “ (PointFlatModel flat_out_2 ) ”
) \/
(
forall (flat: (@list Z)) (coords: Z) (n: Z) (left: Z) (right: Z) (gx: Z) (gy: Z) (pts_l: (@list point)) (retval: Z) (flat_out: (@list Z)) (pts_out: (@list point)) (flat_out_2: (@list Z)) (pts_out_2: (@list point))  (PreH1 : (gy <= INT_MAX)) (PreH2 : (gx <= INT_MAX)) (PreH3 : (right <= INT_MAX)) (PreH4 : (left <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (retval <= INT_MAX)) (PreH7 : (gy >= INT_MIN)) (PreH8 : (gx >= INT_MIN)) (PreH9 : (right >= INT_MIN)) (PreH10 : (left >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (retval >= INT_MIN)) (PreH13 : (retval < right)) (PreH14 : (FlatPoints flat_out_2 pts_out_2 )) (PreH15 : (PointRangeSortResult (mk_point (gx) (gy)) flat_out pts_out_2 left (retval - 1 ) )) (PreH16 : (retval > left)) (PreH17 : (left <= retval)) (PreH18 : (retval <= right)) (PreH19 : (FlatPoints flat_out pts_out )) (PreH20 : (PointPermutation pts_l pts_out )) (PreH21 : (PointSameOutsideRange pts_l pts_out left right )) (PreH22 : (PointPartitionedAt (mk_point (gx) (gy)) pts_out left right retval )) (PreH23 : (0 <= n)) (PreH24 : (n <= 50000)) (PreH25 : (0 <= left)) (PreH26 : (left < right)) (PreH27 : (right < n)) (PreH28 : (PointFlatModel flat )) (PreH29 : (((@Zlength Z) (flat)) = (2 * n ))) (PreH30 : ((-10000) <= gx)) (PreH31 : (gx <= 10000)) (PreH32 : ((-10000) <= gy)) (PreH33 : (gy <= 10000)) (PreH34 : ((@Forall Z) (Z.le ((-10000))) flat )) (PreH35 : ((@Forall Z) (Z.ge (10000)) flat )) (PreH36 : (((@Zlength point) (pts_l)) = n)) (PreH37 : (FlatPoints flat pts_l )) (PreH38 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH39 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH40 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH41 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )),
  (IntArray.full coords (2 * n ) flat_out_2 )
  **  ((( &( "p" ) )) # Int  |-> retval)
  **  ((( &( "coords" ) )) # Ptr  |-> coords)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
|--
  “ (PointFlatModel flat_out_2 ) ”
  &&  “ (((@Zlength Z) (flat_out_2)) = (2 * n )) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) flat_out_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) flat_out_2 ) ”
).

Definition quicksort_points_range_partial_solve_wit_3_pure_split_goal_1 :=
forall (flat: (@list Z)) (coords: Z) (n: Z) (left: Z) (right: Z) (gx: Z) (gy: Z) (pts_l: (@list point)) (retval: Z) (flat_out: (@list Z)) (pts_out: (@list point)) (flat_out_2: (@list Z)) (pts_out_2: (@list point))  (PreH1 : (gy <= INT_MAX)) (PreH2 : (gx <= INT_MAX)) (PreH3 : (right <= INT_MAX)) (PreH4 : (left <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (retval <= INT_MAX)) (PreH7 : (gy >= INT_MIN)) (PreH8 : (gx >= INT_MIN)) (PreH9 : (right >= INT_MIN)) (PreH10 : (left >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (retval >= INT_MIN)) (PreH13 : (retval < right)) (PreH14 : (FlatPoints flat_out_2 pts_out_2 )) (PreH15 : (PointRangeSortResult (mk_point (gx) (gy)) flat_out pts_out_2 left (retval - 1 ) )) (PreH16 : (retval > left)) (PreH17 : (left <= retval)) (PreH18 : (retval <= right)) (PreH19 : (FlatPoints flat_out pts_out )) (PreH20 : (PointPermutation pts_l pts_out )) (PreH21 : (PointSameOutsideRange pts_l pts_out left right )) (PreH22 : (PointPartitionedAt (mk_point (gx) (gy)) pts_out left right retval )) (PreH23 : (0 <= n)) (PreH24 : (n <= 50000)) (PreH25 : (0 <= left)) (PreH26 : (left < right)) (PreH27 : (right < n)) (PreH28 : (PointFlatModel flat )) (PreH29 : (((@Zlength Z) (flat)) = (2 * n ))) (PreH30 : ((-10000) <= gx)) (PreH31 : (gx <= 10000)) (PreH32 : ((-10000) <= gy)) (PreH33 : (gy <= 10000)) (PreH34 : ((@Forall Z) (Z.le ((-10000))) flat )) (PreH35 : ((@Forall Z) (Z.ge (10000)) flat )) (PreH36 : (((@Zlength point) (pts_l)) = n)) (PreH37 : (FlatPoints flat pts_l )) (PreH38 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH39 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH40 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH41 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )),
  (IntArray.full coords (2 * n ) flat_out_2 )
  **  ((( &( "p" ) )) # Int  |-> retval)
  **  ((( &( "coords" ) )) # Ptr  |-> coords)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
|--
  “ (PointFlatModel flat_out_2 ) ”
.

Definition quicksort_points_range_partial_solve_wit_3_pure_split_goal_2 :=
forall (flat: (@list Z)) (coords: Z) (n: Z) (left: Z) (right: Z) (gx: Z) (gy: Z) (pts_l: (@list point)) (retval: Z) (flat_out: (@list Z)) (pts_out: (@list point)) (flat_out_2: (@list Z)) (pts_out_2: (@list point))  (PreH1 : (gy <= INT_MAX)) (PreH2 : (gx <= INT_MAX)) (PreH3 : (right <= INT_MAX)) (PreH4 : (left <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (retval <= INT_MAX)) (PreH7 : (gy >= INT_MIN)) (PreH8 : (gx >= INT_MIN)) (PreH9 : (right >= INT_MIN)) (PreH10 : (left >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (retval >= INT_MIN)) (PreH13 : (retval < right)) (PreH14 : (FlatPoints flat_out_2 pts_out_2 )) (PreH15 : (PointRangeSortResult (mk_point (gx) (gy)) flat_out pts_out_2 left (retval - 1 ) )) (PreH16 : (retval > left)) (PreH17 : (left <= retval)) (PreH18 : (retval <= right)) (PreH19 : (FlatPoints flat_out pts_out )) (PreH20 : (PointPermutation pts_l pts_out )) (PreH21 : (PointSameOutsideRange pts_l pts_out left right )) (PreH22 : (PointPartitionedAt (mk_point (gx) (gy)) pts_out left right retval )) (PreH23 : (0 <= n)) (PreH24 : (n <= 50000)) (PreH25 : (0 <= left)) (PreH26 : (left < right)) (PreH27 : (right < n)) (PreH28 : (PointFlatModel flat )) (PreH29 : (((@Zlength Z) (flat)) = (2 * n ))) (PreH30 : ((-10000) <= gx)) (PreH31 : (gx <= 10000)) (PreH32 : ((-10000) <= gy)) (PreH33 : (gy <= 10000)) (PreH34 : ((@Forall Z) (Z.le ((-10000))) flat )) (PreH35 : ((@Forall Z) (Z.ge (10000)) flat )) (PreH36 : (((@Zlength point) (pts_l)) = n)) (PreH37 : (FlatPoints flat pts_l )) (PreH38 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH39 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH40 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH41 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )),
  (IntArray.full coords (2 * n ) flat_out_2 )
  **  ((( &( "p" ) )) # Int  |-> retval)
  **  ((( &( "coords" ) )) # Ptr  |-> coords)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
|--
  “ (((@Zlength Z) (flat_out_2)) = (2 * n )) ”
.

Definition quicksort_points_range_partial_solve_wit_3_pure_split_goal_3 :=
forall (flat: (@list Z)) (coords: Z) (n: Z) (left: Z) (right: Z) (gx: Z) (gy: Z) (pts_l: (@list point)) (retval: Z) (flat_out: (@list Z)) (pts_out: (@list point)) (flat_out_2: (@list Z)) (pts_out_2: (@list point))  (PreH1 : (gy <= INT_MAX)) (PreH2 : (gx <= INT_MAX)) (PreH3 : (right <= INT_MAX)) (PreH4 : (left <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (retval <= INT_MAX)) (PreH7 : (gy >= INT_MIN)) (PreH8 : (gx >= INT_MIN)) (PreH9 : (right >= INT_MIN)) (PreH10 : (left >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (retval >= INT_MIN)) (PreH13 : (retval < right)) (PreH14 : (FlatPoints flat_out_2 pts_out_2 )) (PreH15 : (PointRangeSortResult (mk_point (gx) (gy)) flat_out pts_out_2 left (retval - 1 ) )) (PreH16 : (retval > left)) (PreH17 : (left <= retval)) (PreH18 : (retval <= right)) (PreH19 : (FlatPoints flat_out pts_out )) (PreH20 : (PointPermutation pts_l pts_out )) (PreH21 : (PointSameOutsideRange pts_l pts_out left right )) (PreH22 : (PointPartitionedAt (mk_point (gx) (gy)) pts_out left right retval )) (PreH23 : (0 <= n)) (PreH24 : (n <= 50000)) (PreH25 : (0 <= left)) (PreH26 : (left < right)) (PreH27 : (right < n)) (PreH28 : (PointFlatModel flat )) (PreH29 : (((@Zlength Z) (flat)) = (2 * n ))) (PreH30 : ((-10000) <= gx)) (PreH31 : (gx <= 10000)) (PreH32 : ((-10000) <= gy)) (PreH33 : (gy <= 10000)) (PreH34 : ((@Forall Z) (Z.le ((-10000))) flat )) (PreH35 : ((@Forall Z) (Z.ge (10000)) flat )) (PreH36 : (((@Zlength point) (pts_l)) = n)) (PreH37 : (FlatPoints flat pts_l )) (PreH38 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH39 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH40 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH41 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )),
  (IntArray.full coords (2 * n ) flat_out_2 )
  **  ((( &( "p" ) )) # Int  |-> retval)
  **  ((( &( "coords" ) )) # Ptr  |-> coords)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
|--
  “ ((@Forall Z) (Z.le ((-10000))) flat_out_2 ) ”
.

Definition quicksort_points_range_partial_solve_wit_3_pure_split_goal_4 :=
forall (flat: (@list Z)) (coords: Z) (n: Z) (left: Z) (right: Z) (gx: Z) (gy: Z) (pts_l: (@list point)) (retval: Z) (flat_out: (@list Z)) (pts_out: (@list point)) (flat_out_2: (@list Z)) (pts_out_2: (@list point))  (PreH1 : (gy <= INT_MAX)) (PreH2 : (gx <= INT_MAX)) (PreH3 : (right <= INT_MAX)) (PreH4 : (left <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (retval <= INT_MAX)) (PreH7 : (gy >= INT_MIN)) (PreH8 : (gx >= INT_MIN)) (PreH9 : (right >= INT_MIN)) (PreH10 : (left >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (retval >= INT_MIN)) (PreH13 : (retval < right)) (PreH14 : (FlatPoints flat_out_2 pts_out_2 )) (PreH15 : (PointRangeSortResult (mk_point (gx) (gy)) flat_out pts_out_2 left (retval - 1 ) )) (PreH16 : (retval > left)) (PreH17 : (left <= retval)) (PreH18 : (retval <= right)) (PreH19 : (FlatPoints flat_out pts_out )) (PreH20 : (PointPermutation pts_l pts_out )) (PreH21 : (PointSameOutsideRange pts_l pts_out left right )) (PreH22 : (PointPartitionedAt (mk_point (gx) (gy)) pts_out left right retval )) (PreH23 : (0 <= n)) (PreH24 : (n <= 50000)) (PreH25 : (0 <= left)) (PreH26 : (left < right)) (PreH27 : (right < n)) (PreH28 : (PointFlatModel flat )) (PreH29 : (((@Zlength Z) (flat)) = (2 * n ))) (PreH30 : ((-10000) <= gx)) (PreH31 : (gx <= 10000)) (PreH32 : ((-10000) <= gy)) (PreH33 : (gy <= 10000)) (PreH34 : ((@Forall Z) (Z.le ((-10000))) flat )) (PreH35 : ((@Forall Z) (Z.ge (10000)) flat )) (PreH36 : (((@Zlength point) (pts_l)) = n)) (PreH37 : (FlatPoints flat pts_l )) (PreH38 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH39 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH40 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH41 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )),
  (IntArray.full coords (2 * n ) flat_out_2 )
  **  ((( &( "p" ) )) # Int  |-> retval)
  **  ((( &( "coords" ) )) # Ptr  |-> coords)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
|--
  “ ((@Forall Z) (Z.ge (10000)) flat_out_2 ) ”
.

Definition quicksort_points_range_partial_solve_wit_3_aux :=
forall (flat: (@list Z)) (coords: Z) (n: Z) (left: Z) (right: Z) (gx: Z) (gy: Z) (pts_l: (@list point)) (retval: Z) (flat_out: (@list Z)) (pts_out: (@list point)) (flat_out_2: (@list Z)) (pts_out_2: (@list point))  (PreH1 : (retval < right)) (PreH2 : (FlatPoints flat_out_2 pts_out_2 )) (PreH3 : (PointRangeSortResult (mk_point (gx) (gy)) flat_out pts_out_2 left (retval - 1 ) )) (PreH4 : (retval > left)) (PreH5 : (left <= retval)) (PreH6 : (retval <= right)) (PreH7 : (FlatPoints flat_out pts_out )) (PreH8 : (PointPermutation pts_l pts_out )) (PreH9 : (PointSameOutsideRange pts_l pts_out left right )) (PreH10 : (PointPartitionedAt (mk_point (gx) (gy)) pts_out left right retval )) (PreH11 : (0 <= n)) (PreH12 : (n <= 50000)) (PreH13 : (0 <= left)) (PreH14 : (left < right)) (PreH15 : (right < n)) (PreH16 : (PointFlatModel flat )) (PreH17 : (((@Zlength Z) (flat)) = (2 * n ))) (PreH18 : ((-10000) <= gx)) (PreH19 : (gx <= 10000)) (PreH20 : ((-10000) <= gy)) (PreH21 : (gy <= 10000)) (PreH22 : ((@Forall Z) (Z.le ((-10000))) flat )) (PreH23 : ((@Forall Z) (Z.ge (10000)) flat )) (PreH24 : (((@Zlength point) (pts_l)) = n)) (PreH25 : (FlatPoints flat pts_l )) (PreH26 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH27 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH28 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH29 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )),
  (IntArray.full coords (2 * n ) flat_out_2 )
|--
  “ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= (retval + 1 )) ”
  &&  “ ((-1) <= right) ”
  &&  “ (right < n) ”
  &&  “ (PointFlatModel flat_out_2 ) ”
  &&  “ (((@Zlength Z) (flat_out_2)) = (2 * n )) ”
  &&  “ ((-10000) <= gx) ”
  &&  “ (gx <= 10000) ”
  &&  “ ((-10000) <= gy) ”
  &&  “ (gy <= 10000) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) flat_out_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) flat_out_2 ) ”
  &&  “ (retval < right) ”
  &&  “ (FlatPoints flat_out_2 pts_out_2 ) ”
  &&  “ (PointRangeSortResult (mk_point (gx) (gy)) flat_out pts_out_2 left (retval - 1 ) ) ”
  &&  “ (retval > left) ”
  &&  “ (left <= retval) ”
  &&  “ (retval <= right) ”
  &&  “ (FlatPoints flat_out pts_out ) ”
  &&  “ (PointPermutation pts_l pts_out ) ”
  &&  “ (PointSameOutsideRange pts_l pts_out left right ) ”
  &&  “ (PointPartitionedAt (mk_point (gx) (gy)) pts_out left right retval ) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= left) ”
  &&  “ (left < right) ”
  &&  “ (right < n) ”
  &&  “ (PointFlatModel flat ) ”
  &&  “ (((@Zlength Z) (flat)) = (2 * n )) ”
  &&  “ ((-10000) <= gx) ”
  &&  “ (gx <= 10000) ”
  &&  “ ((-10000) <= gy) ”
  &&  “ (gy <= 10000) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) flat ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) flat ) ”
  &&  “ (((@Zlength point) (pts_l)) = n) ”
  &&  “ (FlatPoints flat pts_l ) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) ) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) ) ”
  &&  (IntArray.full coords (2 * n ) flat_out_2 )
.

Definition quicksort_points_range_partial_solve_wit_3 := quicksort_points_range_partial_solve_wit_3_pure -> quicksort_points_range_partial_solve_wit_3_aux.

Definition quicksort_points_range_partial_solve_wit_4_pure :=
(
forall (flat: (@list Z)) (coords: Z) (n: Z) (left: Z) (right: Z) (gx: Z) (gy: Z) (pts_l: (@list point)) (retval: Z) (flat_out: (@list Z)) (pts_out: (@list point))  (PreH1 : (retval < right)) (PreH2 : (retval <= left)) (PreH3 : (left <= retval)) (PreH4 : (retval <= right)) (PreH5 : (FlatPoints flat_out pts_out )) (PreH6 : (PointPermutation pts_l pts_out )) (PreH7 : (PointSameOutsideRange pts_l pts_out left right )) (PreH8 : (PointPartitionedAt (mk_point (gx) (gy)) pts_out left right retval )) (PreH9 : (0 <= n)) (PreH10 : (n <= 50000)) (PreH11 : (0 <= left)) (PreH12 : (left < right)) (PreH13 : (right < n)) (PreH14 : (PointFlatModel flat )) (PreH15 : (((@Zlength Z) (flat)) = (2 * n ))) (PreH16 : ((-10000) <= gx)) (PreH17 : (gx <= 10000)) (PreH18 : ((-10000) <= gy)) (PreH19 : (gy <= 10000)) (PreH20 : ((@Forall Z) (Z.le ((-10000))) flat )) (PreH21 : ((@Forall Z) (Z.ge (10000)) flat )) (PreH22 : (((@Zlength point) (pts_l)) = n)) (PreH23 : (FlatPoints flat pts_l )) (PreH24 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH25 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH26 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH27 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )),
  (IntArray.full coords (2 * n ) flat_out )
  **  ((( &( "p" ) )) # Int  |-> retval)
  **  ((( &( "coords" ) )) # Ptr  |-> coords)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
|--
  “ ((@Forall Z) (Z.ge (10000)) flat_out ) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) flat_out ) ”
  &&  “ (((@Zlength Z) (flat_out)) = (2 * n )) ”
  &&  “ (PointFlatModel flat_out ) ”
) \/
(
forall (flat: (@list Z)) (coords: Z) (n: Z) (left: Z) (right: Z) (gx: Z) (gy: Z) (pts_l: (@list point)) (retval: Z) (flat_out: (@list Z)) (pts_out: (@list point))  (PreH1 : (gy <= INT_MAX)) (PreH2 : (gx <= INT_MAX)) (PreH3 : (right <= INT_MAX)) (PreH4 : (left <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (retval <= INT_MAX)) (PreH7 : (gy >= INT_MIN)) (PreH8 : (gx >= INT_MIN)) (PreH9 : (right >= INT_MIN)) (PreH10 : (left >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (retval >= INT_MIN)) (PreH13 : (retval < right)) (PreH14 : (retval <= left)) (PreH15 : (left <= retval)) (PreH16 : (retval <= right)) (PreH17 : (FlatPoints flat_out pts_out )) (PreH18 : (PointPermutation pts_l pts_out )) (PreH19 : (PointSameOutsideRange pts_l pts_out left right )) (PreH20 : (PointPartitionedAt (mk_point (gx) (gy)) pts_out left right retval )) (PreH21 : (0 <= n)) (PreH22 : (n <= 50000)) (PreH23 : (0 <= left)) (PreH24 : (left < right)) (PreH25 : (right < n)) (PreH26 : (PointFlatModel flat )) (PreH27 : (((@Zlength Z) (flat)) = (2 * n ))) (PreH28 : ((-10000) <= gx)) (PreH29 : (gx <= 10000)) (PreH30 : ((-10000) <= gy)) (PreH31 : (gy <= 10000)) (PreH32 : ((@Forall Z) (Z.le ((-10000))) flat )) (PreH33 : ((@Forall Z) (Z.ge (10000)) flat )) (PreH34 : (((@Zlength point) (pts_l)) = n)) (PreH35 : (FlatPoints flat pts_l )) (PreH36 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH37 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH38 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH39 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )),
  (IntArray.full coords (2 * n ) flat_out )
  **  ((( &( "p" ) )) # Int  |-> retval)
  **  ((( &( "coords" ) )) # Ptr  |-> coords)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
|--
  “ (PointFlatModel flat_out ) ”
  &&  “ (((@Zlength Z) (flat_out)) = (2 * n )) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) flat_out ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) flat_out ) ”
).

Definition quicksort_points_range_partial_solve_wit_4_pure_split_goal_1 :=
forall (flat: (@list Z)) (coords: Z) (n: Z) (left: Z) (right: Z) (gx: Z) (gy: Z) (pts_l: (@list point)) (retval: Z) (flat_out: (@list Z)) (pts_out: (@list point))  (PreH1 : (gy <= INT_MAX)) (PreH2 : (gx <= INT_MAX)) (PreH3 : (right <= INT_MAX)) (PreH4 : (left <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (retval <= INT_MAX)) (PreH7 : (gy >= INT_MIN)) (PreH8 : (gx >= INT_MIN)) (PreH9 : (right >= INT_MIN)) (PreH10 : (left >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (retval >= INT_MIN)) (PreH13 : (retval < right)) (PreH14 : (retval <= left)) (PreH15 : (left <= retval)) (PreH16 : (retval <= right)) (PreH17 : (FlatPoints flat_out pts_out )) (PreH18 : (PointPermutation pts_l pts_out )) (PreH19 : (PointSameOutsideRange pts_l pts_out left right )) (PreH20 : (PointPartitionedAt (mk_point (gx) (gy)) pts_out left right retval )) (PreH21 : (0 <= n)) (PreH22 : (n <= 50000)) (PreH23 : (0 <= left)) (PreH24 : (left < right)) (PreH25 : (right < n)) (PreH26 : (PointFlatModel flat )) (PreH27 : (((@Zlength Z) (flat)) = (2 * n ))) (PreH28 : ((-10000) <= gx)) (PreH29 : (gx <= 10000)) (PreH30 : ((-10000) <= gy)) (PreH31 : (gy <= 10000)) (PreH32 : ((@Forall Z) (Z.le ((-10000))) flat )) (PreH33 : ((@Forall Z) (Z.ge (10000)) flat )) (PreH34 : (((@Zlength point) (pts_l)) = n)) (PreH35 : (FlatPoints flat pts_l )) (PreH36 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH37 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH38 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH39 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )),
  (IntArray.full coords (2 * n ) flat_out )
  **  ((( &( "p" ) )) # Int  |-> retval)
  **  ((( &( "coords" ) )) # Ptr  |-> coords)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
|--
  “ (PointFlatModel flat_out ) ”
.

Definition quicksort_points_range_partial_solve_wit_4_pure_split_goal_2 :=
forall (flat: (@list Z)) (coords: Z) (n: Z) (left: Z) (right: Z) (gx: Z) (gy: Z) (pts_l: (@list point)) (retval: Z) (flat_out: (@list Z)) (pts_out: (@list point))  (PreH1 : (gy <= INT_MAX)) (PreH2 : (gx <= INT_MAX)) (PreH3 : (right <= INT_MAX)) (PreH4 : (left <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (retval <= INT_MAX)) (PreH7 : (gy >= INT_MIN)) (PreH8 : (gx >= INT_MIN)) (PreH9 : (right >= INT_MIN)) (PreH10 : (left >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (retval >= INT_MIN)) (PreH13 : (retval < right)) (PreH14 : (retval <= left)) (PreH15 : (left <= retval)) (PreH16 : (retval <= right)) (PreH17 : (FlatPoints flat_out pts_out )) (PreH18 : (PointPermutation pts_l pts_out )) (PreH19 : (PointSameOutsideRange pts_l pts_out left right )) (PreH20 : (PointPartitionedAt (mk_point (gx) (gy)) pts_out left right retval )) (PreH21 : (0 <= n)) (PreH22 : (n <= 50000)) (PreH23 : (0 <= left)) (PreH24 : (left < right)) (PreH25 : (right < n)) (PreH26 : (PointFlatModel flat )) (PreH27 : (((@Zlength Z) (flat)) = (2 * n ))) (PreH28 : ((-10000) <= gx)) (PreH29 : (gx <= 10000)) (PreH30 : ((-10000) <= gy)) (PreH31 : (gy <= 10000)) (PreH32 : ((@Forall Z) (Z.le ((-10000))) flat )) (PreH33 : ((@Forall Z) (Z.ge (10000)) flat )) (PreH34 : (((@Zlength point) (pts_l)) = n)) (PreH35 : (FlatPoints flat pts_l )) (PreH36 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH37 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH38 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH39 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )),
  (IntArray.full coords (2 * n ) flat_out )
  **  ((( &( "p" ) )) # Int  |-> retval)
  **  ((( &( "coords" ) )) # Ptr  |-> coords)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
|--
  “ (((@Zlength Z) (flat_out)) = (2 * n )) ”
.

Definition quicksort_points_range_partial_solve_wit_4_pure_split_goal_3 :=
forall (flat: (@list Z)) (coords: Z) (n: Z) (left: Z) (right: Z) (gx: Z) (gy: Z) (pts_l: (@list point)) (retval: Z) (flat_out: (@list Z)) (pts_out: (@list point))  (PreH1 : (gy <= INT_MAX)) (PreH2 : (gx <= INT_MAX)) (PreH3 : (right <= INT_MAX)) (PreH4 : (left <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (retval <= INT_MAX)) (PreH7 : (gy >= INT_MIN)) (PreH8 : (gx >= INT_MIN)) (PreH9 : (right >= INT_MIN)) (PreH10 : (left >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (retval >= INT_MIN)) (PreH13 : (retval < right)) (PreH14 : (retval <= left)) (PreH15 : (left <= retval)) (PreH16 : (retval <= right)) (PreH17 : (FlatPoints flat_out pts_out )) (PreH18 : (PointPermutation pts_l pts_out )) (PreH19 : (PointSameOutsideRange pts_l pts_out left right )) (PreH20 : (PointPartitionedAt (mk_point (gx) (gy)) pts_out left right retval )) (PreH21 : (0 <= n)) (PreH22 : (n <= 50000)) (PreH23 : (0 <= left)) (PreH24 : (left < right)) (PreH25 : (right < n)) (PreH26 : (PointFlatModel flat )) (PreH27 : (((@Zlength Z) (flat)) = (2 * n ))) (PreH28 : ((-10000) <= gx)) (PreH29 : (gx <= 10000)) (PreH30 : ((-10000) <= gy)) (PreH31 : (gy <= 10000)) (PreH32 : ((@Forall Z) (Z.le ((-10000))) flat )) (PreH33 : ((@Forall Z) (Z.ge (10000)) flat )) (PreH34 : (((@Zlength point) (pts_l)) = n)) (PreH35 : (FlatPoints flat pts_l )) (PreH36 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH37 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH38 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH39 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )),
  (IntArray.full coords (2 * n ) flat_out )
  **  ((( &( "p" ) )) # Int  |-> retval)
  **  ((( &( "coords" ) )) # Ptr  |-> coords)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
|--
  “ ((@Forall Z) (Z.le ((-10000))) flat_out ) ”
.

Definition quicksort_points_range_partial_solve_wit_4_pure_split_goal_4 :=
forall (flat: (@list Z)) (coords: Z) (n: Z) (left: Z) (right: Z) (gx: Z) (gy: Z) (pts_l: (@list point)) (retval: Z) (flat_out: (@list Z)) (pts_out: (@list point))  (PreH1 : (gy <= INT_MAX)) (PreH2 : (gx <= INT_MAX)) (PreH3 : (right <= INT_MAX)) (PreH4 : (left <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (retval <= INT_MAX)) (PreH7 : (gy >= INT_MIN)) (PreH8 : (gx >= INT_MIN)) (PreH9 : (right >= INT_MIN)) (PreH10 : (left >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (retval >= INT_MIN)) (PreH13 : (retval < right)) (PreH14 : (retval <= left)) (PreH15 : (left <= retval)) (PreH16 : (retval <= right)) (PreH17 : (FlatPoints flat_out pts_out )) (PreH18 : (PointPermutation pts_l pts_out )) (PreH19 : (PointSameOutsideRange pts_l pts_out left right )) (PreH20 : (PointPartitionedAt (mk_point (gx) (gy)) pts_out left right retval )) (PreH21 : (0 <= n)) (PreH22 : (n <= 50000)) (PreH23 : (0 <= left)) (PreH24 : (left < right)) (PreH25 : (right < n)) (PreH26 : (PointFlatModel flat )) (PreH27 : (((@Zlength Z) (flat)) = (2 * n ))) (PreH28 : ((-10000) <= gx)) (PreH29 : (gx <= 10000)) (PreH30 : ((-10000) <= gy)) (PreH31 : (gy <= 10000)) (PreH32 : ((@Forall Z) (Z.le ((-10000))) flat )) (PreH33 : ((@Forall Z) (Z.ge (10000)) flat )) (PreH34 : (((@Zlength point) (pts_l)) = n)) (PreH35 : (FlatPoints flat pts_l )) (PreH36 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH37 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH38 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH39 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )),
  (IntArray.full coords (2 * n ) flat_out )
  **  ((( &( "p" ) )) # Int  |-> retval)
  **  ((( &( "coords" ) )) # Ptr  |-> coords)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
|--
  “ ((@Forall Z) (Z.ge (10000)) flat_out ) ”
.

Definition quicksort_points_range_partial_solve_wit_4_aux :=
forall (flat: (@list Z)) (coords: Z) (n: Z) (left: Z) (right: Z) (gx: Z) (gy: Z) (pts_l: (@list point)) (retval: Z) (flat_out: (@list Z)) (pts_out: (@list point))  (PreH1 : (retval < right)) (PreH2 : (retval <= left)) (PreH3 : (left <= retval)) (PreH4 : (retval <= right)) (PreH5 : (FlatPoints flat_out pts_out )) (PreH6 : (PointPermutation pts_l pts_out )) (PreH7 : (PointSameOutsideRange pts_l pts_out left right )) (PreH8 : (PointPartitionedAt (mk_point (gx) (gy)) pts_out left right retval )) (PreH9 : (0 <= n)) (PreH10 : (n <= 50000)) (PreH11 : (0 <= left)) (PreH12 : (left < right)) (PreH13 : (right < n)) (PreH14 : (PointFlatModel flat )) (PreH15 : (((@Zlength Z) (flat)) = (2 * n ))) (PreH16 : ((-10000) <= gx)) (PreH17 : (gx <= 10000)) (PreH18 : ((-10000) <= gy)) (PreH19 : (gy <= 10000)) (PreH20 : ((@Forall Z) (Z.le ((-10000))) flat )) (PreH21 : ((@Forall Z) (Z.ge (10000)) flat )) (PreH22 : (((@Zlength point) (pts_l)) = n)) (PreH23 : (FlatPoints flat pts_l )) (PreH24 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH25 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH26 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH27 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )),
  (IntArray.full coords (2 * n ) flat_out )
|--
  “ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= (retval + 1 )) ”
  &&  “ ((-1) <= right) ”
  &&  “ (right < n) ”
  &&  “ (PointFlatModel flat_out ) ”
  &&  “ (((@Zlength Z) (flat_out)) = (2 * n )) ”
  &&  “ ((-10000) <= gx) ”
  &&  “ (gx <= 10000) ”
  &&  “ ((-10000) <= gy) ”
  &&  “ (gy <= 10000) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) flat_out ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) flat_out ) ”
  &&  “ (retval < right) ”
  &&  “ (retval <= left) ”
  &&  “ (left <= retval) ”
  &&  “ (retval <= right) ”
  &&  “ (FlatPoints flat_out pts_out ) ”
  &&  “ (PointPermutation pts_l pts_out ) ”
  &&  “ (PointSameOutsideRange pts_l pts_out left right ) ”
  &&  “ (PointPartitionedAt (mk_point (gx) (gy)) pts_out left right retval ) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= left) ”
  &&  “ (left < right) ”
  &&  “ (right < n) ”
  &&  “ (PointFlatModel flat ) ”
  &&  “ (((@Zlength Z) (flat)) = (2 * n )) ”
  &&  “ ((-10000) <= gx) ”
  &&  “ (gx <= 10000) ”
  &&  “ ((-10000) <= gy) ”
  &&  “ (gy <= 10000) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) flat ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) flat ) ”
  &&  “ (((@Zlength point) (pts_l)) = n) ”
  &&  “ (FlatPoints flat pts_l ) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) ) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) ) ”
  &&  (IntArray.full coords (2 * n ) flat_out )
.

Definition quicksort_points_range_partial_solve_wit_4 := quicksort_points_range_partial_solve_wit_4_pure -> quicksort_points_range_partial_solve_wit_4_aux.

(*----- Function sort -----*)

Definition sort_safety_wit_1 :=
forall (flat: (@list Z)) (pts_l: (@list point)) (gx: Z) (gy: Z) (pts: Z) (n: Z)  (PreH1 : (0 <= n)) (PreH2 : (n <= 50000)) (PreH3 : (((@Zlength point) (pts_l)) = n)) (PreH4 : (FlatPoints flat pts_l )) (PreH5 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH6 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH7 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH8 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )),
  ((( &( "coords" ) )) # Ptr  |-> pts)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((&(( &( "gp" ) )->ₛ "x")) # Int  |-> gx)
  **  ((&(( &( "gp" ) )->ₛ "y")) # Int  |-> gy)
  **  (IntArray.full pts (2 * n ) flat )
|--
  “ ((n - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n - 1 )) ”
.

Definition sort_safety_wit_2 :=
forall (flat: (@list Z)) (pts_l: (@list point)) (gx: Z) (gy: Z) (pts: Z) (n: Z)  (PreH1 : (0 <= n)) (PreH2 : (n <= 50000)) (PreH3 : (((@Zlength point) (pts_l)) = n)) (PreH4 : (FlatPoints flat pts_l )) (PreH5 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH6 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH7 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH8 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )),
  ((( &( "coords" ) )) # Ptr  |-> pts)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((&(( &( "gp" ) )->ₛ "x")) # Int  |-> gx)
  **  ((&(( &( "gp" ) )->ₛ "y")) # Int  |-> gy)
  **  (IntArray.full pts (2 * n ) flat )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition sort_safety_wit_3 :=
forall (flat: (@list Z)) (pts_l: (@list point)) (gx: Z) (gy: Z) (pts: Z) (n: Z)  (PreH1 : (0 <= n)) (PreH2 : (n <= 50000)) (PreH3 : (((@Zlength point) (pts_l)) = n)) (PreH4 : (FlatPoints flat pts_l )) (PreH5 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH6 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH7 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH8 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )),
  ((( &( "coords" ) )) # Ptr  |-> pts)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((&(( &( "gp" ) )->ₛ "x")) # Int  |-> gx)
  **  ((&(( &( "gp" ) )->ₛ "y")) # Int  |-> gy)
  **  (IntArray.full pts (2 * n ) flat )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sort_return_wit_1 :=
(
forall (flat: (@list Z)) (pts_l: (@list point)) (gx: Z) (gy: Z) (pts: Z) (n: Z) (flat_out: (@list Z)) (pts_out: (@list point))  (PreH1 : (FlatPoints flat_out pts_out )) (PreH2 : (PointRangeSortResult (mk_point (gx) (gy)) flat pts_out 0 (n - 1 ) )) (PreH3 : (0 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (((@Zlength point) (pts_l)) = n)) (PreH6 : (FlatPoints flat pts_l )) (PreH7 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH8 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH9 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH10 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )),
  (IntArray.full pts (2 * n ) flat_out )
  **  ((&(( &( "gp" ) )->ₛ "x")) # Int  |-> gx)
  **  ((&(( &( "gp" ) )->ₛ "y")) # Int  |-> gy)
|--
  EX (flat_out_2: (@list Z))  (pts_out_2: (@list point)) ,
  “ (FlatPoints flat_out_2 pts_out_2 ) ”
  &&  “ (PointPermutation pts_l pts_out_2 ) ”
  &&  “ (PolarSorted (mk_point (gx) (gy)) pts_out_2 ) ”
  &&  ((&(( &( "gp" ) )->ₛ "x")) # Int  |-> gx)
  **  ((&(( &( "gp" ) )->ₛ "y")) # Int  |-> gy)
  **  (IntArray.full pts (2 * n ) flat_out_2 )
) \/
(
forall (flat: (@list Z)) (pts_l: (@list point)) (gx: Z) (gy: Z) (n: Z) (flat_out: (@list Z)) (pts_out: (@list point))  (PreH1 : (FlatPoints flat_out pts_out )) (PreH2 : (PointRangeSortResult (mk_point (gx) (gy)) flat pts_out 0 (n - 1 ) )) (PreH3 : (0 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (((@Zlength point) (pts_l)) = n)) (PreH6 : (FlatPoints flat pts_l )) (PreH7 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH8 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH9 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH10 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )),
  TT && emp 
|--
  EX (pts_out_2: (@list point)) ,
  “ (FlatPoints flat_out pts_out_2 ) ”
  &&  “ (PointPermutation pts_l pts_out_2 ) ”
  &&  “ (PolarSorted (mk_point (gx) (gy)) pts_out_2 ) ”
  &&  emp
).

Definition sort_partial_solve_wit_1_pure :=
(
forall (flat: (@list Z)) (pts_l: (@list point)) (gx: Z) (gy: Z) (pts: Z) (n: Z)  (PreH1 : (0 <= n)) (PreH2 : (n <= 50000)) (PreH3 : (((@Zlength point) (pts_l)) = n)) (PreH4 : (FlatPoints flat pts_l )) (PreH5 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH6 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH7 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH8 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )),
  ((( &( "coords" ) )) # Ptr  |-> pts)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((&(( &( "gp" ) )->ₛ "x")) # Int  |-> gx)
  **  ((&(( &( "gp" ) )->ₛ "y")) # Int  |-> gy)
  **  (IntArray.full pts (2 * n ) flat )
|--
  “ ((@Forall Z) (Z.ge (10000)) flat ) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) flat ) ”
  &&  “ (gy <= 10000) ”
  &&  “ ((-10000) <= gy) ”
  &&  “ (gx <= 10000) ”
  &&  “ ((-10000) <= gx) ”
  &&  “ (((@Zlength Z) (flat)) = (2 * n )) ”
  &&  “ (PointFlatModel flat ) ”
) \/
(
forall (flat: (@list Z)) (pts_l: (@list point)) (gx: Z) (gy: Z) (pts: Z) (n: Z)  (PreH1 : (gy <= INT_MAX)) (PreH2 : (gx <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (gy >= INT_MIN)) (PreH5 : (gx >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (0 <= n)) (PreH8 : (n <= 50000)) (PreH9 : (((@Zlength point) (pts_l)) = n)) (PreH10 : (FlatPoints flat pts_l )) (PreH11 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH12 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH13 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH14 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )),
  ((( &( "coords" ) )) # Ptr  |-> pts)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((&(( &( "gp" ) )->ₛ "x")) # Int  |-> gx)
  **  ((&(( &( "gp" ) )->ₛ "y")) # Int  |-> gy)
  **  (IntArray.full pts (2 * n ) flat )
|--
  “ (PointFlatModel flat ) ”
  &&  “ (((@Zlength Z) (flat)) = (2 * n )) ”
  &&  “ ((-10000) <= gx) ”
  &&  “ (gx <= 10000) ”
  &&  “ ((-10000) <= gy) ”
  &&  “ (gy <= 10000) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) flat ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) flat ) ”
).

Definition sort_partial_solve_wit_1_pure_split_goal_1 :=
forall (flat: (@list Z)) (pts_l: (@list point)) (gx: Z) (gy: Z) (pts: Z) (n: Z)  (PreH1 : (gy <= INT_MAX)) (PreH2 : (gx <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (gy >= INT_MIN)) (PreH5 : (gx >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (0 <= n)) (PreH8 : (n <= 50000)) (PreH9 : (((@Zlength point) (pts_l)) = n)) (PreH10 : (FlatPoints flat pts_l )) (PreH11 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH12 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH13 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH14 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )),
  ((( &( "coords" ) )) # Ptr  |-> pts)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((&(( &( "gp" ) )->ₛ "x")) # Int  |-> gx)
  **  ((&(( &( "gp" ) )->ₛ "y")) # Int  |-> gy)
  **  (IntArray.full pts (2 * n ) flat )
|--
  “ (PointFlatModel flat ) ”
.

Definition sort_partial_solve_wit_1_pure_split_goal_2 :=
forall (flat: (@list Z)) (pts_l: (@list point)) (gx: Z) (gy: Z) (pts: Z) (n: Z)  (PreH1 : (gy <= INT_MAX)) (PreH2 : (gx <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (gy >= INT_MIN)) (PreH5 : (gx >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (0 <= n)) (PreH8 : (n <= 50000)) (PreH9 : (((@Zlength point) (pts_l)) = n)) (PreH10 : (FlatPoints flat pts_l )) (PreH11 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH12 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH13 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH14 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )),
  ((( &( "coords" ) )) # Ptr  |-> pts)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((&(( &( "gp" ) )->ₛ "x")) # Int  |-> gx)
  **  ((&(( &( "gp" ) )->ₛ "y")) # Int  |-> gy)
  **  (IntArray.full pts (2 * n ) flat )
|--
  “ (((@Zlength Z) (flat)) = (2 * n )) ”
.

Definition sort_partial_solve_wit_1_pure_split_goal_3 :=
forall (flat: (@list Z)) (pts_l: (@list point)) (gx: Z) (gy: Z) (pts: Z) (n: Z)  (PreH1 : (gy <= INT_MAX)) (PreH2 : (gx <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (gy >= INT_MIN)) (PreH5 : (gx >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (0 <= n)) (PreH8 : (n <= 50000)) (PreH9 : (((@Zlength point) (pts_l)) = n)) (PreH10 : (FlatPoints flat pts_l )) (PreH11 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH12 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH13 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH14 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )),
  ((( &( "coords" ) )) # Ptr  |-> pts)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((&(( &( "gp" ) )->ₛ "x")) # Int  |-> gx)
  **  ((&(( &( "gp" ) )->ₛ "y")) # Int  |-> gy)
  **  (IntArray.full pts (2 * n ) flat )
|--
  “ ((-10000) <= gx) ”
.

Definition sort_partial_solve_wit_1_pure_split_goal_4 :=
forall (flat: (@list Z)) (pts_l: (@list point)) (gx: Z) (gy: Z) (pts: Z) (n: Z)  (PreH1 : (gy <= INT_MAX)) (PreH2 : (gx <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (gy >= INT_MIN)) (PreH5 : (gx >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (0 <= n)) (PreH8 : (n <= 50000)) (PreH9 : (((@Zlength point) (pts_l)) = n)) (PreH10 : (FlatPoints flat pts_l )) (PreH11 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH12 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH13 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH14 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )),
  ((( &( "coords" ) )) # Ptr  |-> pts)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((&(( &( "gp" ) )->ₛ "x")) # Int  |-> gx)
  **  ((&(( &( "gp" ) )->ₛ "y")) # Int  |-> gy)
  **  (IntArray.full pts (2 * n ) flat )
|--
  “ (gx <= 10000) ”
.

Definition sort_partial_solve_wit_1_pure_split_goal_5 :=
forall (flat: (@list Z)) (pts_l: (@list point)) (gx: Z) (gy: Z) (pts: Z) (n: Z)  (PreH1 : (gy <= INT_MAX)) (PreH2 : (gx <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (gy >= INT_MIN)) (PreH5 : (gx >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (0 <= n)) (PreH8 : (n <= 50000)) (PreH9 : (((@Zlength point) (pts_l)) = n)) (PreH10 : (FlatPoints flat pts_l )) (PreH11 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH12 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH13 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH14 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )),
  ((( &( "coords" ) )) # Ptr  |-> pts)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((&(( &( "gp" ) )->ₛ "x")) # Int  |-> gx)
  **  ((&(( &( "gp" ) )->ₛ "y")) # Int  |-> gy)
  **  (IntArray.full pts (2 * n ) flat )
|--
  “ ((-10000) <= gy) ”
.

Definition sort_partial_solve_wit_1_pure_split_goal_6 :=
forall (flat: (@list Z)) (pts_l: (@list point)) (gx: Z) (gy: Z) (pts: Z) (n: Z)  (PreH1 : (gy <= INT_MAX)) (PreH2 : (gx <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (gy >= INT_MIN)) (PreH5 : (gx >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (0 <= n)) (PreH8 : (n <= 50000)) (PreH9 : (((@Zlength point) (pts_l)) = n)) (PreH10 : (FlatPoints flat pts_l )) (PreH11 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH12 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH13 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH14 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )),
  ((( &( "coords" ) )) # Ptr  |-> pts)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((&(( &( "gp" ) )->ₛ "x")) # Int  |-> gx)
  **  ((&(( &( "gp" ) )->ₛ "y")) # Int  |-> gy)
  **  (IntArray.full pts (2 * n ) flat )
|--
  “ (gy <= 10000) ”
.

Definition sort_partial_solve_wit_1_pure_split_goal_7 :=
forall (flat: (@list Z)) (pts_l: (@list point)) (gx: Z) (gy: Z) (pts: Z) (n: Z)  (PreH1 : (gy <= INT_MAX)) (PreH2 : (gx <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (gy >= INT_MIN)) (PreH5 : (gx >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (0 <= n)) (PreH8 : (n <= 50000)) (PreH9 : (((@Zlength point) (pts_l)) = n)) (PreH10 : (FlatPoints flat pts_l )) (PreH11 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH12 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH13 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH14 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )),
  ((( &( "coords" ) )) # Ptr  |-> pts)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((&(( &( "gp" ) )->ₛ "x")) # Int  |-> gx)
  **  ((&(( &( "gp" ) )->ₛ "y")) # Int  |-> gy)
  **  (IntArray.full pts (2 * n ) flat )
|--
  “ ((@Forall Z) (Z.le ((-10000))) flat ) ”
.

Definition sort_partial_solve_wit_1_pure_split_goal_8 :=
forall (flat: (@list Z)) (pts_l: (@list point)) (gx: Z) (gy: Z) (pts: Z) (n: Z)  (PreH1 : (gy <= INT_MAX)) (PreH2 : (gx <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (gy >= INT_MIN)) (PreH5 : (gx >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (0 <= n)) (PreH8 : (n <= 50000)) (PreH9 : (((@Zlength point) (pts_l)) = n)) (PreH10 : (FlatPoints flat pts_l )) (PreH11 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH12 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH13 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH14 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )),
  ((( &( "coords" ) )) # Ptr  |-> pts)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((&(( &( "gp" ) )->ₛ "x")) # Int  |-> gx)
  **  ((&(( &( "gp" ) )->ₛ "y")) # Int  |-> gy)
  **  (IntArray.full pts (2 * n ) flat )
|--
  “ ((@Forall Z) (Z.ge (10000)) flat ) ”
.

Definition sort_partial_solve_wit_1_aux :=
forall (flat: (@list Z)) (pts_l: (@list point)) (gx: Z) (gy: Z) (pts: Z) (n: Z)  (PreH1 : (0 <= n)) (PreH2 : (n <= 50000)) (PreH3 : (((@Zlength point) (pts_l)) = n)) (PreH4 : (FlatPoints flat pts_l )) (PreH5 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH6 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH7 : ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )) (PreH8 : ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) )),
  ((&(( &( "gp" ) )->ₛ "x")) # Int  |-> gx)
  **  ((&(( &( "gp" ) )->ₛ "y")) # Int  |-> gy)
  **  (IntArray.full pts (2 * n ) flat )
|--
  “ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= 0) ”
  &&  “ ((-1) <= (n - 1 )) ”
  &&  “ ((n - 1 ) < n) ”
  &&  “ (PointFlatModel flat ) ”
  &&  “ (((@Zlength Z) (flat)) = (2 * n )) ”
  &&  “ ((-10000) <= gx) ”
  &&  “ (gx <= 10000) ”
  &&  “ ((-10000) <= gy) ”
  &&  “ (gy <= 10000) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) flat ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) flat ) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (((@Zlength point) (pts_l)) = n) ”
  &&  “ (FlatPoints flat pts_l ) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_x) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) ) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) ((@map point Z) (point_y) (((@cons point) ((mk_point (gx) (gy))) (pts_l)))) ) ”
  &&  (IntArray.full pts (2 * n ) flat )
  **  ((&(( &( "gp" ) )->ₛ "x")) # Int  |-> gx)
  **  ((&(( &( "gp" ) )->ₛ "y")) # Int  |-> gy)
.

Definition sort_partial_solve_wit_1 := sort_partial_solve_wit_1_pure -> sort_partial_solve_wit_1_aux.

Module Type VC_Correct.


Axiom proof_of_cmp_polar_values_safety_wit_1 : cmp_polar_values_safety_wit_1.
Axiom proof_of_cmp_polar_values_safety_wit_2 : cmp_polar_values_safety_wit_2.
Axiom proof_of_cmp_polar_values_safety_wit_3 : cmp_polar_values_safety_wit_3.
Axiom proof_of_cmp_polar_values_safety_wit_4 : cmp_polar_values_safety_wit_4.
Axiom proof_of_cmp_polar_values_safety_wit_5 : cmp_polar_values_safety_wit_5.
Axiom proof_of_cmp_polar_values_safety_wit_6 : cmp_polar_values_safety_wit_6.
Axiom proof_of_cmp_polar_values_safety_wit_7 : cmp_polar_values_safety_wit_7.
Axiom proof_of_cmp_polar_values_safety_wit_8 : cmp_polar_values_safety_wit_8.
Axiom proof_of_cmp_polar_values_safety_wit_9 : cmp_polar_values_safety_wit_9.
Axiom proof_of_cmp_polar_values_safety_wit_10 : cmp_polar_values_safety_wit_10.
Axiom proof_of_cmp_polar_values_safety_wit_11 : cmp_polar_values_safety_wit_11.
Axiom proof_of_cmp_polar_values_safety_wit_12 : cmp_polar_values_safety_wit_12.
Axiom proof_of_cmp_polar_values_safety_wit_13 : cmp_polar_values_safety_wit_13.
Axiom proof_of_cmp_polar_values_safety_wit_14 : cmp_polar_values_safety_wit_14.
Axiom proof_of_cmp_polar_values_safety_wit_15 : cmp_polar_values_safety_wit_15.
Axiom proof_of_cmp_polar_values_safety_wit_16 : cmp_polar_values_safety_wit_16.
Axiom proof_of_cmp_polar_values_safety_wit_17 : cmp_polar_values_safety_wit_17.
Axiom proof_of_cmp_polar_values_safety_wit_18 : cmp_polar_values_safety_wit_18.
Axiom proof_of_cmp_polar_values_safety_wit_19 : cmp_polar_values_safety_wit_19.
Axiom proof_of_cmp_polar_values_safety_wit_20 : cmp_polar_values_safety_wit_20.
Axiom proof_of_cmp_polar_values_safety_wit_21 : cmp_polar_values_safety_wit_21.
Axiom proof_of_cmp_polar_values_safety_wit_22 : cmp_polar_values_safety_wit_22.
Axiom proof_of_cmp_polar_values_safety_wit_23 : cmp_polar_values_safety_wit_23.
Axiom proof_of_cmp_polar_values_safety_wit_24 : cmp_polar_values_safety_wit_24.
Axiom proof_of_cmp_polar_values_safety_wit_25 : cmp_polar_values_safety_wit_25.
Axiom proof_of_cmp_polar_values_safety_wit_26 : cmp_polar_values_safety_wit_26.
Axiom proof_of_cmp_polar_values_safety_wit_27 : cmp_polar_values_safety_wit_27.
Axiom proof_of_cmp_polar_values_safety_wit_28 : cmp_polar_values_safety_wit_28.
Axiom proof_of_cmp_polar_values_safety_wit_29 : cmp_polar_values_safety_wit_29.
Axiom proof_of_cmp_polar_values_safety_wit_30 : cmp_polar_values_safety_wit_30.
Axiom proof_of_cmp_polar_values_safety_wit_31 : cmp_polar_values_safety_wit_31.
Axiom proof_of_cmp_polar_values_safety_wit_32 : cmp_polar_values_safety_wit_32.
Axiom proof_of_cmp_polar_values_safety_wit_33 : cmp_polar_values_safety_wit_33.
Axiom proof_of_cmp_polar_values_safety_wit_34 : cmp_polar_values_safety_wit_34.
Axiom proof_of_cmp_polar_values_safety_wit_35 : cmp_polar_values_safety_wit_35.
Axiom proof_of_cmp_polar_values_safety_wit_36 : cmp_polar_values_safety_wit_36.
Axiom proof_of_cmp_polar_values_safety_wit_37 : cmp_polar_values_safety_wit_37.
Axiom proof_of_cmp_polar_values_safety_wit_38 : cmp_polar_values_safety_wit_38.
Axiom proof_of_cmp_polar_values_safety_wit_39 : cmp_polar_values_safety_wit_39.
Axiom proof_of_cmp_polar_values_safety_wit_40 : cmp_polar_values_safety_wit_40.
Axiom proof_of_cmp_polar_values_safety_wit_41 : cmp_polar_values_safety_wit_41.
Axiom proof_of_cmp_polar_values_safety_wit_42 : cmp_polar_values_safety_wit_42.
Axiom proof_of_cmp_polar_values_safety_wit_43 : cmp_polar_values_safety_wit_43.
Axiom proof_of_cmp_polar_values_safety_wit_44 : cmp_polar_values_safety_wit_44.
Axiom proof_of_cmp_polar_values_safety_wit_45 : cmp_polar_values_safety_wit_45.
Axiom proof_of_cmp_polar_values_safety_wit_46 : cmp_polar_values_safety_wit_46.
Axiom proof_of_cmp_polar_values_safety_wit_47 : cmp_polar_values_safety_wit_47.
Axiom proof_of_cmp_polar_values_safety_wit_48 : cmp_polar_values_safety_wit_48.
Axiom proof_of_cmp_polar_values_safety_wit_49 : cmp_polar_values_safety_wit_49.
Axiom proof_of_cmp_polar_values_safety_wit_50 : cmp_polar_values_safety_wit_50.
Axiom proof_of_cmp_polar_values_safety_wit_51 : cmp_polar_values_safety_wit_51.
Axiom proof_of_cmp_polar_values_safety_wit_52 : cmp_polar_values_safety_wit_52.
Axiom proof_of_cmp_polar_values_safety_wit_53 : cmp_polar_values_safety_wit_53.
Axiom proof_of_cmp_polar_values_safety_wit_54 : cmp_polar_values_safety_wit_54.
Axiom proof_of_cmp_polar_values_safety_wit_55 : cmp_polar_values_safety_wit_55.
Axiom proof_of_cmp_polar_values_safety_wit_56 : cmp_polar_values_safety_wit_56.
Axiom proof_of_cmp_polar_values_safety_wit_57 : cmp_polar_values_safety_wit_57.
Axiom proof_of_cmp_polar_values_safety_wit_58 : cmp_polar_values_safety_wit_58.
Axiom proof_of_cmp_polar_values_safety_wit_59 : cmp_polar_values_safety_wit_59.
Axiom proof_of_cmp_polar_values_safety_wit_60 : cmp_polar_values_safety_wit_60.
Axiom proof_of_cmp_polar_values_safety_wit_61 : cmp_polar_values_safety_wit_61.
Axiom proof_of_cmp_polar_values_safety_wit_62 : cmp_polar_values_safety_wit_62.
Axiom proof_of_cmp_polar_values_safety_wit_63 : cmp_polar_values_safety_wit_63.
Axiom proof_of_cmp_polar_values_safety_wit_64 : cmp_polar_values_safety_wit_64.
Axiom proof_of_cmp_polar_values_safety_wit_65 : cmp_polar_values_safety_wit_65.
Axiom proof_of_cmp_polar_values_safety_wit_66 : cmp_polar_values_safety_wit_66.
Axiom proof_of_cmp_polar_values_safety_wit_67 : cmp_polar_values_safety_wit_67.
Axiom proof_of_cmp_polar_values_safety_wit_68 : cmp_polar_values_safety_wit_68.
Axiom proof_of_cmp_polar_values_safety_wit_69 : cmp_polar_values_safety_wit_69.
Axiom proof_of_cmp_polar_values_safety_wit_70 : cmp_polar_values_safety_wit_70.
Axiom proof_of_cmp_polar_values_safety_wit_71 : cmp_polar_values_safety_wit_71.
Axiom proof_of_cmp_polar_values_safety_wit_72 : cmp_polar_values_safety_wit_72.
Axiom proof_of_cmp_polar_values_safety_wit_73 : cmp_polar_values_safety_wit_73.
Axiom proof_of_cmp_polar_values_safety_wit_74 : cmp_polar_values_safety_wit_74.
Axiom proof_of_cmp_polar_values_safety_wit_75 : cmp_polar_values_safety_wit_75.
Axiom proof_of_cmp_polar_values_safety_wit_76 : cmp_polar_values_safety_wit_76.
Axiom proof_of_cmp_polar_values_safety_wit_77 : cmp_polar_values_safety_wit_77.
Axiom proof_of_cmp_polar_values_safety_wit_78 : cmp_polar_values_safety_wit_78.
Axiom proof_of_cmp_polar_values_safety_wit_79 : cmp_polar_values_safety_wit_79.
Axiom proof_of_cmp_polar_values_safety_wit_80 : cmp_polar_values_safety_wit_80.
Axiom proof_of_cmp_polar_values_safety_wit_81 : cmp_polar_values_safety_wit_81.
Axiom proof_of_cmp_polar_values_safety_wit_82 : cmp_polar_values_safety_wit_82.
Axiom proof_of_cmp_polar_values_safety_wit_83 : cmp_polar_values_safety_wit_83.
Axiom proof_of_cmp_polar_values_safety_wit_84 : cmp_polar_values_safety_wit_84.
Axiom proof_of_cmp_polar_values_safety_wit_85 : cmp_polar_values_safety_wit_85.
Axiom proof_of_cmp_polar_values_safety_wit_86 : cmp_polar_values_safety_wit_86.
Axiom proof_of_cmp_polar_values_safety_wit_87 : cmp_polar_values_safety_wit_87.
Axiom proof_of_cmp_polar_values_safety_wit_88 : cmp_polar_values_safety_wit_88.
Axiom proof_of_cmp_polar_values_safety_wit_89 : cmp_polar_values_safety_wit_89.
Axiom proof_of_cmp_polar_values_safety_wit_90 : cmp_polar_values_safety_wit_90.
Axiom proof_of_cmp_polar_values_safety_wit_91 : cmp_polar_values_safety_wit_91.
Axiom proof_of_cmp_polar_values_safety_wit_92 : cmp_polar_values_safety_wit_92.
Axiom proof_of_cmp_polar_values_safety_wit_93 : cmp_polar_values_safety_wit_93.
Axiom proof_of_cmp_polar_values_safety_wit_94 : cmp_polar_values_safety_wit_94.
Axiom proof_of_cmp_polar_values_safety_wit_95 : cmp_polar_values_safety_wit_95.
Axiom proof_of_cmp_polar_values_safety_wit_96 : cmp_polar_values_safety_wit_96.
Axiom proof_of_cmp_polar_values_safety_wit_97 : cmp_polar_values_safety_wit_97.
Axiom proof_of_cmp_polar_values_safety_wit_98 : cmp_polar_values_safety_wit_98.
Axiom proof_of_cmp_polar_values_safety_wit_99 : cmp_polar_values_safety_wit_99.
Axiom proof_of_cmp_polar_values_safety_wit_100 : cmp_polar_values_safety_wit_100.
Axiom proof_of_cmp_polar_values_safety_wit_101 : cmp_polar_values_safety_wit_101.
Axiom proof_of_cmp_polar_values_safety_wit_102 : cmp_polar_values_safety_wit_102.
Axiom proof_of_cmp_polar_values_safety_wit_103 : cmp_polar_values_safety_wit_103.
Axiom proof_of_cmp_polar_values_safety_wit_104 : cmp_polar_values_safety_wit_104.
Axiom proof_of_cmp_polar_values_safety_wit_105 : cmp_polar_values_safety_wit_105.
Axiom proof_of_cmp_polar_values_safety_wit_106 : cmp_polar_values_safety_wit_106.
Axiom proof_of_cmp_polar_values_safety_wit_107 : cmp_polar_values_safety_wit_107.
Axiom proof_of_cmp_polar_values_safety_wit_108 : cmp_polar_values_safety_wit_108.
Axiom proof_of_cmp_polar_values_safety_wit_109 : cmp_polar_values_safety_wit_109.
Axiom proof_of_cmp_polar_values_safety_wit_110 : cmp_polar_values_safety_wit_110.
Axiom proof_of_cmp_polar_values_safety_wit_111 : cmp_polar_values_safety_wit_111.
Axiom proof_of_cmp_polar_values_safety_wit_112 : cmp_polar_values_safety_wit_112.
Axiom proof_of_cmp_polar_values_safety_wit_113 : cmp_polar_values_safety_wit_113.
Axiom proof_of_cmp_polar_values_safety_wit_114 : cmp_polar_values_safety_wit_114.
Axiom proof_of_cmp_polar_values_safety_wit_115 : cmp_polar_values_safety_wit_115.
Axiom proof_of_cmp_polar_values_safety_wit_116 : cmp_polar_values_safety_wit_116.
Axiom proof_of_cmp_polar_values_safety_wit_117 : cmp_polar_values_safety_wit_117.
Axiom proof_of_cmp_polar_values_safety_wit_118 : cmp_polar_values_safety_wit_118.
Axiom proof_of_cmp_polar_values_safety_wit_119 : cmp_polar_values_safety_wit_119.
Axiom proof_of_cmp_polar_values_safety_wit_120 : cmp_polar_values_safety_wit_120.
Axiom proof_of_cmp_polar_values_safety_wit_121 : cmp_polar_values_safety_wit_121.
Axiom proof_of_cmp_polar_values_safety_wit_122 : cmp_polar_values_safety_wit_122.
Axiom proof_of_cmp_polar_values_safety_wit_123 : cmp_polar_values_safety_wit_123.
Axiom proof_of_cmp_polar_values_safety_wit_124 : cmp_polar_values_safety_wit_124.
Axiom proof_of_cmp_polar_values_safety_wit_125 : cmp_polar_values_safety_wit_125.
Axiom proof_of_cmp_polar_values_safety_wit_126 : cmp_polar_values_safety_wit_126.
Axiom proof_of_cmp_polar_values_safety_wit_127 : cmp_polar_values_safety_wit_127.
Axiom proof_of_cmp_polar_values_safety_wit_128 : cmp_polar_values_safety_wit_128.
Axiom proof_of_cmp_polar_values_safety_wit_129 : cmp_polar_values_safety_wit_129.
Axiom proof_of_cmp_polar_values_safety_wit_130 : cmp_polar_values_safety_wit_130.
Axiom proof_of_cmp_polar_values_safety_wit_131 : cmp_polar_values_safety_wit_131.
Axiom proof_of_cmp_polar_values_safety_wit_132 : cmp_polar_values_safety_wit_132.
Axiom proof_of_cmp_polar_values_safety_wit_133 : cmp_polar_values_safety_wit_133.
Axiom proof_of_cmp_polar_values_safety_wit_134 : cmp_polar_values_safety_wit_134.
Axiom proof_of_cmp_polar_values_safety_wit_135 : cmp_polar_values_safety_wit_135.
Axiom proof_of_cmp_polar_values_safety_wit_136 : cmp_polar_values_safety_wit_136.
Axiom proof_of_cmp_polar_values_safety_wit_137 : cmp_polar_values_safety_wit_137.
Axiom proof_of_cmp_polar_values_safety_wit_138 : cmp_polar_values_safety_wit_138.
Axiom proof_of_cmp_polar_values_safety_wit_139 : cmp_polar_values_safety_wit_139.
Axiom proof_of_cmp_polar_values_safety_wit_140 : cmp_polar_values_safety_wit_140.
Axiom proof_of_cmp_polar_values_safety_wit_141 : cmp_polar_values_safety_wit_141.
Axiom proof_of_cmp_polar_values_safety_wit_142 : cmp_polar_values_safety_wit_142.
Axiom proof_of_cmp_polar_values_safety_wit_143 : cmp_polar_values_safety_wit_143.
Axiom proof_of_cmp_polar_values_safety_wit_144 : cmp_polar_values_safety_wit_144.
Axiom proof_of_cmp_polar_values_safety_wit_145 : cmp_polar_values_safety_wit_145.
Axiom proof_of_cmp_polar_values_safety_wit_146 : cmp_polar_values_safety_wit_146.
Axiom proof_of_cmp_polar_values_safety_wit_147 : cmp_polar_values_safety_wit_147.
Axiom proof_of_cmp_polar_values_return_wit_1 : cmp_polar_values_return_wit_1.
Axiom proof_of_cmp_polar_values_return_wit_2 : cmp_polar_values_return_wit_2.
Axiom proof_of_cmp_polar_values_return_wit_3 : cmp_polar_values_return_wit_3.
Axiom proof_of_cmp_polar_values_return_wit_4 : cmp_polar_values_return_wit_4.
Axiom proof_of_cmp_polar_values_return_wit_5 : cmp_polar_values_return_wit_5.
Axiom proof_of_cmp_polar_values_return_wit_6 : cmp_polar_values_return_wit_6.
Axiom proof_of_cmp_polar_values_return_wit_7 : cmp_polar_values_return_wit_7.
Axiom proof_of_cmp_polar_values_return_wit_8 : cmp_polar_values_return_wit_8.
Axiom proof_of_cmp_polar_values_return_wit_9 : cmp_polar_values_return_wit_9.
Axiom proof_of_cmp_polar_values_return_wit_10 : cmp_polar_values_return_wit_10.
Axiom proof_of_cmp_polar_values_return_wit_11 : cmp_polar_values_return_wit_11.
Axiom proof_of_cmp_polar_values_return_wit_12 : cmp_polar_values_return_wit_12.
Axiom proof_of_cmp_polar_values_return_wit_13 : cmp_polar_values_return_wit_13.
Axiom proof_of_cmp_polar_values_return_wit_14 : cmp_polar_values_return_wit_14.
Axiom proof_of_cmp_polar_values_return_wit_15 : cmp_polar_values_return_wit_15.
Axiom proof_of_cmp_polar_values_return_wit_16 : cmp_polar_values_return_wit_16.
Axiom proof_of_cmp_polar_values_return_wit_17 : cmp_polar_values_return_wit_17.
Axiom proof_of_cmp_polar_values_return_wit_18 : cmp_polar_values_return_wit_18.
Axiom proof_of_cmp_polar_values_return_wit_19 : cmp_polar_values_return_wit_19.
Axiom proof_of_cmp_polar_values_return_wit_20 : cmp_polar_values_return_wit_20.
Axiom proof_of_cmp_polar_values_return_wit_21 : cmp_polar_values_return_wit_21.
Axiom proof_of_cmp_polar_values_return_wit_22 : cmp_polar_values_return_wit_22.
Axiom proof_of_cmp_polar_values_return_wit_23 : cmp_polar_values_return_wit_23.
Axiom proof_of_cmp_polar_values_return_wit_24 : cmp_polar_values_return_wit_24.
Axiom proof_of_cmp_polar_values_return_wit_25 : cmp_polar_values_return_wit_25.
Axiom proof_of_cmp_polar_values_return_wit_26 : cmp_polar_values_return_wit_26.
Axiom proof_of_cmp_polar_values_return_wit_27 : cmp_polar_values_return_wit_27.
Axiom proof_of_cmp_polar_values_return_wit_28 : cmp_polar_values_return_wit_28.
Axiom proof_of_cmp_polar_values_return_wit_29 : cmp_polar_values_return_wit_29.
Axiom proof_of_cmp_polar_values_return_wit_30 : cmp_polar_values_return_wit_30.
Axiom proof_of_cmp_polar_values_return_wit_31 : cmp_polar_values_return_wit_31.
Axiom proof_of_cmp_polar_values_return_wit_32 : cmp_polar_values_return_wit_32.
Axiom proof_of_cmp_polar_values_return_wit_33 : cmp_polar_values_return_wit_33.
Axiom proof_of_cmp_polar_values_return_wit_34 : cmp_polar_values_return_wit_34.
Axiom proof_of_cmp_polar_values_return_wit_35 : cmp_polar_values_return_wit_35.
Axiom proof_of_cmp_polar_values_return_wit_36 : cmp_polar_values_return_wit_36.
Axiom proof_of_cmp_polar_values_return_wit_37 : cmp_polar_values_return_wit_37.
Axiom proof_of_cmp_polar_values_return_wit_38 : cmp_polar_values_return_wit_38.
Axiom proof_of_cmp_polar_values_return_wit_39 : cmp_polar_values_return_wit_39.
Axiom proof_of_cmp_polar_values_return_wit_40 : cmp_polar_values_return_wit_40.
Axiom proof_of_cmp_polar_values_return_wit_41 : cmp_polar_values_return_wit_41.
Axiom proof_of_cmp_polar_values_return_wit_42 : cmp_polar_values_return_wit_42.
Axiom proof_of_cmp_polar_values_return_wit_43 : cmp_polar_values_return_wit_43.
Axiom proof_of_cmp_polar_values_return_wit_44 : cmp_polar_values_return_wit_44.
Axiom proof_of_cmp_polar_values_return_wit_45 : cmp_polar_values_return_wit_45.
Axiom proof_of_cmp_polar_values_return_wit_46 : cmp_polar_values_return_wit_46.
Axiom proof_of_cmp_polar_values_return_wit_47 : cmp_polar_values_return_wit_47.
Axiom proof_of_cmp_polar_values_return_wit_48 : cmp_polar_values_return_wit_48.
Axiom proof_of_cmp_polar_values_return_wit_49 : cmp_polar_values_return_wit_49.
Axiom proof_of_cmp_polar_values_return_wit_50 : cmp_polar_values_return_wit_50.
Axiom proof_of_swap_points_safety_wit_1 : swap_points_safety_wit_1.
Axiom proof_of_swap_points_safety_wit_2 : swap_points_safety_wit_2.
Axiom proof_of_swap_points_safety_wit_3 : swap_points_safety_wit_3.
Axiom proof_of_swap_points_safety_wit_4 : swap_points_safety_wit_4.
Axiom proof_of_swap_points_safety_wit_5 : swap_points_safety_wit_5.
Axiom proof_of_swap_points_safety_wit_6 : swap_points_safety_wit_6.
Axiom proof_of_swap_points_safety_wit_7 : swap_points_safety_wit_7.
Axiom proof_of_swap_points_safety_wit_8 : swap_points_safety_wit_8.
Axiom proof_of_swap_points_safety_wit_9 : swap_points_safety_wit_9.
Axiom proof_of_swap_points_safety_wit_10 : swap_points_safety_wit_10.
Axiom proof_of_swap_points_safety_wit_11 : swap_points_safety_wit_11.
Axiom proof_of_swap_points_safety_wit_12 : swap_points_safety_wit_12.
Axiom proof_of_swap_points_safety_wit_13 : swap_points_safety_wit_13.
Axiom proof_of_swap_points_safety_wit_14 : swap_points_safety_wit_14.
Axiom proof_of_swap_points_safety_wit_15 : swap_points_safety_wit_15.
Axiom proof_of_swap_points_safety_wit_16 : swap_points_safety_wit_16.
Axiom proof_of_swap_points_safety_wit_17 : swap_points_safety_wit_17.
Axiom proof_of_swap_points_safety_wit_18 : swap_points_safety_wit_18.
Axiom proof_of_swap_points_safety_wit_19 : swap_points_safety_wit_19.
Axiom proof_of_swap_points_safety_wit_20 : swap_points_safety_wit_20.
Axiom proof_of_swap_points_safety_wit_21 : swap_points_safety_wit_21.
Axiom proof_of_swap_points_safety_wit_22 : swap_points_safety_wit_22.
Axiom proof_of_swap_points_safety_wit_23 : swap_points_safety_wit_23.
Axiom proof_of_swap_points_safety_wit_24 : swap_points_safety_wit_24.
Axiom proof_of_swap_points_return_wit_1 : swap_points_return_wit_1.
Axiom proof_of_swap_points_partial_solve_wit_1 : swap_points_partial_solve_wit_1.
Axiom proof_of_swap_points_partial_solve_wit_2 : swap_points_partial_solve_wit_2.
Axiom proof_of_swap_points_partial_solve_wit_3 : swap_points_partial_solve_wit_3.
Axiom proof_of_swap_points_partial_solve_wit_4 : swap_points_partial_solve_wit_4.
Axiom proof_of_swap_points_partial_solve_wit_5 : swap_points_partial_solve_wit_5.
Axiom proof_of_swap_points_partial_solve_wit_6 : swap_points_partial_solve_wit_6.
Axiom proof_of_swap_points_partial_solve_wit_7 : swap_points_partial_solve_wit_7.
Axiom proof_of_swap_points_partial_solve_wit_8 : swap_points_partial_solve_wit_8.
Axiom proof_of_partition_points_safety_wit_1 : partition_points_safety_wit_1.
Axiom proof_of_partition_points_safety_wit_2 : partition_points_safety_wit_2.
Axiom proof_of_partition_points_safety_wit_3 : partition_points_safety_wit_3.
Axiom proof_of_partition_points_safety_wit_4 : partition_points_safety_wit_4.
Axiom proof_of_partition_points_safety_wit_5 : partition_points_safety_wit_5.
Axiom proof_of_partition_points_safety_wit_6 : partition_points_safety_wit_6.
Axiom proof_of_partition_points_safety_wit_7 : partition_points_safety_wit_7.
Axiom proof_of_partition_points_safety_wit_8 : partition_points_safety_wit_8.
Axiom proof_of_partition_points_safety_wit_9 : partition_points_safety_wit_9.
Axiom proof_of_partition_points_safety_wit_10 : partition_points_safety_wit_10.
Axiom proof_of_partition_points_safety_wit_11 : partition_points_safety_wit_11.
Axiom proof_of_partition_points_safety_wit_12 : partition_points_safety_wit_12.
Axiom proof_of_partition_points_safety_wit_13 : partition_points_safety_wit_13.
Axiom proof_of_partition_points_safety_wit_14 : partition_points_safety_wit_14.
Axiom proof_of_partition_points_safety_wit_15 : partition_points_safety_wit_15.
Axiom proof_of_partition_points_safety_wit_16 : partition_points_safety_wit_16.
Axiom proof_of_partition_points_safety_wit_17 : partition_points_safety_wit_17.
Axiom proof_of_partition_points_safety_wit_18 : partition_points_safety_wit_18.
Axiom proof_of_partition_points_safety_wit_19 : partition_points_safety_wit_19.
Axiom proof_of_partition_points_safety_wit_20 : partition_points_safety_wit_20.
Axiom proof_of_partition_points_safety_wit_21 : partition_points_safety_wit_21.
Axiom proof_of_partition_points_safety_wit_22 : partition_points_safety_wit_22.
Axiom proof_of_partition_points_safety_wit_23 : partition_points_safety_wit_23.
Axiom proof_of_partition_points_safety_wit_24 : partition_points_safety_wit_24.
Axiom proof_of_partition_points_safety_wit_25 : partition_points_safety_wit_25.
Axiom proof_of_partition_points_entail_wit_1 : partition_points_entail_wit_1.
Axiom proof_of_partition_points_entail_wit_2_1 : partition_points_entail_wit_2_1.
Axiom proof_of_partition_points_entail_wit_2_2 : partition_points_entail_wit_2_2.
Axiom proof_of_partition_points_return_wit_1 : partition_points_return_wit_1.
Axiom proof_of_partition_points_partial_solve_wit_1 : partition_points_partial_solve_wit_1.
Axiom proof_of_partition_points_partial_solve_wit_2 : partition_points_partial_solve_wit_2.
Axiom proof_of_partition_points_partial_solve_wit_3 : partition_points_partial_solve_wit_3.
Axiom proof_of_partition_points_partial_solve_wit_4 : partition_points_partial_solve_wit_4.
Axiom proof_of_partition_points_partial_solve_wit_5_pure : partition_points_partial_solve_wit_5_pure.
Axiom proof_of_partition_points_partial_solve_wit_5 : partition_points_partial_solve_wit_5.
Axiom proof_of_partition_points_partial_solve_wit_6 : partition_points_partial_solve_wit_6.
Axiom proof_of_partition_points_partial_solve_wit_7 : partition_points_partial_solve_wit_7.
Axiom proof_of_quicksort_points_range_safety_wit_1 : quicksort_points_range_safety_wit_1.
Axiom proof_of_quicksort_points_range_safety_wit_2 : quicksort_points_range_safety_wit_2.
Axiom proof_of_quicksort_points_range_safety_wit_3 : quicksort_points_range_safety_wit_3.
Axiom proof_of_quicksort_points_range_safety_wit_4 : quicksort_points_range_safety_wit_4.
Axiom proof_of_quicksort_points_range_safety_wit_5 : quicksort_points_range_safety_wit_5.
Axiom proof_of_quicksort_points_range_safety_wit_6 : quicksort_points_range_safety_wit_6.
Axiom proof_of_quicksort_points_range_safety_wit_7 : quicksort_points_range_safety_wit_7.
Axiom proof_of_quicksort_points_range_entail_wit_1 : quicksort_points_range_entail_wit_1.
Axiom proof_of_quicksort_points_range_return_wit_1 : quicksort_points_range_return_wit_1.
Axiom proof_of_quicksort_points_range_return_wit_2 : quicksort_points_range_return_wit_2.
Axiom proof_of_quicksort_points_range_return_wit_3 : quicksort_points_range_return_wit_3.
Axiom proof_of_quicksort_points_range_return_wit_4 : quicksort_points_range_return_wit_4.
Axiom proof_of_quicksort_points_range_partial_solve_wit_1 : quicksort_points_range_partial_solve_wit_1.
Axiom proof_of_quicksort_points_range_partial_solve_wit_2_pure : quicksort_points_range_partial_solve_wit_2_pure.
Axiom proof_of_quicksort_points_range_partial_solve_wit_2 : quicksort_points_range_partial_solve_wit_2.
Axiom proof_of_quicksort_points_range_partial_solve_wit_3_pure : quicksort_points_range_partial_solve_wit_3_pure.
Axiom proof_of_quicksort_points_range_partial_solve_wit_3 : quicksort_points_range_partial_solve_wit_3.
Axiom proof_of_quicksort_points_range_partial_solve_wit_4_pure : quicksort_points_range_partial_solve_wit_4_pure.
Axiom proof_of_quicksort_points_range_partial_solve_wit_4 : quicksort_points_range_partial_solve_wit_4.
Axiom proof_of_sort_safety_wit_1 : sort_safety_wit_1.
Axiom proof_of_sort_safety_wit_2 : sort_safety_wit_2.
Axiom proof_of_sort_safety_wit_3 : sort_safety_wit_3.
Axiom proof_of_sort_return_wit_1 : sort_return_wit_1.
Axiom proof_of_sort_partial_solve_wit_1_pure : sort_partial_solve_wit_1_pure.
Axiom proof_of_sort_partial_solve_wit_1 : sort_partial_solve_wit_1.

End VC_Correct.
