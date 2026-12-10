From Stdlib Require Import Reals.
Local Open Scope R_scope.
From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_lib.
Local Open Scope sac.
From SimpleC.EE.LLM_bench.Algorithms.convex_hull_float Require Import pointf_array_strategy_goal.
From SimpleC.EE.LLM_bench.Algorithms.convex_hull_float Require Import pointf_array_strategy_proof.

Module Specs.
Module convex_hull_float.
Definition default : naive_C_Rules.Spec ([ * struct "PointF"; i32;  * struct "PointF"], i32)%ctype :=
  fun F =>
ALL (input: (@list PointF)),
ALL (hull_init: (@list PointF)),
HoareFun ([ * struct "PointF"; i32;  * struct "PointF"], i32)%ctype
  (fun '((_ as pts), ((_ as n), (_ as hull))) =>
  (“ (2 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (((@Zlength PointF) (input)) = n) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (input)) ) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (input)) ) ”
  &&  “ forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa input ) /\ ((@In PointF) pb input )) /\ ((@In PointF) pc input )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) ))) ”
  &&  “ (((@Zlength PointF) (hull_init)) = (2 * n )) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_init)) ) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_init)) ) ”
  &&  (PointFArray.full pts n input )
  **  (PointFArray.full hull (2 * n ) hull_init )))
  (fun '((_ as pts), ((_ as n), (_ as hull))) retval =>
  (EX (sorted: (@list PointF))  (hull_all: (@list PointF))  (out: (@list PointF)) ,
  “ (out = ((@sublist PointF) (0) (retval) (hull_all))) ”
  &&  “ (((@Zlength PointF) (out)) = retval) ”
  &&  “ (is_andrew_hull_float input sorted out ) ”
  &&  (PointFArray.full pts n sorted )
  **  (PointFArray.full hull (2 * n ) hull_all )))
  F.
End convex_hull_float.
Module andrew_build_from_sorted.
Definition default : naive_C_Rules.Spec ([ * struct "PointF"; i32;  * struct "PointF"], i32)%ctype :=
  fun F =>
ALL (sorted: (@list PointF)),
ALL (hull_init: (@list PointF)),
HoareFun ([ * struct "PointF"; i32;  * struct "PointF"], i32)%ctype
  (fun '((_ as pts), ((_ as n), (_ as hull))) =>
  (“ (2 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (((@Zlength PointF) (sorted)) = n) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) ) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) ) ”
  &&  “ forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) ))) ”
  &&  “ (pointf_xy_sorted sorted ) ”
  &&  “ (((@Zlength PointF) (hull_init)) = (2 * n )) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_init)) ) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_init)) ) ”
  &&  (PointFArray.full pts n sorted )
  **  (PointFArray.full hull (2 * n ) hull_init )))
  (fun '((_ as pts), ((_ as n), (_ as hull))) retval =>
  (EX (pts_out: (@list PointF))  (hull_all: (@list PointF))  (out: (@list PointF)) ,
  “ (out = ((@sublist PointF) (0) (retval) (hull_all))) ”
  &&  “ (((@Zlength PointF) (out)) = retval) ”
  &&  “ (is_andrew_hull_float sorted pts_out out ) ”
  &&  (PointFArray.full pts n pts_out )
  **  (PointFArray.full hull (2 * n ) hull_all )))
  F.
End andrew_build_from_sorted.
Module quicksort_xy_points.
Definition default : naive_C_Rules.Spec ([ * struct "PointF"; i32; i32; i32], void)%ctype :=
  fun F =>
ALL (l: (@list PointF)),
HoareFun ([ * struct "PointF"; i32; i32; i32], void)%ctype
  (fun '((_ as pts), ((_ as n), ((_ as left), (_ as right)))) =>
  (“ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= left) ”
  &&  “ ((-1) <= right) ”
  &&  “ (right < n) ”
  &&  “ (((@Zlength PointF) (l)) = n) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (l)) ) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (l)) ) ”
  &&  “ forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa l ) /\ ((@In PointF) pb l )) /\ ((@In PointF) pc l )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) ))) ”
  &&  (PointFArray.full pts n l )))
  (fun '((_ as pts), ((_ as n), ((_ as left), (_ as right)))) (_ : unit) =>
  (EX (out: (@list PointF)) ,
  “ (pointf_permutation l out ) ”
  &&  “ (pointf_same_outside_range l out left right ) ”
  &&  “ (pointf_xy_sorted_range out left right ) ”
  &&  (PointFArray.full pts n out )))
  F.
End quicksort_xy_points.
Module partition_xy_points.
Definition default : naive_C_Rules.Spec ([ * struct "PointF"; i32; i32; i32], i32)%ctype :=
  fun F =>
ALL (l: (@list PointF)),
HoareFun ([ * struct "PointF"; i32; i32; i32], i32)%ctype
  (fun '((_ as pts), ((_ as n), ((_ as low), (_ as high)))) =>
  (“ (0 <= low) ”
  &&  “ (low <= high) ”
  &&  “ (high < n) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (((@Zlength PointF) (l)) = n) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (l)) ) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (l)) ) ”
  &&  “ forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa l ) /\ ((@In PointF) pb l )) /\ ((@In PointF) pc l )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) ))) ”
  &&  (PointFArray.full pts n l )))
  (fun '((_ as pts), ((_ as n), ((_ as low), (_ as high)))) retval =>
  (EX (out: (@list PointF)) ,
  “ (low <= retval) ”
  &&  “ (retval <= high) ”
  &&  “ (pointf_permutation l out ) ”
  &&  “ (pointf_same_outside_range l out low high ) ”
  &&  “ (pointf_xy_partitioned_at out low high retval ) ”
  &&  (PointFArray.full pts n out )))
  F.
End partition_xy_points.
Module swap_points.
Definition default : naive_C_Rules.Spec ([ * struct "PointF"; i32; i32; i32], void)%ctype :=
  fun F =>
ALL (l: (@list PointF)),
HoareFun ([ * struct "PointF"; i32; i32; i32], void)%ctype
  (fun '((_ as pts), ((_ as n), ((_ as i), (_ as j)))) =>
  (“ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < n) ”
  &&  “ (((@Zlength PointF) (l)) = n) ”
  &&  (PointFArray.full pts n l )))
  (fun '((_ as pts), ((_ as n), ((_ as i), (_ as j)))) (_ : unit) =>
  ((PointFArray.full pts n (pointf_swap (l) (i) (j)) )))
  F.
End swap_points.
Module point_cross.
Definition default : naive_C_Rules.Spec ([(CT_basic (CT_float)); (CT_basic (CT_float)); (CT_basic (CT_float)); (CT_basic (CT_float)); (CT_basic (CT_float)); (CT_basic (CT_float))], (CT_basic (CT_float)))%ctype :=
  fun F =>
HoareFun ([(CT_basic (CT_float)); (CT_basic (CT_float)); (CT_basic (CT_float)); (CT_basic (CT_float)); (CT_basic (CT_float)); (CT_basic (CT_float))], (CT_basic (CT_float)))%ctype
  (fun '((_ as ax), ((_ as ay), ((_ as bx), ((_ as b_y), ((_ as cx), (_ as cy)))))) =>
  (“ (fp32_isFinite (pointf_get_x ((pointf_mk (ax) (ay)))) ) ”
  &&  “ (fp32_isFinite (pointf_get_y ((pointf_mk (ax) (ay)))) ) ”
  &&  “ (fp32_isFinite (pointf_get_x ((pointf_mk (bx) (b_y)))) ) ”
  &&  “ (fp32_isFinite (pointf_get_y ((pointf_mk (bx) (b_y)))) ) ”
  &&  “ (fp32_isFinite (pointf_get_x ((pointf_mk (cx) (cy)))) ) ”
  &&  “ (fp32_isFinite (pointf_get_y ((pointf_mk (cx) (cy)))) ) ”
  &&  “ (fp32_isFinite (fp32_sub ((pointf_get_x ((pointf_mk (bx) (b_y))))) ((pointf_get_x ((pointf_mk (ax) (ay)))))) ) ”
  &&  “ (fp32_isFinite (fp32_sub ((pointf_get_y ((pointf_mk (cx) (cy))))) ((pointf_get_y ((pointf_mk (ax) (ay)))))) ) ”
  &&  “ (fp32_isFinite (fp32_sub ((pointf_get_y ((pointf_mk (bx) (b_y))))) ((pointf_get_y ((pointf_mk (ax) (ay)))))) ) ”
  &&  “ (fp32_isFinite (fp32_sub ((pointf_get_x ((pointf_mk (cx) (cy))))) ((pointf_get_x ((pointf_mk (ax) (ay)))))) ) ”
  &&  “ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x ((pointf_mk (bx) (b_y))))) ((pointf_get_x ((pointf_mk (ax) (ay))))))) ((fp32_sub ((pointf_get_y ((pointf_mk (cx) (cy))))) ((pointf_get_y ((pointf_mk (ax) (ay)))))))) ) ”
  &&  “ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y ((pointf_mk (bx) (b_y))))) ((pointf_get_y ((pointf_mk (ax) (ay))))))) ((fp32_sub ((pointf_get_x ((pointf_mk (cx) (cy))))) ((pointf_get_x ((pointf_mk (ax) (ay)))))))) ) ”
  &&  “ (fp32_isFinite (pointf_cross ((pointf_mk (ax) (ay))) ((pointf_mk (bx) (b_y))) ((pointf_mk (cx) (cy)))) ) ”
  &&  emp))
  (fun '((_ as ax), ((_ as ay), ((_ as bx), ((_ as b_y), ((_ as cx), (_ as cy)))))) retval =>
  (“ (fp32_eq retval (pointf_cross ((pointf_mk (ax) (ay))) ((pointf_mk (bx) (b_y))) ((pointf_mk (cx) (cy))))) ”
  &&  emp))
  F.
End point_cross.
Module point_cmp_xy.
Definition default : naive_C_Rules.Spec ([(CT_basic (CT_float)); (CT_basic (CT_float)); (CT_basic (CT_float)); (CT_basic (CT_float))], i32)%ctype :=
  fun F =>
HoareFun ([(CT_basic (CT_float)); (CT_basic (CT_float)); (CT_basic (CT_float)); (CT_basic (CT_float))], i32)%ctype
  (fun '((_ as ax), ((_ as ay), ((_ as bx), (_ as b_y)))) =>
  (“ (fp32_isFinite (pointf_get_x ((pointf_mk (ax) (ay)))) ) ”
  &&  “ (fp32_isFinite (pointf_get_y ((pointf_mk (ax) (ay)))) ) ”
  &&  “ (fp32_isFinite (pointf_get_x ((pointf_mk (bx) (b_y)))) ) ”
  &&  “ (fp32_isFinite (pointf_get_y ((pointf_mk (bx) (b_y)))) ) ”
  &&  emp))
  (fun '((_ as ax), ((_ as ay), ((_ as bx), (_ as b_y)))) retval =>
  (“ (retval = (pointf_cmp_xy ((pointf_mk (ax) (ay))) ((pointf_mk (bx) (b_y))))) ”
  &&  emp))
  F.
End point_cmp_xy.
End Specs.

Module FnPtrSpec.
Module convex_hull_float.
Definition default : Assertion :=
  func_ptr_spec ( &( "convex_hull_float" ) ) Specs.convex_hull_float.default.
End convex_hull_float.
Module andrew_build_from_sorted.
Definition default : Assertion :=
  func_ptr_spec ( &( "andrew_build_from_sorted" ) ) Specs.andrew_build_from_sorted.default.
End andrew_build_from_sorted.
Module quicksort_xy_points.
Definition default : Assertion :=
  func_ptr_spec ( &( "quicksort_xy_points" ) ) Specs.quicksort_xy_points.default.
End quicksort_xy_points.
Module partition_xy_points.
Definition default : Assertion :=
  func_ptr_spec ( &( "partition_xy_points" ) ) Specs.partition_xy_points.default.
End partition_xy_points.
Module swap_points.
Definition default : Assertion :=
  func_ptr_spec ( &( "swap_points" ) ) Specs.swap_points.default.
End swap_points.
Module point_cross.
Definition default : Assertion :=
  func_ptr_spec ( &( "point_cross" ) ) Specs.point_cross.default.
End point_cross.
Module point_cmp_xy.
Definition default : Assertion :=
  func_ptr_spec ( &( "point_cmp_xy" ) ) Specs.point_cmp_xy.default.
End point_cmp_xy.
End FnPtrSpec.

(*----- Function point_cmp_xy -----*)

Definition point_cmp_xy_safety_wit_1 :=
(
forall (ax: fp32) (ay: fp32) (bx: fp32) (b_y: fp32)  (PreH1 : (fp32_isFinite (pointf_get_x ((pointf_mk (ax) (ay)))) )) (PreH2 : (fp32_isFinite (pointf_get_y ((pointf_mk (ax) (ay)))) )) (PreH3 : (fp32_isFinite (pointf_get_x ((pointf_mk (bx) (b_y)))) )) (PreH4 : (fp32_isFinite (pointf_get_y ((pointf_mk (bx) (b_y)))) )),
  ((( &( "ax" ) )) # Float  |-> ax)
  **  ((( &( "ay" ) )) # Float  |-> ay)
  **  ((( &( "bx" ) )) # Float  |-> bx)
  **  ((( &( "b_y" ) )) # Float  |-> b_y)
|--
  “ (fp32_isFinite ax ) ”
  &&  “ (fp32_isFinite bx ) ”
) \/
(
forall (ax: fp32) (ay: fp32) (bx: fp32) (b_y: fp32)  (PreH1 : (fp32_isFinite (pointf_get_x ((pointf_mk (ax) (ay)))) )) (PreH2 : (fp32_isFinite (pointf_get_y ((pointf_mk (ax) (ay)))) )) (PreH3 : (fp32_isFinite (pointf_get_x ((pointf_mk (bx) (b_y)))) )) (PreH4 : (fp32_isFinite (pointf_get_y ((pointf_mk (bx) (b_y)))) )),
  ((( &( "ax" ) )) # Float  |-> ax)
  **  ((( &( "ay" ) )) # Float  |-> ay)
  **  ((( &( "bx" ) )) # Float  |-> bx)
  **  ((( &( "b_y" ) )) # Float  |-> b_y)
|--
  “ (fp32_isFinite ax ) ”
  &&  “ (fp32_isFinite bx ) ”
).

Definition point_cmp_xy_safety_wit_1_split_goal_1 :=
forall (ax: fp32) (ay: fp32) (bx: fp32) (b_y: fp32)  (PreH1 : (fp32_isFinite (pointf_get_x ((pointf_mk (ax) (ay)))) )) (PreH2 : (fp32_isFinite (pointf_get_y ((pointf_mk (ax) (ay)))) )) (PreH3 : (fp32_isFinite (pointf_get_x ((pointf_mk (bx) (b_y)))) )) (PreH4 : (fp32_isFinite (pointf_get_y ((pointf_mk (bx) (b_y)))) )),
  ((( &( "ax" ) )) # Float  |-> ax)
  **  ((( &( "ay" ) )) # Float  |-> ay)
  **  ((( &( "bx" ) )) # Float  |-> bx)
  **  ((( &( "b_y" ) )) # Float  |-> b_y)
|--
  “ (fp32_isFinite ax ) ”
.

Definition point_cmp_xy_safety_wit_1_split_goal_2 :=
forall (ax: fp32) (ay: fp32) (bx: fp32) (b_y: fp32)  (PreH1 : (fp32_isFinite (pointf_get_x ((pointf_mk (ax) (ay)))) )) (PreH2 : (fp32_isFinite (pointf_get_y ((pointf_mk (ax) (ay)))) )) (PreH3 : (fp32_isFinite (pointf_get_x ((pointf_mk (bx) (b_y)))) )) (PreH4 : (fp32_isFinite (pointf_get_y ((pointf_mk (bx) (b_y)))) )),
  ((( &( "ax" ) )) # Float  |-> ax)
  **  ((( &( "ay" ) )) # Float  |-> ay)
  **  ((( &( "bx" ) )) # Float  |-> bx)
  **  ((( &( "b_y" ) )) # Float  |-> b_y)
|--
  “ (fp32_isFinite bx ) ”
.

Definition point_cmp_xy_safety_wit_2 :=
forall (ax: fp32) (ay: fp32) (bx: fp32) (b_y: fp32)  (PreH1 : (fp32_lt ax bx )) (PreH2 : (fp32_isFinite (pointf_get_x ((pointf_mk (ax) (ay)))) )) (PreH3 : (fp32_isFinite (pointf_get_y ((pointf_mk (ax) (ay)))) )) (PreH4 : (fp32_isFinite (pointf_get_x ((pointf_mk (bx) (b_y)))) )) (PreH5 : (fp32_isFinite (pointf_get_y ((pointf_mk (bx) (b_y)))) )),
  ((( &( "ax" ) )) # Float  |-> ax)
  **  ((( &( "ay" ) )) # Float  |-> ay)
  **  ((( &( "bx" ) )) # Float  |-> bx)
  **  ((( &( "b_y" ) )) # Float  |-> b_y)
|--
  “ (1 <> (INT_MIN)) ”
.

Definition point_cmp_xy_safety_wit_3 :=
forall (ax: fp32) (ay: fp32) (bx: fp32) (b_y: fp32)  (PreH1 : (fp32_lt ax bx )) (PreH2 : (fp32_isFinite (pointf_get_x ((pointf_mk (ax) (ay)))) )) (PreH3 : (fp32_isFinite (pointf_get_y ((pointf_mk (ax) (ay)))) )) (PreH4 : (fp32_isFinite (pointf_get_x ((pointf_mk (bx) (b_y)))) )) (PreH5 : (fp32_isFinite (pointf_get_y ((pointf_mk (bx) (b_y)))) )),
  ((( &( "ax" ) )) # Float  |-> ax)
  **  ((( &( "ay" ) )) # Float  |-> ay)
  **  ((( &( "bx" ) )) # Float  |-> bx)
  **  ((( &( "b_y" ) )) # Float  |-> b_y)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition point_cmp_xy_safety_wit_4 :=
(
forall (ax: fp32) (ay: fp32) (bx: fp32) (b_y: fp32)  (PreH1 : (fp32_ge ax bx )) (PreH2 : (fp32_isFinite (pointf_get_x ((pointf_mk (ax) (ay)))) )) (PreH3 : (fp32_isFinite (pointf_get_y ((pointf_mk (ax) (ay)))) )) (PreH4 : (fp32_isFinite (pointf_get_x ((pointf_mk (bx) (b_y)))) )) (PreH5 : (fp32_isFinite (pointf_get_y ((pointf_mk (bx) (b_y)))) )),
  ((( &( "ax" ) )) # Float  |-> ax)
  **  ((( &( "ay" ) )) # Float  |-> ay)
  **  ((( &( "bx" ) )) # Float  |-> bx)
  **  ((( &( "b_y" ) )) # Float  |-> b_y)
|--
  “ (fp32_isFinite ax ) ”
  &&  “ (fp32_isFinite bx ) ”
) \/
(
forall (ax: fp32) (ay: fp32) (bx: fp32) (b_y: fp32)  (PreH1 : (fp32_ge ax bx )) (PreH2 : (fp32_isFinite (pointf_get_x ((pointf_mk (ax) (ay)))) )) (PreH3 : (fp32_isFinite (pointf_get_y ((pointf_mk (ax) (ay)))) )) (PreH4 : (fp32_isFinite (pointf_get_x ((pointf_mk (bx) (b_y)))) )) (PreH5 : (fp32_isFinite (pointf_get_y ((pointf_mk (bx) (b_y)))) )),
  ((( &( "ax" ) )) # Float  |-> ax)
  **  ((( &( "ay" ) )) # Float  |-> ay)
  **  ((( &( "bx" ) )) # Float  |-> bx)
  **  ((( &( "b_y" ) )) # Float  |-> b_y)
|--
  “ (fp32_isFinite ax ) ”
  &&  “ (fp32_isFinite bx ) ”
).

Definition point_cmp_xy_safety_wit_4_split_goal_1 :=
forall (ax: fp32) (ay: fp32) (bx: fp32) (b_y: fp32)  (PreH1 : (fp32_ge ax bx )) (PreH2 : (fp32_isFinite (pointf_get_x ((pointf_mk (ax) (ay)))) )) (PreH3 : (fp32_isFinite (pointf_get_y ((pointf_mk (ax) (ay)))) )) (PreH4 : (fp32_isFinite (pointf_get_x ((pointf_mk (bx) (b_y)))) )) (PreH5 : (fp32_isFinite (pointf_get_y ((pointf_mk (bx) (b_y)))) )),
  ((( &( "ax" ) )) # Float  |-> ax)
  **  ((( &( "ay" ) )) # Float  |-> ay)
  **  ((( &( "bx" ) )) # Float  |-> bx)
  **  ((( &( "b_y" ) )) # Float  |-> b_y)
|--
  “ (fp32_isFinite ax ) ”
.

Definition point_cmp_xy_safety_wit_4_split_goal_2 :=
forall (ax: fp32) (ay: fp32) (bx: fp32) (b_y: fp32)  (PreH1 : (fp32_ge ax bx )) (PreH2 : (fp32_isFinite (pointf_get_x ((pointf_mk (ax) (ay)))) )) (PreH3 : (fp32_isFinite (pointf_get_y ((pointf_mk (ax) (ay)))) )) (PreH4 : (fp32_isFinite (pointf_get_x ((pointf_mk (bx) (b_y)))) )) (PreH5 : (fp32_isFinite (pointf_get_y ((pointf_mk (bx) (b_y)))) )),
  ((( &( "ax" ) )) # Float  |-> ax)
  **  ((( &( "ay" ) )) # Float  |-> ay)
  **  ((( &( "bx" ) )) # Float  |-> bx)
  **  ((( &( "b_y" ) )) # Float  |-> b_y)
|--
  “ (fp32_isFinite bx ) ”
.

Definition point_cmp_xy_safety_wit_5 :=
forall (ax: fp32) (ay: fp32) (bx: fp32) (b_y: fp32)  (PreH1 : (fp32_gt ax bx )) (PreH2 : (fp32_ge ax bx )) (PreH3 : (fp32_isFinite (pointf_get_x ((pointf_mk (ax) (ay)))) )) (PreH4 : (fp32_isFinite (pointf_get_y ((pointf_mk (ax) (ay)))) )) (PreH5 : (fp32_isFinite (pointf_get_x ((pointf_mk (bx) (b_y)))) )) (PreH6 : (fp32_isFinite (pointf_get_y ((pointf_mk (bx) (b_y)))) )),
  ((( &( "ax" ) )) # Float  |-> ax)
  **  ((( &( "ay" ) )) # Float  |-> ay)
  **  ((( &( "bx" ) )) # Float  |-> bx)
  **  ((( &( "b_y" ) )) # Float  |-> b_y)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition point_cmp_xy_safety_wit_6 :=
(
forall (ax: fp32) (ay: fp32) (bx: fp32) (b_y: fp32)  (PreH1 : (fp32_le ax bx )) (PreH2 : (fp32_ge ax bx )) (PreH3 : (fp32_isFinite (pointf_get_x ((pointf_mk (ax) (ay)))) )) (PreH4 : (fp32_isFinite (pointf_get_y ((pointf_mk (ax) (ay)))) )) (PreH5 : (fp32_isFinite (pointf_get_x ((pointf_mk (bx) (b_y)))) )) (PreH6 : (fp32_isFinite (pointf_get_y ((pointf_mk (bx) (b_y)))) )),
  ((( &( "ax" ) )) # Float  |-> ax)
  **  ((( &( "ay" ) )) # Float  |-> ay)
  **  ((( &( "bx" ) )) # Float  |-> bx)
  **  ((( &( "b_y" ) )) # Float  |-> b_y)
|--
  “ (fp32_isFinite ay ) ”
  &&  “ (fp32_isFinite b_y ) ”
) \/
(
forall (ax: fp32) (ay: fp32) (bx: fp32) (b_y: fp32)  (PreH1 : (fp32_le ax bx )) (PreH2 : (fp32_ge ax bx )) (PreH3 : (fp32_isFinite (pointf_get_x ((pointf_mk (ax) (ay)))) )) (PreH4 : (fp32_isFinite (pointf_get_y ((pointf_mk (ax) (ay)))) )) (PreH5 : (fp32_isFinite (pointf_get_x ((pointf_mk (bx) (b_y)))) )) (PreH6 : (fp32_isFinite (pointf_get_y ((pointf_mk (bx) (b_y)))) )),
  ((( &( "ax" ) )) # Float  |-> ax)
  **  ((( &( "ay" ) )) # Float  |-> ay)
  **  ((( &( "bx" ) )) # Float  |-> bx)
  **  ((( &( "b_y" ) )) # Float  |-> b_y)
|--
  “ (fp32_isFinite ay ) ”
  &&  “ (fp32_isFinite b_y ) ”
).

Definition point_cmp_xy_safety_wit_6_split_goal_1 :=
forall (ax: fp32) (ay: fp32) (bx: fp32) (b_y: fp32)  (PreH1 : (fp32_le ax bx )) (PreH2 : (fp32_ge ax bx )) (PreH3 : (fp32_isFinite (pointf_get_x ((pointf_mk (ax) (ay)))) )) (PreH4 : (fp32_isFinite (pointf_get_y ((pointf_mk (ax) (ay)))) )) (PreH5 : (fp32_isFinite (pointf_get_x ((pointf_mk (bx) (b_y)))) )) (PreH6 : (fp32_isFinite (pointf_get_y ((pointf_mk (bx) (b_y)))) )),
  ((( &( "ax" ) )) # Float  |-> ax)
  **  ((( &( "ay" ) )) # Float  |-> ay)
  **  ((( &( "bx" ) )) # Float  |-> bx)
  **  ((( &( "b_y" ) )) # Float  |-> b_y)
|--
  “ (fp32_isFinite ay ) ”
.

Definition point_cmp_xy_safety_wit_6_split_goal_2 :=
forall (ax: fp32) (ay: fp32) (bx: fp32) (b_y: fp32)  (PreH1 : (fp32_le ax bx )) (PreH2 : (fp32_ge ax bx )) (PreH3 : (fp32_isFinite (pointf_get_x ((pointf_mk (ax) (ay)))) )) (PreH4 : (fp32_isFinite (pointf_get_y ((pointf_mk (ax) (ay)))) )) (PreH5 : (fp32_isFinite (pointf_get_x ((pointf_mk (bx) (b_y)))) )) (PreH6 : (fp32_isFinite (pointf_get_y ((pointf_mk (bx) (b_y)))) )),
  ((( &( "ax" ) )) # Float  |-> ax)
  **  ((( &( "ay" ) )) # Float  |-> ay)
  **  ((( &( "bx" ) )) # Float  |-> bx)
  **  ((( &( "b_y" ) )) # Float  |-> b_y)
|--
  “ (fp32_isFinite b_y ) ”
.

Definition point_cmp_xy_safety_wit_7 :=
forall (ax: fp32) (ay: fp32) (bx: fp32) (b_y: fp32)  (PreH1 : (fp32_lt ay b_y )) (PreH2 : (fp32_le ax bx )) (PreH3 : (fp32_ge ax bx )) (PreH4 : (fp32_isFinite (pointf_get_x ((pointf_mk (ax) (ay)))) )) (PreH5 : (fp32_isFinite (pointf_get_y ((pointf_mk (ax) (ay)))) )) (PreH6 : (fp32_isFinite (pointf_get_x ((pointf_mk (bx) (b_y)))) )) (PreH7 : (fp32_isFinite (pointf_get_y ((pointf_mk (bx) (b_y)))) )),
  ((( &( "ax" ) )) # Float  |-> ax)
  **  ((( &( "ay" ) )) # Float  |-> ay)
  **  ((( &( "bx" ) )) # Float  |-> bx)
  **  ((( &( "b_y" ) )) # Float  |-> b_y)
|--
  “ (1 <> (INT_MIN)) ”
.

Definition point_cmp_xy_safety_wit_8 :=
forall (ax: fp32) (ay: fp32) (bx: fp32) (b_y: fp32)  (PreH1 : (fp32_lt ay b_y )) (PreH2 : (fp32_le ax bx )) (PreH3 : (fp32_ge ax bx )) (PreH4 : (fp32_isFinite (pointf_get_x ((pointf_mk (ax) (ay)))) )) (PreH5 : (fp32_isFinite (pointf_get_y ((pointf_mk (ax) (ay)))) )) (PreH6 : (fp32_isFinite (pointf_get_x ((pointf_mk (bx) (b_y)))) )) (PreH7 : (fp32_isFinite (pointf_get_y ((pointf_mk (bx) (b_y)))) )),
  ((( &( "ax" ) )) # Float  |-> ax)
  **  ((( &( "ay" ) )) # Float  |-> ay)
  **  ((( &( "bx" ) )) # Float  |-> bx)
  **  ((( &( "b_y" ) )) # Float  |-> b_y)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition point_cmp_xy_safety_wit_9 :=
(
forall (ax: fp32) (ay: fp32) (bx: fp32) (b_y: fp32)  (PreH1 : (fp32_ge ay b_y )) (PreH2 : (fp32_le ax bx )) (PreH3 : (fp32_ge ax bx )) (PreH4 : (fp32_isFinite (pointf_get_x ((pointf_mk (ax) (ay)))) )) (PreH5 : (fp32_isFinite (pointf_get_y ((pointf_mk (ax) (ay)))) )) (PreH6 : (fp32_isFinite (pointf_get_x ((pointf_mk (bx) (b_y)))) )) (PreH7 : (fp32_isFinite (pointf_get_y ((pointf_mk (bx) (b_y)))) )),
  ((( &( "ax" ) )) # Float  |-> ax)
  **  ((( &( "ay" ) )) # Float  |-> ay)
  **  ((( &( "bx" ) )) # Float  |-> bx)
  **  ((( &( "b_y" ) )) # Float  |-> b_y)
|--
  “ (fp32_isFinite ay ) ”
  &&  “ (fp32_isFinite b_y ) ”
) \/
(
forall (ax: fp32) (ay: fp32) (bx: fp32) (b_y: fp32)  (PreH1 : (fp32_ge ay b_y )) (PreH2 : (fp32_le ax bx )) (PreH3 : (fp32_ge ax bx )) (PreH4 : (fp32_isFinite (pointf_get_x ((pointf_mk (ax) (ay)))) )) (PreH5 : (fp32_isFinite (pointf_get_y ((pointf_mk (ax) (ay)))) )) (PreH6 : (fp32_isFinite (pointf_get_x ((pointf_mk (bx) (b_y)))) )) (PreH7 : (fp32_isFinite (pointf_get_y ((pointf_mk (bx) (b_y)))) )),
  ((( &( "ax" ) )) # Float  |-> ax)
  **  ((( &( "ay" ) )) # Float  |-> ay)
  **  ((( &( "bx" ) )) # Float  |-> bx)
  **  ((( &( "b_y" ) )) # Float  |-> b_y)
|--
  “ (fp32_isFinite ay ) ”
  &&  “ (fp32_isFinite b_y ) ”
).

Definition point_cmp_xy_safety_wit_9_split_goal_1 :=
forall (ax: fp32) (ay: fp32) (bx: fp32) (b_y: fp32)  (PreH1 : (fp32_ge ay b_y )) (PreH2 : (fp32_le ax bx )) (PreH3 : (fp32_ge ax bx )) (PreH4 : (fp32_isFinite (pointf_get_x ((pointf_mk (ax) (ay)))) )) (PreH5 : (fp32_isFinite (pointf_get_y ((pointf_mk (ax) (ay)))) )) (PreH6 : (fp32_isFinite (pointf_get_x ((pointf_mk (bx) (b_y)))) )) (PreH7 : (fp32_isFinite (pointf_get_y ((pointf_mk (bx) (b_y)))) )),
  ((( &( "ax" ) )) # Float  |-> ax)
  **  ((( &( "ay" ) )) # Float  |-> ay)
  **  ((( &( "bx" ) )) # Float  |-> bx)
  **  ((( &( "b_y" ) )) # Float  |-> b_y)
|--
  “ (fp32_isFinite ay ) ”
.

Definition point_cmp_xy_safety_wit_9_split_goal_2 :=
forall (ax: fp32) (ay: fp32) (bx: fp32) (b_y: fp32)  (PreH1 : (fp32_ge ay b_y )) (PreH2 : (fp32_le ax bx )) (PreH3 : (fp32_ge ax bx )) (PreH4 : (fp32_isFinite (pointf_get_x ((pointf_mk (ax) (ay)))) )) (PreH5 : (fp32_isFinite (pointf_get_y ((pointf_mk (ax) (ay)))) )) (PreH6 : (fp32_isFinite (pointf_get_x ((pointf_mk (bx) (b_y)))) )) (PreH7 : (fp32_isFinite (pointf_get_y ((pointf_mk (bx) (b_y)))) )),
  ((( &( "ax" ) )) # Float  |-> ax)
  **  ((( &( "ay" ) )) # Float  |-> ay)
  **  ((( &( "bx" ) )) # Float  |-> bx)
  **  ((( &( "b_y" ) )) # Float  |-> b_y)
|--
  “ (fp32_isFinite b_y ) ”
.

Definition point_cmp_xy_safety_wit_10 :=
forall (ax: fp32) (ay: fp32) (bx: fp32) (b_y: fp32)  (PreH1 : (fp32_gt ay b_y )) (PreH2 : (fp32_ge ay b_y )) (PreH3 : (fp32_le ax bx )) (PreH4 : (fp32_ge ax bx )) (PreH5 : (fp32_isFinite (pointf_get_x ((pointf_mk (ax) (ay)))) )) (PreH6 : (fp32_isFinite (pointf_get_y ((pointf_mk (ax) (ay)))) )) (PreH7 : (fp32_isFinite (pointf_get_x ((pointf_mk (bx) (b_y)))) )) (PreH8 : (fp32_isFinite (pointf_get_y ((pointf_mk (bx) (b_y)))) )),
  ((( &( "ax" ) )) # Float  |-> ax)
  **  ((( &( "ay" ) )) # Float  |-> ay)
  **  ((( &( "bx" ) )) # Float  |-> bx)
  **  ((( &( "b_y" ) )) # Float  |-> b_y)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition point_cmp_xy_safety_wit_11 :=
forall (ax: fp32) (ay: fp32) (bx: fp32) (b_y: fp32)  (PreH1 : (fp32_le ay b_y )) (PreH2 : (fp32_ge ay b_y )) (PreH3 : (fp32_le ax bx )) (PreH4 : (fp32_ge ax bx )) (PreH5 : (fp32_isFinite (pointf_get_x ((pointf_mk (ax) (ay)))) )) (PreH6 : (fp32_isFinite (pointf_get_y ((pointf_mk (ax) (ay)))) )) (PreH7 : (fp32_isFinite (pointf_get_x ((pointf_mk (bx) (b_y)))) )) (PreH8 : (fp32_isFinite (pointf_get_y ((pointf_mk (bx) (b_y)))) )),
  ((( &( "ax" ) )) # Float  |-> ax)
  **  ((( &( "ay" ) )) # Float  |-> ay)
  **  ((( &( "bx" ) )) # Float  |-> bx)
  **  ((( &( "b_y" ) )) # Float  |-> b_y)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition point_cmp_xy_return_wit_1 :=
(
forall (ax: fp32) (ay: fp32) (bx: fp32) (b_y: fp32)  (PreH1 : (fp32_le ay b_y )) (PreH2 : (fp32_ge ay b_y )) (PreH3 : (fp32_le ax bx )) (PreH4 : (fp32_ge ax bx )) (PreH5 : (fp32_isFinite (pointf_get_x ((pointf_mk (ax) (ay)))) )) (PreH6 : (fp32_isFinite (pointf_get_y ((pointf_mk (ax) (ay)))) )) (PreH7 : (fp32_isFinite (pointf_get_x ((pointf_mk (bx) (b_y)))) )) (PreH8 : (fp32_isFinite (pointf_get_y ((pointf_mk (bx) (b_y)))) )),
  TT && emp 
|--
  “ (0 = (pointf_cmp_xy ((pointf_mk (ax) (ay))) ((pointf_mk (bx) (b_y))))) ”
  &&  emp
) \/
(
forall (ax: fp32) (ay: fp32) (bx: fp32) (b_y: fp32)  (PreH1 : (fp32_le ay b_y )) (PreH2 : (fp32_ge ay b_y )) (PreH3 : (fp32_le ax bx )) (PreH4 : (fp32_ge ax bx )) (PreH5 : (fp32_isFinite (pointf_get_x ((pointf_mk (ax) (ay)))) )) (PreH6 : (fp32_isFinite (pointf_get_y ((pointf_mk (ax) (ay)))) )) (PreH7 : (fp32_isFinite (pointf_get_x ((pointf_mk (bx) (b_y)))) )) (PreH8 : (fp32_isFinite (pointf_get_y ((pointf_mk (bx) (b_y)))) )),
  TT && emp 
|--
  “ (0 = (pointf_cmp_xy ((pointf_mk (ax) (ay))) ((pointf_mk (bx) (b_y))))) ”
  &&  emp
).

Definition point_cmp_xy_return_wit_1_split_goal_1 :=
forall (ax: fp32) (ay: fp32) (bx: fp32) (b_y: fp32)  (PreH1 : (fp32_le ay b_y )) (PreH2 : (fp32_ge ay b_y )) (PreH3 : (fp32_le ax bx )) (PreH4 : (fp32_ge ax bx )) (PreH5 : (fp32_isFinite (pointf_get_x ((pointf_mk (ax) (ay)))) )) (PreH6 : (fp32_isFinite (pointf_get_y ((pointf_mk (ax) (ay)))) )) (PreH7 : (fp32_isFinite (pointf_get_x ((pointf_mk (bx) (b_y)))) )) (PreH8 : (fp32_isFinite (pointf_get_y ((pointf_mk (bx) (b_y)))) )),
  (0 = (pointf_cmp_xy ((pointf_mk (ax) (ay))) ((pointf_mk (bx) (b_y)))))
.

Definition point_cmp_xy_return_wit_2 :=
(
forall (ax: fp32) (ay: fp32) (bx: fp32) (b_y: fp32)  (PreH1 : (fp32_gt ay b_y )) (PreH2 : (fp32_ge ay b_y )) (PreH3 : (fp32_le ax bx )) (PreH4 : (fp32_ge ax bx )) (PreH5 : (fp32_isFinite (pointf_get_x ((pointf_mk (ax) (ay)))) )) (PreH6 : (fp32_isFinite (pointf_get_y ((pointf_mk (ax) (ay)))) )) (PreH7 : (fp32_isFinite (pointf_get_x ((pointf_mk (bx) (b_y)))) )) (PreH8 : (fp32_isFinite (pointf_get_y ((pointf_mk (bx) (b_y)))) )),
  TT && emp 
|--
  “ (1 = (pointf_cmp_xy ((pointf_mk (ax) (ay))) ((pointf_mk (bx) (b_y))))) ”
  &&  emp
) \/
(
forall (ax: fp32) (ay: fp32) (bx: fp32) (b_y: fp32)  (PreH1 : (fp32_gt ay b_y )) (PreH2 : (fp32_ge ay b_y )) (PreH3 : (fp32_le ax bx )) (PreH4 : (fp32_ge ax bx )) (PreH5 : (fp32_isFinite (pointf_get_x ((pointf_mk (ax) (ay)))) )) (PreH6 : (fp32_isFinite (pointf_get_y ((pointf_mk (ax) (ay)))) )) (PreH7 : (fp32_isFinite (pointf_get_x ((pointf_mk (bx) (b_y)))) )) (PreH8 : (fp32_isFinite (pointf_get_y ((pointf_mk (bx) (b_y)))) )),
  TT && emp 
|--
  “ (1 = (pointf_cmp_xy ((pointf_mk (ax) (ay))) ((pointf_mk (bx) (b_y))))) ”
  &&  emp
).

Definition point_cmp_xy_return_wit_2_split_goal_1 :=
forall (ax: fp32) (ay: fp32) (bx: fp32) (b_y: fp32)  (PreH1 : (fp32_gt ay b_y )) (PreH2 : (fp32_ge ay b_y )) (PreH3 : (fp32_le ax bx )) (PreH4 : (fp32_ge ax bx )) (PreH5 : (fp32_isFinite (pointf_get_x ((pointf_mk (ax) (ay)))) )) (PreH6 : (fp32_isFinite (pointf_get_y ((pointf_mk (ax) (ay)))) )) (PreH7 : (fp32_isFinite (pointf_get_x ((pointf_mk (bx) (b_y)))) )) (PreH8 : (fp32_isFinite (pointf_get_y ((pointf_mk (bx) (b_y)))) )),
  (1 = (pointf_cmp_xy ((pointf_mk (ax) (ay))) ((pointf_mk (bx) (b_y)))))
.

Definition point_cmp_xy_return_wit_3 :=
(
forall (ax: fp32) (ay: fp32) (bx: fp32) (b_y: fp32)  (PreH1 : (fp32_lt ay b_y )) (PreH2 : (fp32_le ax bx )) (PreH3 : (fp32_ge ax bx )) (PreH4 : (fp32_isFinite (pointf_get_x ((pointf_mk (ax) (ay)))) )) (PreH5 : (fp32_isFinite (pointf_get_y ((pointf_mk (ax) (ay)))) )) (PreH6 : (fp32_isFinite (pointf_get_x ((pointf_mk (bx) (b_y)))) )) (PreH7 : (fp32_isFinite (pointf_get_y ((pointf_mk (bx) (b_y)))) )),
  TT && emp 
|--
  “ ((-1) = (pointf_cmp_xy ((pointf_mk (ax) (ay))) ((pointf_mk (bx) (b_y))))) ”
  &&  emp
) \/
(
forall (ax: fp32) (ay: fp32) (bx: fp32) (b_y: fp32)  (PreH1 : (fp32_lt ay b_y )) (PreH2 : (fp32_le ax bx )) (PreH3 : (fp32_ge ax bx )) (PreH4 : (fp32_isFinite (pointf_get_x ((pointf_mk (ax) (ay)))) )) (PreH5 : (fp32_isFinite (pointf_get_y ((pointf_mk (ax) (ay)))) )) (PreH6 : (fp32_isFinite (pointf_get_x ((pointf_mk (bx) (b_y)))) )) (PreH7 : (fp32_isFinite (pointf_get_y ((pointf_mk (bx) (b_y)))) )),
  TT && emp 
|--
  “ ((-1) = (pointf_cmp_xy ((pointf_mk (ax) (ay))) ((pointf_mk (bx) (b_y))))) ”
  &&  emp
).

Definition point_cmp_xy_return_wit_3_split_goal_1 :=
forall (ax: fp32) (ay: fp32) (bx: fp32) (b_y: fp32)  (PreH1 : (fp32_lt ay b_y )) (PreH2 : (fp32_le ax bx )) (PreH3 : (fp32_ge ax bx )) (PreH4 : (fp32_isFinite (pointf_get_x ((pointf_mk (ax) (ay)))) )) (PreH5 : (fp32_isFinite (pointf_get_y ((pointf_mk (ax) (ay)))) )) (PreH6 : (fp32_isFinite (pointf_get_x ((pointf_mk (bx) (b_y)))) )) (PreH7 : (fp32_isFinite (pointf_get_y ((pointf_mk (bx) (b_y)))) )),
  ((-1) = (pointf_cmp_xy ((pointf_mk (ax) (ay))) ((pointf_mk (bx) (b_y)))))
.

Definition point_cmp_xy_return_wit_4 :=
(
forall (ax: fp32) (ay: fp32) (bx: fp32) (b_y: fp32)  (PreH1 : (fp32_gt ax bx )) (PreH2 : (fp32_ge ax bx )) (PreH3 : (fp32_isFinite (pointf_get_x ((pointf_mk (ax) (ay)))) )) (PreH4 : (fp32_isFinite (pointf_get_y ((pointf_mk (ax) (ay)))) )) (PreH5 : (fp32_isFinite (pointf_get_x ((pointf_mk (bx) (b_y)))) )) (PreH6 : (fp32_isFinite (pointf_get_y ((pointf_mk (bx) (b_y)))) )),
  TT && emp 
|--
  “ (1 = (pointf_cmp_xy ((pointf_mk (ax) (ay))) ((pointf_mk (bx) (b_y))))) ”
  &&  emp
) \/
(
forall (ax: fp32) (ay: fp32) (bx: fp32) (b_y: fp32)  (PreH1 : (fp32_gt ax bx )) (PreH2 : (fp32_ge ax bx )) (PreH3 : (fp32_isFinite (pointf_get_x ((pointf_mk (ax) (ay)))) )) (PreH4 : (fp32_isFinite (pointf_get_y ((pointf_mk (ax) (ay)))) )) (PreH5 : (fp32_isFinite (pointf_get_x ((pointf_mk (bx) (b_y)))) )) (PreH6 : (fp32_isFinite (pointf_get_y ((pointf_mk (bx) (b_y)))) )),
  TT && emp 
|--
  “ (1 = (pointf_cmp_xy ((pointf_mk (ax) (ay))) ((pointf_mk (bx) (b_y))))) ”
  &&  emp
).

Definition point_cmp_xy_return_wit_4_split_goal_1 :=
forall (ax: fp32) (ay: fp32) (bx: fp32) (b_y: fp32)  (PreH1 : (fp32_gt ax bx )) (PreH2 : (fp32_ge ax bx )) (PreH3 : (fp32_isFinite (pointf_get_x ((pointf_mk (ax) (ay)))) )) (PreH4 : (fp32_isFinite (pointf_get_y ((pointf_mk (ax) (ay)))) )) (PreH5 : (fp32_isFinite (pointf_get_x ((pointf_mk (bx) (b_y)))) )) (PreH6 : (fp32_isFinite (pointf_get_y ((pointf_mk (bx) (b_y)))) )),
  (1 = (pointf_cmp_xy ((pointf_mk (ax) (ay))) ((pointf_mk (bx) (b_y)))))
.

Definition point_cmp_xy_return_wit_5 :=
(
forall (ax: fp32) (ay: fp32) (bx: fp32) (b_y: fp32)  (PreH1 : (fp32_lt ax bx )) (PreH2 : (fp32_isFinite (pointf_get_x ((pointf_mk (ax) (ay)))) )) (PreH3 : (fp32_isFinite (pointf_get_y ((pointf_mk (ax) (ay)))) )) (PreH4 : (fp32_isFinite (pointf_get_x ((pointf_mk (bx) (b_y)))) )) (PreH5 : (fp32_isFinite (pointf_get_y ((pointf_mk (bx) (b_y)))) )),
  TT && emp 
|--
  “ ((-1) = (pointf_cmp_xy ((pointf_mk (ax) (ay))) ((pointf_mk (bx) (b_y))))) ”
  &&  emp
) \/
(
forall (ax: fp32) (ay: fp32) (bx: fp32) (b_y: fp32)  (PreH1 : (fp32_lt ax bx )) (PreH2 : (fp32_isFinite (pointf_get_x ((pointf_mk (ax) (ay)))) )) (PreH3 : (fp32_isFinite (pointf_get_y ((pointf_mk (ax) (ay)))) )) (PreH4 : (fp32_isFinite (pointf_get_x ((pointf_mk (bx) (b_y)))) )) (PreH5 : (fp32_isFinite (pointf_get_y ((pointf_mk (bx) (b_y)))) )),
  TT && emp 
|--
  “ ((-1) = (pointf_cmp_xy ((pointf_mk (ax) (ay))) ((pointf_mk (bx) (b_y))))) ”
  &&  emp
).

Definition point_cmp_xy_return_wit_5_split_goal_1 :=
forall (ax: fp32) (ay: fp32) (bx: fp32) (b_y: fp32)  (PreH1 : (fp32_lt ax bx )) (PreH2 : (fp32_isFinite (pointf_get_x ((pointf_mk (ax) (ay)))) )) (PreH3 : (fp32_isFinite (pointf_get_y ((pointf_mk (ax) (ay)))) )) (PreH4 : (fp32_isFinite (pointf_get_x ((pointf_mk (bx) (b_y)))) )) (PreH5 : (fp32_isFinite (pointf_get_y ((pointf_mk (bx) (b_y)))) )),
  ((-1) = (pointf_cmp_xy ((pointf_mk (ax) (ay))) ((pointf_mk (bx) (b_y)))))
.

(*----- Function point_cross -----*)

Definition point_cross_safety_wit_1 :=
(
forall (ax: fp32) (ay: fp32) (bx: fp32) (b_y: fp32) (cx: fp32) (cy: fp32)  (PreH1 : (fp32_isFinite (pointf_get_x ((pointf_mk (ax) (ay)))) )) (PreH2 : (fp32_isFinite (pointf_get_y ((pointf_mk (ax) (ay)))) )) (PreH3 : (fp32_isFinite (pointf_get_x ((pointf_mk (bx) (b_y)))) )) (PreH4 : (fp32_isFinite (pointf_get_y ((pointf_mk (bx) (b_y)))) )) (PreH5 : (fp32_isFinite (pointf_get_x ((pointf_mk (cx) (cy)))) )) (PreH6 : (fp32_isFinite (pointf_get_y ((pointf_mk (cx) (cy)))) )) (PreH7 : (fp32_isFinite (fp32_sub ((pointf_get_x ((pointf_mk (bx) (b_y))))) ((pointf_get_x ((pointf_mk (ax) (ay)))))) )) (PreH8 : (fp32_isFinite (fp32_sub ((pointf_get_y ((pointf_mk (cx) (cy))))) ((pointf_get_y ((pointf_mk (ax) (ay)))))) )) (PreH9 : (fp32_isFinite (fp32_sub ((pointf_get_y ((pointf_mk (bx) (b_y))))) ((pointf_get_y ((pointf_mk (ax) (ay)))))) )) (PreH10 : (fp32_isFinite (fp32_sub ((pointf_get_x ((pointf_mk (cx) (cy))))) ((pointf_get_x ((pointf_mk (ax) (ay)))))) )) (PreH11 : (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x ((pointf_mk (bx) (b_y))))) ((pointf_get_x ((pointf_mk (ax) (ay))))))) ((fp32_sub ((pointf_get_y ((pointf_mk (cx) (cy))))) ((pointf_get_y ((pointf_mk (ax) (ay)))))))) )) (PreH12 : (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y ((pointf_mk (bx) (b_y))))) ((pointf_get_y ((pointf_mk (ax) (ay))))))) ((fp32_sub ((pointf_get_x ((pointf_mk (cx) (cy))))) ((pointf_get_x ((pointf_mk (ax) (ay)))))))) )) (PreH13 : (fp32_isFinite (pointf_cross ((pointf_mk (ax) (ay))) ((pointf_mk (bx) (b_y))) ((pointf_mk (cx) (cy)))) )),
  ((( &( "ax" ) )) # Float  |-> ax)
  **  ((( &( "ay" ) )) # Float  |-> ay)
  **  ((( &( "bx" ) )) # Float  |-> bx)
  **  ((( &( "b_y" ) )) # Float  |-> b_y)
  **  ((( &( "cx" ) )) # Float  |-> cx)
  **  ((( &( "cy" ) )) # Float  |-> cy)
|--
  “ (fp32_isFinite (fp32_sub ((fp32_mul ((fp32_sub (bx) (ax))) ((fp32_sub (cy) (ay))))) ((fp32_mul ((fp32_sub (b_y) (ay))) ((fp32_sub (cx) (ax)))))) ) ”
) \/
(
forall (ax: fp32) (ay: fp32) (bx: fp32) (b_y: fp32) (cx: fp32) (cy: fp32)  (PreH1 : (fp32_isFinite (pointf_get_x ((pointf_mk (ax) (ay)))) )) (PreH2 : (fp32_isFinite (pointf_get_y ((pointf_mk (ax) (ay)))) )) (PreH3 : (fp32_isFinite (pointf_get_x ((pointf_mk (bx) (b_y)))) )) (PreH4 : (fp32_isFinite (pointf_get_y ((pointf_mk (bx) (b_y)))) )) (PreH5 : (fp32_isFinite (pointf_get_x ((pointf_mk (cx) (cy)))) )) (PreH6 : (fp32_isFinite (pointf_get_y ((pointf_mk (cx) (cy)))) )) (PreH7 : (fp32_isFinite (fp32_sub ((pointf_get_x ((pointf_mk (bx) (b_y))))) ((pointf_get_x ((pointf_mk (ax) (ay)))))) )) (PreH8 : (fp32_isFinite (fp32_sub ((pointf_get_y ((pointf_mk (cx) (cy))))) ((pointf_get_y ((pointf_mk (ax) (ay)))))) )) (PreH9 : (fp32_isFinite (fp32_sub ((pointf_get_y ((pointf_mk (bx) (b_y))))) ((pointf_get_y ((pointf_mk (ax) (ay)))))) )) (PreH10 : (fp32_isFinite (fp32_sub ((pointf_get_x ((pointf_mk (cx) (cy))))) ((pointf_get_x ((pointf_mk (ax) (ay)))))) )) (PreH11 : (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x ((pointf_mk (bx) (b_y))))) ((pointf_get_x ((pointf_mk (ax) (ay))))))) ((fp32_sub ((pointf_get_y ((pointf_mk (cx) (cy))))) ((pointf_get_y ((pointf_mk (ax) (ay)))))))) )) (PreH12 : (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y ((pointf_mk (bx) (b_y))))) ((pointf_get_y ((pointf_mk (ax) (ay))))))) ((fp32_sub ((pointf_get_x ((pointf_mk (cx) (cy))))) ((pointf_get_x ((pointf_mk (ax) (ay)))))))) )) (PreH13 : (fp32_isFinite (pointf_cross ((pointf_mk (ax) (ay))) ((pointf_mk (bx) (b_y))) ((pointf_mk (cx) (cy)))) )),
  ((( &( "ax" ) )) # Float  |-> ax)
  **  ((( &( "ay" ) )) # Float  |-> ay)
  **  ((( &( "bx" ) )) # Float  |-> bx)
  **  ((( &( "b_y" ) )) # Float  |-> b_y)
  **  ((( &( "cx" ) )) # Float  |-> cx)
  **  ((( &( "cy" ) )) # Float  |-> cy)
|--
  “ (fp32_isFinite (fp32_sub ((fp32_mul ((fp32_sub (bx) (ax))) ((fp32_sub (cy) (ay))))) ((fp32_mul ((fp32_sub (b_y) (ay))) ((fp32_sub (cx) (ax)))))) ) ”
).

Definition point_cross_safety_wit_1_split_goal_1 :=
forall (ax: fp32) (ay: fp32) (bx: fp32) (b_y: fp32) (cx: fp32) (cy: fp32)  (PreH1 : (fp32_isFinite (pointf_get_x ((pointf_mk (ax) (ay)))) )) (PreH2 : (fp32_isFinite (pointf_get_y ((pointf_mk (ax) (ay)))) )) (PreH3 : (fp32_isFinite (pointf_get_x ((pointf_mk (bx) (b_y)))) )) (PreH4 : (fp32_isFinite (pointf_get_y ((pointf_mk (bx) (b_y)))) )) (PreH5 : (fp32_isFinite (pointf_get_x ((pointf_mk (cx) (cy)))) )) (PreH6 : (fp32_isFinite (pointf_get_y ((pointf_mk (cx) (cy)))) )) (PreH7 : (fp32_isFinite (fp32_sub ((pointf_get_x ((pointf_mk (bx) (b_y))))) ((pointf_get_x ((pointf_mk (ax) (ay)))))) )) (PreH8 : (fp32_isFinite (fp32_sub ((pointf_get_y ((pointf_mk (cx) (cy))))) ((pointf_get_y ((pointf_mk (ax) (ay)))))) )) (PreH9 : (fp32_isFinite (fp32_sub ((pointf_get_y ((pointf_mk (bx) (b_y))))) ((pointf_get_y ((pointf_mk (ax) (ay)))))) )) (PreH10 : (fp32_isFinite (fp32_sub ((pointf_get_x ((pointf_mk (cx) (cy))))) ((pointf_get_x ((pointf_mk (ax) (ay)))))) )) (PreH11 : (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x ((pointf_mk (bx) (b_y))))) ((pointf_get_x ((pointf_mk (ax) (ay))))))) ((fp32_sub ((pointf_get_y ((pointf_mk (cx) (cy))))) ((pointf_get_y ((pointf_mk (ax) (ay)))))))) )) (PreH12 : (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y ((pointf_mk (bx) (b_y))))) ((pointf_get_y ((pointf_mk (ax) (ay))))))) ((fp32_sub ((pointf_get_x ((pointf_mk (cx) (cy))))) ((pointf_get_x ((pointf_mk (ax) (ay)))))))) )) (PreH13 : (fp32_isFinite (pointf_cross ((pointf_mk (ax) (ay))) ((pointf_mk (bx) (b_y))) ((pointf_mk (cx) (cy)))) )),
  ((( &( "ax" ) )) # Float  |-> ax)
  **  ((( &( "ay" ) )) # Float  |-> ay)
  **  ((( &( "bx" ) )) # Float  |-> bx)
  **  ((( &( "b_y" ) )) # Float  |-> b_y)
  **  ((( &( "cx" ) )) # Float  |-> cx)
  **  ((( &( "cy" ) )) # Float  |-> cy)
|--
  “ (fp32_isFinite (fp32_sub ((fp32_mul ((fp32_sub (bx) (ax))) ((fp32_sub (cy) (ay))))) ((fp32_mul ((fp32_sub (b_y) (ay))) ((fp32_sub (cx) (ax)))))) ) ”
.

Definition point_cross_safety_wit_2 :=
(
forall (ax: fp32) (ay: fp32) (bx: fp32) (b_y: fp32) (cx: fp32) (cy: fp32)  (PreH1 : (fp32_isFinite (pointf_get_x ((pointf_mk (ax) (ay)))) )) (PreH2 : (fp32_isFinite (pointf_get_y ((pointf_mk (ax) (ay)))) )) (PreH3 : (fp32_isFinite (pointf_get_x ((pointf_mk (bx) (b_y)))) )) (PreH4 : (fp32_isFinite (pointf_get_y ((pointf_mk (bx) (b_y)))) )) (PreH5 : (fp32_isFinite (pointf_get_x ((pointf_mk (cx) (cy)))) )) (PreH6 : (fp32_isFinite (pointf_get_y ((pointf_mk (cx) (cy)))) )) (PreH7 : (fp32_isFinite (fp32_sub ((pointf_get_x ((pointf_mk (bx) (b_y))))) ((pointf_get_x ((pointf_mk (ax) (ay)))))) )) (PreH8 : (fp32_isFinite (fp32_sub ((pointf_get_y ((pointf_mk (cx) (cy))))) ((pointf_get_y ((pointf_mk (ax) (ay)))))) )) (PreH9 : (fp32_isFinite (fp32_sub ((pointf_get_y ((pointf_mk (bx) (b_y))))) ((pointf_get_y ((pointf_mk (ax) (ay)))))) )) (PreH10 : (fp32_isFinite (fp32_sub ((pointf_get_x ((pointf_mk (cx) (cy))))) ((pointf_get_x ((pointf_mk (ax) (ay)))))) )) (PreH11 : (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x ((pointf_mk (bx) (b_y))))) ((pointf_get_x ((pointf_mk (ax) (ay))))))) ((fp32_sub ((pointf_get_y ((pointf_mk (cx) (cy))))) ((pointf_get_y ((pointf_mk (ax) (ay)))))))) )) (PreH12 : (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y ((pointf_mk (bx) (b_y))))) ((pointf_get_y ((pointf_mk (ax) (ay))))))) ((fp32_sub ((pointf_get_x ((pointf_mk (cx) (cy))))) ((pointf_get_x ((pointf_mk (ax) (ay)))))))) )) (PreH13 : (fp32_isFinite (pointf_cross ((pointf_mk (ax) (ay))) ((pointf_mk (bx) (b_y))) ((pointf_mk (cx) (cy)))) )),
  ((( &( "ax" ) )) # Float  |-> ax)
  **  ((( &( "ay" ) )) # Float  |-> ay)
  **  ((( &( "bx" ) )) # Float  |-> bx)
  **  ((( &( "b_y" ) )) # Float  |-> b_y)
  **  ((( &( "cx" ) )) # Float  |-> cx)
  **  ((( &( "cy" ) )) # Float  |-> cy)
|--
  “ (fp32_isFinite (fp32_mul ((fp32_sub (b_y) (ay))) ((fp32_sub (cx) (ax)))) ) ”
) \/
(
forall (ax: fp32) (ay: fp32) (bx: fp32) (b_y: fp32) (cx: fp32) (cy: fp32)  (PreH1 : (fp32_isFinite (pointf_get_x ((pointf_mk (ax) (ay)))) )) (PreH2 : (fp32_isFinite (pointf_get_y ((pointf_mk (ax) (ay)))) )) (PreH3 : (fp32_isFinite (pointf_get_x ((pointf_mk (bx) (b_y)))) )) (PreH4 : (fp32_isFinite (pointf_get_y ((pointf_mk (bx) (b_y)))) )) (PreH5 : (fp32_isFinite (pointf_get_x ((pointf_mk (cx) (cy)))) )) (PreH6 : (fp32_isFinite (pointf_get_y ((pointf_mk (cx) (cy)))) )) (PreH7 : (fp32_isFinite (fp32_sub ((pointf_get_x ((pointf_mk (bx) (b_y))))) ((pointf_get_x ((pointf_mk (ax) (ay)))))) )) (PreH8 : (fp32_isFinite (fp32_sub ((pointf_get_y ((pointf_mk (cx) (cy))))) ((pointf_get_y ((pointf_mk (ax) (ay)))))) )) (PreH9 : (fp32_isFinite (fp32_sub ((pointf_get_y ((pointf_mk (bx) (b_y))))) ((pointf_get_y ((pointf_mk (ax) (ay)))))) )) (PreH10 : (fp32_isFinite (fp32_sub ((pointf_get_x ((pointf_mk (cx) (cy))))) ((pointf_get_x ((pointf_mk (ax) (ay)))))) )) (PreH11 : (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x ((pointf_mk (bx) (b_y))))) ((pointf_get_x ((pointf_mk (ax) (ay))))))) ((fp32_sub ((pointf_get_y ((pointf_mk (cx) (cy))))) ((pointf_get_y ((pointf_mk (ax) (ay)))))))) )) (PreH12 : (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y ((pointf_mk (bx) (b_y))))) ((pointf_get_y ((pointf_mk (ax) (ay))))))) ((fp32_sub ((pointf_get_x ((pointf_mk (cx) (cy))))) ((pointf_get_x ((pointf_mk (ax) (ay)))))))) )) (PreH13 : (fp32_isFinite (pointf_cross ((pointf_mk (ax) (ay))) ((pointf_mk (bx) (b_y))) ((pointf_mk (cx) (cy)))) )),
  ((( &( "ax" ) )) # Float  |-> ax)
  **  ((( &( "ay" ) )) # Float  |-> ay)
  **  ((( &( "bx" ) )) # Float  |-> bx)
  **  ((( &( "b_y" ) )) # Float  |-> b_y)
  **  ((( &( "cx" ) )) # Float  |-> cx)
  **  ((( &( "cy" ) )) # Float  |-> cy)
|--
  “ (fp32_isFinite (fp32_mul ((fp32_sub (b_y) (ay))) ((fp32_sub (cx) (ax)))) ) ”
).

Definition point_cross_safety_wit_2_split_goal_1 :=
forall (ax: fp32) (ay: fp32) (bx: fp32) (b_y: fp32) (cx: fp32) (cy: fp32)  (PreH1 : (fp32_isFinite (pointf_get_x ((pointf_mk (ax) (ay)))) )) (PreH2 : (fp32_isFinite (pointf_get_y ((pointf_mk (ax) (ay)))) )) (PreH3 : (fp32_isFinite (pointf_get_x ((pointf_mk (bx) (b_y)))) )) (PreH4 : (fp32_isFinite (pointf_get_y ((pointf_mk (bx) (b_y)))) )) (PreH5 : (fp32_isFinite (pointf_get_x ((pointf_mk (cx) (cy)))) )) (PreH6 : (fp32_isFinite (pointf_get_y ((pointf_mk (cx) (cy)))) )) (PreH7 : (fp32_isFinite (fp32_sub ((pointf_get_x ((pointf_mk (bx) (b_y))))) ((pointf_get_x ((pointf_mk (ax) (ay)))))) )) (PreH8 : (fp32_isFinite (fp32_sub ((pointf_get_y ((pointf_mk (cx) (cy))))) ((pointf_get_y ((pointf_mk (ax) (ay)))))) )) (PreH9 : (fp32_isFinite (fp32_sub ((pointf_get_y ((pointf_mk (bx) (b_y))))) ((pointf_get_y ((pointf_mk (ax) (ay)))))) )) (PreH10 : (fp32_isFinite (fp32_sub ((pointf_get_x ((pointf_mk (cx) (cy))))) ((pointf_get_x ((pointf_mk (ax) (ay)))))) )) (PreH11 : (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x ((pointf_mk (bx) (b_y))))) ((pointf_get_x ((pointf_mk (ax) (ay))))))) ((fp32_sub ((pointf_get_y ((pointf_mk (cx) (cy))))) ((pointf_get_y ((pointf_mk (ax) (ay)))))))) )) (PreH12 : (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y ((pointf_mk (bx) (b_y))))) ((pointf_get_y ((pointf_mk (ax) (ay))))))) ((fp32_sub ((pointf_get_x ((pointf_mk (cx) (cy))))) ((pointf_get_x ((pointf_mk (ax) (ay)))))))) )) (PreH13 : (fp32_isFinite (pointf_cross ((pointf_mk (ax) (ay))) ((pointf_mk (bx) (b_y))) ((pointf_mk (cx) (cy)))) )),
  ((( &( "ax" ) )) # Float  |-> ax)
  **  ((( &( "ay" ) )) # Float  |-> ay)
  **  ((( &( "bx" ) )) # Float  |-> bx)
  **  ((( &( "b_y" ) )) # Float  |-> b_y)
  **  ((( &( "cx" ) )) # Float  |-> cx)
  **  ((( &( "cy" ) )) # Float  |-> cy)
|--
  “ (fp32_isFinite (fp32_mul ((fp32_sub (b_y) (ay))) ((fp32_sub (cx) (ax)))) ) ”
.

Definition point_cross_safety_wit_3 :=
(
forall (ax: fp32) (ay: fp32) (bx: fp32) (b_y: fp32) (cx: fp32) (cy: fp32)  (PreH1 : (fp32_isFinite (pointf_get_x ((pointf_mk (ax) (ay)))) )) (PreH2 : (fp32_isFinite (pointf_get_y ((pointf_mk (ax) (ay)))) )) (PreH3 : (fp32_isFinite (pointf_get_x ((pointf_mk (bx) (b_y)))) )) (PreH4 : (fp32_isFinite (pointf_get_y ((pointf_mk (bx) (b_y)))) )) (PreH5 : (fp32_isFinite (pointf_get_x ((pointf_mk (cx) (cy)))) )) (PreH6 : (fp32_isFinite (pointf_get_y ((pointf_mk (cx) (cy)))) )) (PreH7 : (fp32_isFinite (fp32_sub ((pointf_get_x ((pointf_mk (bx) (b_y))))) ((pointf_get_x ((pointf_mk (ax) (ay)))))) )) (PreH8 : (fp32_isFinite (fp32_sub ((pointf_get_y ((pointf_mk (cx) (cy))))) ((pointf_get_y ((pointf_mk (ax) (ay)))))) )) (PreH9 : (fp32_isFinite (fp32_sub ((pointf_get_y ((pointf_mk (bx) (b_y))))) ((pointf_get_y ((pointf_mk (ax) (ay)))))) )) (PreH10 : (fp32_isFinite (fp32_sub ((pointf_get_x ((pointf_mk (cx) (cy))))) ((pointf_get_x ((pointf_mk (ax) (ay)))))) )) (PreH11 : (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x ((pointf_mk (bx) (b_y))))) ((pointf_get_x ((pointf_mk (ax) (ay))))))) ((fp32_sub ((pointf_get_y ((pointf_mk (cx) (cy))))) ((pointf_get_y ((pointf_mk (ax) (ay)))))))) )) (PreH12 : (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y ((pointf_mk (bx) (b_y))))) ((pointf_get_y ((pointf_mk (ax) (ay))))))) ((fp32_sub ((pointf_get_x ((pointf_mk (cx) (cy))))) ((pointf_get_x ((pointf_mk (ax) (ay)))))))) )) (PreH13 : (fp32_isFinite (pointf_cross ((pointf_mk (ax) (ay))) ((pointf_mk (bx) (b_y))) ((pointf_mk (cx) (cy)))) )),
  ((( &( "ax" ) )) # Float  |-> ax)
  **  ((( &( "ay" ) )) # Float  |-> ay)
  **  ((( &( "bx" ) )) # Float  |-> bx)
  **  ((( &( "b_y" ) )) # Float  |-> b_y)
  **  ((( &( "cx" ) )) # Float  |-> cx)
  **  ((( &( "cy" ) )) # Float  |-> cy)
|--
  “ (fp32_isFinite (fp32_sub (cx) (ax)) ) ”
) \/
(
forall (ax: fp32) (ay: fp32) (bx: fp32) (b_y: fp32) (cx: fp32) (cy: fp32)  (PreH1 : (fp32_isFinite (pointf_get_x ((pointf_mk (ax) (ay)))) )) (PreH2 : (fp32_isFinite (pointf_get_y ((pointf_mk (ax) (ay)))) )) (PreH3 : (fp32_isFinite (pointf_get_x ((pointf_mk (bx) (b_y)))) )) (PreH4 : (fp32_isFinite (pointf_get_y ((pointf_mk (bx) (b_y)))) )) (PreH5 : (fp32_isFinite (pointf_get_x ((pointf_mk (cx) (cy)))) )) (PreH6 : (fp32_isFinite (pointf_get_y ((pointf_mk (cx) (cy)))) )) (PreH7 : (fp32_isFinite (fp32_sub ((pointf_get_x ((pointf_mk (bx) (b_y))))) ((pointf_get_x ((pointf_mk (ax) (ay)))))) )) (PreH8 : (fp32_isFinite (fp32_sub ((pointf_get_y ((pointf_mk (cx) (cy))))) ((pointf_get_y ((pointf_mk (ax) (ay)))))) )) (PreH9 : (fp32_isFinite (fp32_sub ((pointf_get_y ((pointf_mk (bx) (b_y))))) ((pointf_get_y ((pointf_mk (ax) (ay)))))) )) (PreH10 : (fp32_isFinite (fp32_sub ((pointf_get_x ((pointf_mk (cx) (cy))))) ((pointf_get_x ((pointf_mk (ax) (ay)))))) )) (PreH11 : (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x ((pointf_mk (bx) (b_y))))) ((pointf_get_x ((pointf_mk (ax) (ay))))))) ((fp32_sub ((pointf_get_y ((pointf_mk (cx) (cy))))) ((pointf_get_y ((pointf_mk (ax) (ay)))))))) )) (PreH12 : (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y ((pointf_mk (bx) (b_y))))) ((pointf_get_y ((pointf_mk (ax) (ay))))))) ((fp32_sub ((pointf_get_x ((pointf_mk (cx) (cy))))) ((pointf_get_x ((pointf_mk (ax) (ay)))))))) )) (PreH13 : (fp32_isFinite (pointf_cross ((pointf_mk (ax) (ay))) ((pointf_mk (bx) (b_y))) ((pointf_mk (cx) (cy)))) )),
  ((( &( "ax" ) )) # Float  |-> ax)
  **  ((( &( "ay" ) )) # Float  |-> ay)
  **  ((( &( "bx" ) )) # Float  |-> bx)
  **  ((( &( "b_y" ) )) # Float  |-> b_y)
  **  ((( &( "cx" ) )) # Float  |-> cx)
  **  ((( &( "cy" ) )) # Float  |-> cy)
|--
  “ (fp32_isFinite (fp32_sub (cx) (ax)) ) ”
).

Definition point_cross_safety_wit_3_split_goal_1 :=
forall (ax: fp32) (ay: fp32) (bx: fp32) (b_y: fp32) (cx: fp32) (cy: fp32)  (PreH1 : (fp32_isFinite (pointf_get_x ((pointf_mk (ax) (ay)))) )) (PreH2 : (fp32_isFinite (pointf_get_y ((pointf_mk (ax) (ay)))) )) (PreH3 : (fp32_isFinite (pointf_get_x ((pointf_mk (bx) (b_y)))) )) (PreH4 : (fp32_isFinite (pointf_get_y ((pointf_mk (bx) (b_y)))) )) (PreH5 : (fp32_isFinite (pointf_get_x ((pointf_mk (cx) (cy)))) )) (PreH6 : (fp32_isFinite (pointf_get_y ((pointf_mk (cx) (cy)))) )) (PreH7 : (fp32_isFinite (fp32_sub ((pointf_get_x ((pointf_mk (bx) (b_y))))) ((pointf_get_x ((pointf_mk (ax) (ay)))))) )) (PreH8 : (fp32_isFinite (fp32_sub ((pointf_get_y ((pointf_mk (cx) (cy))))) ((pointf_get_y ((pointf_mk (ax) (ay)))))) )) (PreH9 : (fp32_isFinite (fp32_sub ((pointf_get_y ((pointf_mk (bx) (b_y))))) ((pointf_get_y ((pointf_mk (ax) (ay)))))) )) (PreH10 : (fp32_isFinite (fp32_sub ((pointf_get_x ((pointf_mk (cx) (cy))))) ((pointf_get_x ((pointf_mk (ax) (ay)))))) )) (PreH11 : (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x ((pointf_mk (bx) (b_y))))) ((pointf_get_x ((pointf_mk (ax) (ay))))))) ((fp32_sub ((pointf_get_y ((pointf_mk (cx) (cy))))) ((pointf_get_y ((pointf_mk (ax) (ay)))))))) )) (PreH12 : (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y ((pointf_mk (bx) (b_y))))) ((pointf_get_y ((pointf_mk (ax) (ay))))))) ((fp32_sub ((pointf_get_x ((pointf_mk (cx) (cy))))) ((pointf_get_x ((pointf_mk (ax) (ay)))))))) )) (PreH13 : (fp32_isFinite (pointf_cross ((pointf_mk (ax) (ay))) ((pointf_mk (bx) (b_y))) ((pointf_mk (cx) (cy)))) )),
  ((( &( "ax" ) )) # Float  |-> ax)
  **  ((( &( "ay" ) )) # Float  |-> ay)
  **  ((( &( "bx" ) )) # Float  |-> bx)
  **  ((( &( "b_y" ) )) # Float  |-> b_y)
  **  ((( &( "cx" ) )) # Float  |-> cx)
  **  ((( &( "cy" ) )) # Float  |-> cy)
|--
  “ (fp32_isFinite (fp32_sub (cx) (ax)) ) ”
.

Definition point_cross_safety_wit_4 :=
(
forall (ax: fp32) (ay: fp32) (bx: fp32) (b_y: fp32) (cx: fp32) (cy: fp32)  (PreH1 : (fp32_isFinite (pointf_get_x ((pointf_mk (ax) (ay)))) )) (PreH2 : (fp32_isFinite (pointf_get_y ((pointf_mk (ax) (ay)))) )) (PreH3 : (fp32_isFinite (pointf_get_x ((pointf_mk (bx) (b_y)))) )) (PreH4 : (fp32_isFinite (pointf_get_y ((pointf_mk (bx) (b_y)))) )) (PreH5 : (fp32_isFinite (pointf_get_x ((pointf_mk (cx) (cy)))) )) (PreH6 : (fp32_isFinite (pointf_get_y ((pointf_mk (cx) (cy)))) )) (PreH7 : (fp32_isFinite (fp32_sub ((pointf_get_x ((pointf_mk (bx) (b_y))))) ((pointf_get_x ((pointf_mk (ax) (ay)))))) )) (PreH8 : (fp32_isFinite (fp32_sub ((pointf_get_y ((pointf_mk (cx) (cy))))) ((pointf_get_y ((pointf_mk (ax) (ay)))))) )) (PreH9 : (fp32_isFinite (fp32_sub ((pointf_get_y ((pointf_mk (bx) (b_y))))) ((pointf_get_y ((pointf_mk (ax) (ay)))))) )) (PreH10 : (fp32_isFinite (fp32_sub ((pointf_get_x ((pointf_mk (cx) (cy))))) ((pointf_get_x ((pointf_mk (ax) (ay)))))) )) (PreH11 : (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x ((pointf_mk (bx) (b_y))))) ((pointf_get_x ((pointf_mk (ax) (ay))))))) ((fp32_sub ((pointf_get_y ((pointf_mk (cx) (cy))))) ((pointf_get_y ((pointf_mk (ax) (ay)))))))) )) (PreH12 : (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y ((pointf_mk (bx) (b_y))))) ((pointf_get_y ((pointf_mk (ax) (ay))))))) ((fp32_sub ((pointf_get_x ((pointf_mk (cx) (cy))))) ((pointf_get_x ((pointf_mk (ax) (ay)))))))) )) (PreH13 : (fp32_isFinite (pointf_cross ((pointf_mk (ax) (ay))) ((pointf_mk (bx) (b_y))) ((pointf_mk (cx) (cy)))) )),
  ((( &( "ax" ) )) # Float  |-> ax)
  **  ((( &( "ay" ) )) # Float  |-> ay)
  **  ((( &( "bx" ) )) # Float  |-> bx)
  **  ((( &( "b_y" ) )) # Float  |-> b_y)
  **  ((( &( "cx" ) )) # Float  |-> cx)
  **  ((( &( "cy" ) )) # Float  |-> cy)
|--
  “ (fp32_isFinite (fp32_sub (b_y) (ay)) ) ”
) \/
(
forall (ax: fp32) (ay: fp32) (bx: fp32) (b_y: fp32) (cx: fp32) (cy: fp32)  (PreH1 : (fp32_isFinite (pointf_get_x ((pointf_mk (ax) (ay)))) )) (PreH2 : (fp32_isFinite (pointf_get_y ((pointf_mk (ax) (ay)))) )) (PreH3 : (fp32_isFinite (pointf_get_x ((pointf_mk (bx) (b_y)))) )) (PreH4 : (fp32_isFinite (pointf_get_y ((pointf_mk (bx) (b_y)))) )) (PreH5 : (fp32_isFinite (pointf_get_x ((pointf_mk (cx) (cy)))) )) (PreH6 : (fp32_isFinite (pointf_get_y ((pointf_mk (cx) (cy)))) )) (PreH7 : (fp32_isFinite (fp32_sub ((pointf_get_x ((pointf_mk (bx) (b_y))))) ((pointf_get_x ((pointf_mk (ax) (ay)))))) )) (PreH8 : (fp32_isFinite (fp32_sub ((pointf_get_y ((pointf_mk (cx) (cy))))) ((pointf_get_y ((pointf_mk (ax) (ay)))))) )) (PreH9 : (fp32_isFinite (fp32_sub ((pointf_get_y ((pointf_mk (bx) (b_y))))) ((pointf_get_y ((pointf_mk (ax) (ay)))))) )) (PreH10 : (fp32_isFinite (fp32_sub ((pointf_get_x ((pointf_mk (cx) (cy))))) ((pointf_get_x ((pointf_mk (ax) (ay)))))) )) (PreH11 : (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x ((pointf_mk (bx) (b_y))))) ((pointf_get_x ((pointf_mk (ax) (ay))))))) ((fp32_sub ((pointf_get_y ((pointf_mk (cx) (cy))))) ((pointf_get_y ((pointf_mk (ax) (ay)))))))) )) (PreH12 : (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y ((pointf_mk (bx) (b_y))))) ((pointf_get_y ((pointf_mk (ax) (ay))))))) ((fp32_sub ((pointf_get_x ((pointf_mk (cx) (cy))))) ((pointf_get_x ((pointf_mk (ax) (ay)))))))) )) (PreH13 : (fp32_isFinite (pointf_cross ((pointf_mk (ax) (ay))) ((pointf_mk (bx) (b_y))) ((pointf_mk (cx) (cy)))) )),
  ((( &( "ax" ) )) # Float  |-> ax)
  **  ((( &( "ay" ) )) # Float  |-> ay)
  **  ((( &( "bx" ) )) # Float  |-> bx)
  **  ((( &( "b_y" ) )) # Float  |-> b_y)
  **  ((( &( "cx" ) )) # Float  |-> cx)
  **  ((( &( "cy" ) )) # Float  |-> cy)
|--
  “ (fp32_isFinite (fp32_sub (b_y) (ay)) ) ”
).

Definition point_cross_safety_wit_4_split_goal_1 :=
forall (ax: fp32) (ay: fp32) (bx: fp32) (b_y: fp32) (cx: fp32) (cy: fp32)  (PreH1 : (fp32_isFinite (pointf_get_x ((pointf_mk (ax) (ay)))) )) (PreH2 : (fp32_isFinite (pointf_get_y ((pointf_mk (ax) (ay)))) )) (PreH3 : (fp32_isFinite (pointf_get_x ((pointf_mk (bx) (b_y)))) )) (PreH4 : (fp32_isFinite (pointf_get_y ((pointf_mk (bx) (b_y)))) )) (PreH5 : (fp32_isFinite (pointf_get_x ((pointf_mk (cx) (cy)))) )) (PreH6 : (fp32_isFinite (pointf_get_y ((pointf_mk (cx) (cy)))) )) (PreH7 : (fp32_isFinite (fp32_sub ((pointf_get_x ((pointf_mk (bx) (b_y))))) ((pointf_get_x ((pointf_mk (ax) (ay)))))) )) (PreH8 : (fp32_isFinite (fp32_sub ((pointf_get_y ((pointf_mk (cx) (cy))))) ((pointf_get_y ((pointf_mk (ax) (ay)))))) )) (PreH9 : (fp32_isFinite (fp32_sub ((pointf_get_y ((pointf_mk (bx) (b_y))))) ((pointf_get_y ((pointf_mk (ax) (ay)))))) )) (PreH10 : (fp32_isFinite (fp32_sub ((pointf_get_x ((pointf_mk (cx) (cy))))) ((pointf_get_x ((pointf_mk (ax) (ay)))))) )) (PreH11 : (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x ((pointf_mk (bx) (b_y))))) ((pointf_get_x ((pointf_mk (ax) (ay))))))) ((fp32_sub ((pointf_get_y ((pointf_mk (cx) (cy))))) ((pointf_get_y ((pointf_mk (ax) (ay)))))))) )) (PreH12 : (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y ((pointf_mk (bx) (b_y))))) ((pointf_get_y ((pointf_mk (ax) (ay))))))) ((fp32_sub ((pointf_get_x ((pointf_mk (cx) (cy))))) ((pointf_get_x ((pointf_mk (ax) (ay)))))))) )) (PreH13 : (fp32_isFinite (pointf_cross ((pointf_mk (ax) (ay))) ((pointf_mk (bx) (b_y))) ((pointf_mk (cx) (cy)))) )),
  ((( &( "ax" ) )) # Float  |-> ax)
  **  ((( &( "ay" ) )) # Float  |-> ay)
  **  ((( &( "bx" ) )) # Float  |-> bx)
  **  ((( &( "b_y" ) )) # Float  |-> b_y)
  **  ((( &( "cx" ) )) # Float  |-> cx)
  **  ((( &( "cy" ) )) # Float  |-> cy)
|--
  “ (fp32_isFinite (fp32_sub (b_y) (ay)) ) ”
.

Definition point_cross_safety_wit_5 :=
(
forall (ax: fp32) (ay: fp32) (bx: fp32) (b_y: fp32) (cx: fp32) (cy: fp32)  (PreH1 : (fp32_isFinite (pointf_get_x ((pointf_mk (ax) (ay)))) )) (PreH2 : (fp32_isFinite (pointf_get_y ((pointf_mk (ax) (ay)))) )) (PreH3 : (fp32_isFinite (pointf_get_x ((pointf_mk (bx) (b_y)))) )) (PreH4 : (fp32_isFinite (pointf_get_y ((pointf_mk (bx) (b_y)))) )) (PreH5 : (fp32_isFinite (pointf_get_x ((pointf_mk (cx) (cy)))) )) (PreH6 : (fp32_isFinite (pointf_get_y ((pointf_mk (cx) (cy)))) )) (PreH7 : (fp32_isFinite (fp32_sub ((pointf_get_x ((pointf_mk (bx) (b_y))))) ((pointf_get_x ((pointf_mk (ax) (ay)))))) )) (PreH8 : (fp32_isFinite (fp32_sub ((pointf_get_y ((pointf_mk (cx) (cy))))) ((pointf_get_y ((pointf_mk (ax) (ay)))))) )) (PreH9 : (fp32_isFinite (fp32_sub ((pointf_get_y ((pointf_mk (bx) (b_y))))) ((pointf_get_y ((pointf_mk (ax) (ay)))))) )) (PreH10 : (fp32_isFinite (fp32_sub ((pointf_get_x ((pointf_mk (cx) (cy))))) ((pointf_get_x ((pointf_mk (ax) (ay)))))) )) (PreH11 : (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x ((pointf_mk (bx) (b_y))))) ((pointf_get_x ((pointf_mk (ax) (ay))))))) ((fp32_sub ((pointf_get_y ((pointf_mk (cx) (cy))))) ((pointf_get_y ((pointf_mk (ax) (ay)))))))) )) (PreH12 : (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y ((pointf_mk (bx) (b_y))))) ((pointf_get_y ((pointf_mk (ax) (ay))))))) ((fp32_sub ((pointf_get_x ((pointf_mk (cx) (cy))))) ((pointf_get_x ((pointf_mk (ax) (ay)))))))) )) (PreH13 : (fp32_isFinite (pointf_cross ((pointf_mk (ax) (ay))) ((pointf_mk (bx) (b_y))) ((pointf_mk (cx) (cy)))) )),
  ((( &( "ax" ) )) # Float  |-> ax)
  **  ((( &( "ay" ) )) # Float  |-> ay)
  **  ((( &( "bx" ) )) # Float  |-> bx)
  **  ((( &( "b_y" ) )) # Float  |-> b_y)
  **  ((( &( "cx" ) )) # Float  |-> cx)
  **  ((( &( "cy" ) )) # Float  |-> cy)
|--
  “ (fp32_isFinite (fp32_mul ((fp32_sub (bx) (ax))) ((fp32_sub (cy) (ay)))) ) ”
) \/
(
forall (ax: fp32) (ay: fp32) (bx: fp32) (b_y: fp32) (cx: fp32) (cy: fp32)  (PreH1 : (fp32_isFinite (pointf_get_x ((pointf_mk (ax) (ay)))) )) (PreH2 : (fp32_isFinite (pointf_get_y ((pointf_mk (ax) (ay)))) )) (PreH3 : (fp32_isFinite (pointf_get_x ((pointf_mk (bx) (b_y)))) )) (PreH4 : (fp32_isFinite (pointf_get_y ((pointf_mk (bx) (b_y)))) )) (PreH5 : (fp32_isFinite (pointf_get_x ((pointf_mk (cx) (cy)))) )) (PreH6 : (fp32_isFinite (pointf_get_y ((pointf_mk (cx) (cy)))) )) (PreH7 : (fp32_isFinite (fp32_sub ((pointf_get_x ((pointf_mk (bx) (b_y))))) ((pointf_get_x ((pointf_mk (ax) (ay)))))) )) (PreH8 : (fp32_isFinite (fp32_sub ((pointf_get_y ((pointf_mk (cx) (cy))))) ((pointf_get_y ((pointf_mk (ax) (ay)))))) )) (PreH9 : (fp32_isFinite (fp32_sub ((pointf_get_y ((pointf_mk (bx) (b_y))))) ((pointf_get_y ((pointf_mk (ax) (ay)))))) )) (PreH10 : (fp32_isFinite (fp32_sub ((pointf_get_x ((pointf_mk (cx) (cy))))) ((pointf_get_x ((pointf_mk (ax) (ay)))))) )) (PreH11 : (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x ((pointf_mk (bx) (b_y))))) ((pointf_get_x ((pointf_mk (ax) (ay))))))) ((fp32_sub ((pointf_get_y ((pointf_mk (cx) (cy))))) ((pointf_get_y ((pointf_mk (ax) (ay)))))))) )) (PreH12 : (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y ((pointf_mk (bx) (b_y))))) ((pointf_get_y ((pointf_mk (ax) (ay))))))) ((fp32_sub ((pointf_get_x ((pointf_mk (cx) (cy))))) ((pointf_get_x ((pointf_mk (ax) (ay)))))))) )) (PreH13 : (fp32_isFinite (pointf_cross ((pointf_mk (ax) (ay))) ((pointf_mk (bx) (b_y))) ((pointf_mk (cx) (cy)))) )),
  ((( &( "ax" ) )) # Float  |-> ax)
  **  ((( &( "ay" ) )) # Float  |-> ay)
  **  ((( &( "bx" ) )) # Float  |-> bx)
  **  ((( &( "b_y" ) )) # Float  |-> b_y)
  **  ((( &( "cx" ) )) # Float  |-> cx)
  **  ((( &( "cy" ) )) # Float  |-> cy)
|--
  “ (fp32_isFinite (fp32_mul ((fp32_sub (bx) (ax))) ((fp32_sub (cy) (ay)))) ) ”
).

Definition point_cross_safety_wit_5_split_goal_1 :=
forall (ax: fp32) (ay: fp32) (bx: fp32) (b_y: fp32) (cx: fp32) (cy: fp32)  (PreH1 : (fp32_isFinite (pointf_get_x ((pointf_mk (ax) (ay)))) )) (PreH2 : (fp32_isFinite (pointf_get_y ((pointf_mk (ax) (ay)))) )) (PreH3 : (fp32_isFinite (pointf_get_x ((pointf_mk (bx) (b_y)))) )) (PreH4 : (fp32_isFinite (pointf_get_y ((pointf_mk (bx) (b_y)))) )) (PreH5 : (fp32_isFinite (pointf_get_x ((pointf_mk (cx) (cy)))) )) (PreH6 : (fp32_isFinite (pointf_get_y ((pointf_mk (cx) (cy)))) )) (PreH7 : (fp32_isFinite (fp32_sub ((pointf_get_x ((pointf_mk (bx) (b_y))))) ((pointf_get_x ((pointf_mk (ax) (ay)))))) )) (PreH8 : (fp32_isFinite (fp32_sub ((pointf_get_y ((pointf_mk (cx) (cy))))) ((pointf_get_y ((pointf_mk (ax) (ay)))))) )) (PreH9 : (fp32_isFinite (fp32_sub ((pointf_get_y ((pointf_mk (bx) (b_y))))) ((pointf_get_y ((pointf_mk (ax) (ay)))))) )) (PreH10 : (fp32_isFinite (fp32_sub ((pointf_get_x ((pointf_mk (cx) (cy))))) ((pointf_get_x ((pointf_mk (ax) (ay)))))) )) (PreH11 : (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x ((pointf_mk (bx) (b_y))))) ((pointf_get_x ((pointf_mk (ax) (ay))))))) ((fp32_sub ((pointf_get_y ((pointf_mk (cx) (cy))))) ((pointf_get_y ((pointf_mk (ax) (ay)))))))) )) (PreH12 : (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y ((pointf_mk (bx) (b_y))))) ((pointf_get_y ((pointf_mk (ax) (ay))))))) ((fp32_sub ((pointf_get_x ((pointf_mk (cx) (cy))))) ((pointf_get_x ((pointf_mk (ax) (ay)))))))) )) (PreH13 : (fp32_isFinite (pointf_cross ((pointf_mk (ax) (ay))) ((pointf_mk (bx) (b_y))) ((pointf_mk (cx) (cy)))) )),
  ((( &( "ax" ) )) # Float  |-> ax)
  **  ((( &( "ay" ) )) # Float  |-> ay)
  **  ((( &( "bx" ) )) # Float  |-> bx)
  **  ((( &( "b_y" ) )) # Float  |-> b_y)
  **  ((( &( "cx" ) )) # Float  |-> cx)
  **  ((( &( "cy" ) )) # Float  |-> cy)
|--
  “ (fp32_isFinite (fp32_mul ((fp32_sub (bx) (ax))) ((fp32_sub (cy) (ay)))) ) ”
.

Definition point_cross_safety_wit_6 :=
(
forall (ax: fp32) (ay: fp32) (bx: fp32) (b_y: fp32) (cx: fp32) (cy: fp32)  (PreH1 : (fp32_isFinite (pointf_get_x ((pointf_mk (ax) (ay)))) )) (PreH2 : (fp32_isFinite (pointf_get_y ((pointf_mk (ax) (ay)))) )) (PreH3 : (fp32_isFinite (pointf_get_x ((pointf_mk (bx) (b_y)))) )) (PreH4 : (fp32_isFinite (pointf_get_y ((pointf_mk (bx) (b_y)))) )) (PreH5 : (fp32_isFinite (pointf_get_x ((pointf_mk (cx) (cy)))) )) (PreH6 : (fp32_isFinite (pointf_get_y ((pointf_mk (cx) (cy)))) )) (PreH7 : (fp32_isFinite (fp32_sub ((pointf_get_x ((pointf_mk (bx) (b_y))))) ((pointf_get_x ((pointf_mk (ax) (ay)))))) )) (PreH8 : (fp32_isFinite (fp32_sub ((pointf_get_y ((pointf_mk (cx) (cy))))) ((pointf_get_y ((pointf_mk (ax) (ay)))))) )) (PreH9 : (fp32_isFinite (fp32_sub ((pointf_get_y ((pointf_mk (bx) (b_y))))) ((pointf_get_y ((pointf_mk (ax) (ay)))))) )) (PreH10 : (fp32_isFinite (fp32_sub ((pointf_get_x ((pointf_mk (cx) (cy))))) ((pointf_get_x ((pointf_mk (ax) (ay)))))) )) (PreH11 : (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x ((pointf_mk (bx) (b_y))))) ((pointf_get_x ((pointf_mk (ax) (ay))))))) ((fp32_sub ((pointf_get_y ((pointf_mk (cx) (cy))))) ((pointf_get_y ((pointf_mk (ax) (ay)))))))) )) (PreH12 : (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y ((pointf_mk (bx) (b_y))))) ((pointf_get_y ((pointf_mk (ax) (ay))))))) ((fp32_sub ((pointf_get_x ((pointf_mk (cx) (cy))))) ((pointf_get_x ((pointf_mk (ax) (ay)))))))) )) (PreH13 : (fp32_isFinite (pointf_cross ((pointf_mk (ax) (ay))) ((pointf_mk (bx) (b_y))) ((pointf_mk (cx) (cy)))) )),
  ((( &( "ax" ) )) # Float  |-> ax)
  **  ((( &( "ay" ) )) # Float  |-> ay)
  **  ((( &( "bx" ) )) # Float  |-> bx)
  **  ((( &( "b_y" ) )) # Float  |-> b_y)
  **  ((( &( "cx" ) )) # Float  |-> cx)
  **  ((( &( "cy" ) )) # Float  |-> cy)
|--
  “ (fp32_isFinite (fp32_sub (cy) (ay)) ) ”
) \/
(
forall (ax: fp32) (ay: fp32) (bx: fp32) (b_y: fp32) (cx: fp32) (cy: fp32)  (PreH1 : (fp32_isFinite (pointf_get_x ((pointf_mk (ax) (ay)))) )) (PreH2 : (fp32_isFinite (pointf_get_y ((pointf_mk (ax) (ay)))) )) (PreH3 : (fp32_isFinite (pointf_get_x ((pointf_mk (bx) (b_y)))) )) (PreH4 : (fp32_isFinite (pointf_get_y ((pointf_mk (bx) (b_y)))) )) (PreH5 : (fp32_isFinite (pointf_get_x ((pointf_mk (cx) (cy)))) )) (PreH6 : (fp32_isFinite (pointf_get_y ((pointf_mk (cx) (cy)))) )) (PreH7 : (fp32_isFinite (fp32_sub ((pointf_get_x ((pointf_mk (bx) (b_y))))) ((pointf_get_x ((pointf_mk (ax) (ay)))))) )) (PreH8 : (fp32_isFinite (fp32_sub ((pointf_get_y ((pointf_mk (cx) (cy))))) ((pointf_get_y ((pointf_mk (ax) (ay)))))) )) (PreH9 : (fp32_isFinite (fp32_sub ((pointf_get_y ((pointf_mk (bx) (b_y))))) ((pointf_get_y ((pointf_mk (ax) (ay)))))) )) (PreH10 : (fp32_isFinite (fp32_sub ((pointf_get_x ((pointf_mk (cx) (cy))))) ((pointf_get_x ((pointf_mk (ax) (ay)))))) )) (PreH11 : (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x ((pointf_mk (bx) (b_y))))) ((pointf_get_x ((pointf_mk (ax) (ay))))))) ((fp32_sub ((pointf_get_y ((pointf_mk (cx) (cy))))) ((pointf_get_y ((pointf_mk (ax) (ay)))))))) )) (PreH12 : (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y ((pointf_mk (bx) (b_y))))) ((pointf_get_y ((pointf_mk (ax) (ay))))))) ((fp32_sub ((pointf_get_x ((pointf_mk (cx) (cy))))) ((pointf_get_x ((pointf_mk (ax) (ay)))))))) )) (PreH13 : (fp32_isFinite (pointf_cross ((pointf_mk (ax) (ay))) ((pointf_mk (bx) (b_y))) ((pointf_mk (cx) (cy)))) )),
  ((( &( "ax" ) )) # Float  |-> ax)
  **  ((( &( "ay" ) )) # Float  |-> ay)
  **  ((( &( "bx" ) )) # Float  |-> bx)
  **  ((( &( "b_y" ) )) # Float  |-> b_y)
  **  ((( &( "cx" ) )) # Float  |-> cx)
  **  ((( &( "cy" ) )) # Float  |-> cy)
|--
  “ (fp32_isFinite (fp32_sub (cy) (ay)) ) ”
).

Definition point_cross_safety_wit_6_split_goal_1 :=
forall (ax: fp32) (ay: fp32) (bx: fp32) (b_y: fp32) (cx: fp32) (cy: fp32)  (PreH1 : (fp32_isFinite (pointf_get_x ((pointf_mk (ax) (ay)))) )) (PreH2 : (fp32_isFinite (pointf_get_y ((pointf_mk (ax) (ay)))) )) (PreH3 : (fp32_isFinite (pointf_get_x ((pointf_mk (bx) (b_y)))) )) (PreH4 : (fp32_isFinite (pointf_get_y ((pointf_mk (bx) (b_y)))) )) (PreH5 : (fp32_isFinite (pointf_get_x ((pointf_mk (cx) (cy)))) )) (PreH6 : (fp32_isFinite (pointf_get_y ((pointf_mk (cx) (cy)))) )) (PreH7 : (fp32_isFinite (fp32_sub ((pointf_get_x ((pointf_mk (bx) (b_y))))) ((pointf_get_x ((pointf_mk (ax) (ay)))))) )) (PreH8 : (fp32_isFinite (fp32_sub ((pointf_get_y ((pointf_mk (cx) (cy))))) ((pointf_get_y ((pointf_mk (ax) (ay)))))) )) (PreH9 : (fp32_isFinite (fp32_sub ((pointf_get_y ((pointf_mk (bx) (b_y))))) ((pointf_get_y ((pointf_mk (ax) (ay)))))) )) (PreH10 : (fp32_isFinite (fp32_sub ((pointf_get_x ((pointf_mk (cx) (cy))))) ((pointf_get_x ((pointf_mk (ax) (ay)))))) )) (PreH11 : (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x ((pointf_mk (bx) (b_y))))) ((pointf_get_x ((pointf_mk (ax) (ay))))))) ((fp32_sub ((pointf_get_y ((pointf_mk (cx) (cy))))) ((pointf_get_y ((pointf_mk (ax) (ay)))))))) )) (PreH12 : (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y ((pointf_mk (bx) (b_y))))) ((pointf_get_y ((pointf_mk (ax) (ay))))))) ((fp32_sub ((pointf_get_x ((pointf_mk (cx) (cy))))) ((pointf_get_x ((pointf_mk (ax) (ay)))))))) )) (PreH13 : (fp32_isFinite (pointf_cross ((pointf_mk (ax) (ay))) ((pointf_mk (bx) (b_y))) ((pointf_mk (cx) (cy)))) )),
  ((( &( "ax" ) )) # Float  |-> ax)
  **  ((( &( "ay" ) )) # Float  |-> ay)
  **  ((( &( "bx" ) )) # Float  |-> bx)
  **  ((( &( "b_y" ) )) # Float  |-> b_y)
  **  ((( &( "cx" ) )) # Float  |-> cx)
  **  ((( &( "cy" ) )) # Float  |-> cy)
|--
  “ (fp32_isFinite (fp32_sub (cy) (ay)) ) ”
.

Definition point_cross_safety_wit_7 :=
(
forall (ax: fp32) (ay: fp32) (bx: fp32) (b_y: fp32) (cx: fp32) (cy: fp32)  (PreH1 : (fp32_isFinite (pointf_get_x ((pointf_mk (ax) (ay)))) )) (PreH2 : (fp32_isFinite (pointf_get_y ((pointf_mk (ax) (ay)))) )) (PreH3 : (fp32_isFinite (pointf_get_x ((pointf_mk (bx) (b_y)))) )) (PreH4 : (fp32_isFinite (pointf_get_y ((pointf_mk (bx) (b_y)))) )) (PreH5 : (fp32_isFinite (pointf_get_x ((pointf_mk (cx) (cy)))) )) (PreH6 : (fp32_isFinite (pointf_get_y ((pointf_mk (cx) (cy)))) )) (PreH7 : (fp32_isFinite (fp32_sub ((pointf_get_x ((pointf_mk (bx) (b_y))))) ((pointf_get_x ((pointf_mk (ax) (ay)))))) )) (PreH8 : (fp32_isFinite (fp32_sub ((pointf_get_y ((pointf_mk (cx) (cy))))) ((pointf_get_y ((pointf_mk (ax) (ay)))))) )) (PreH9 : (fp32_isFinite (fp32_sub ((pointf_get_y ((pointf_mk (bx) (b_y))))) ((pointf_get_y ((pointf_mk (ax) (ay)))))) )) (PreH10 : (fp32_isFinite (fp32_sub ((pointf_get_x ((pointf_mk (cx) (cy))))) ((pointf_get_x ((pointf_mk (ax) (ay)))))) )) (PreH11 : (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x ((pointf_mk (bx) (b_y))))) ((pointf_get_x ((pointf_mk (ax) (ay))))))) ((fp32_sub ((pointf_get_y ((pointf_mk (cx) (cy))))) ((pointf_get_y ((pointf_mk (ax) (ay)))))))) )) (PreH12 : (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y ((pointf_mk (bx) (b_y))))) ((pointf_get_y ((pointf_mk (ax) (ay))))))) ((fp32_sub ((pointf_get_x ((pointf_mk (cx) (cy))))) ((pointf_get_x ((pointf_mk (ax) (ay)))))))) )) (PreH13 : (fp32_isFinite (pointf_cross ((pointf_mk (ax) (ay))) ((pointf_mk (bx) (b_y))) ((pointf_mk (cx) (cy)))) )),
  ((( &( "ax" ) )) # Float  |-> ax)
  **  ((( &( "ay" ) )) # Float  |-> ay)
  **  ((( &( "bx" ) )) # Float  |-> bx)
  **  ((( &( "b_y" ) )) # Float  |-> b_y)
  **  ((( &( "cx" ) )) # Float  |-> cx)
  **  ((( &( "cy" ) )) # Float  |-> cy)
|--
  “ (fp32_isFinite (fp32_sub (bx) (ax)) ) ”
) \/
(
forall (ax: fp32) (ay: fp32) (bx: fp32) (b_y: fp32) (cx: fp32) (cy: fp32)  (PreH1 : (fp32_isFinite (pointf_get_x ((pointf_mk (ax) (ay)))) )) (PreH2 : (fp32_isFinite (pointf_get_y ((pointf_mk (ax) (ay)))) )) (PreH3 : (fp32_isFinite (pointf_get_x ((pointf_mk (bx) (b_y)))) )) (PreH4 : (fp32_isFinite (pointf_get_y ((pointf_mk (bx) (b_y)))) )) (PreH5 : (fp32_isFinite (pointf_get_x ((pointf_mk (cx) (cy)))) )) (PreH6 : (fp32_isFinite (pointf_get_y ((pointf_mk (cx) (cy)))) )) (PreH7 : (fp32_isFinite (fp32_sub ((pointf_get_x ((pointf_mk (bx) (b_y))))) ((pointf_get_x ((pointf_mk (ax) (ay)))))) )) (PreH8 : (fp32_isFinite (fp32_sub ((pointf_get_y ((pointf_mk (cx) (cy))))) ((pointf_get_y ((pointf_mk (ax) (ay)))))) )) (PreH9 : (fp32_isFinite (fp32_sub ((pointf_get_y ((pointf_mk (bx) (b_y))))) ((pointf_get_y ((pointf_mk (ax) (ay)))))) )) (PreH10 : (fp32_isFinite (fp32_sub ((pointf_get_x ((pointf_mk (cx) (cy))))) ((pointf_get_x ((pointf_mk (ax) (ay)))))) )) (PreH11 : (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x ((pointf_mk (bx) (b_y))))) ((pointf_get_x ((pointf_mk (ax) (ay))))))) ((fp32_sub ((pointf_get_y ((pointf_mk (cx) (cy))))) ((pointf_get_y ((pointf_mk (ax) (ay)))))))) )) (PreH12 : (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y ((pointf_mk (bx) (b_y))))) ((pointf_get_y ((pointf_mk (ax) (ay))))))) ((fp32_sub ((pointf_get_x ((pointf_mk (cx) (cy))))) ((pointf_get_x ((pointf_mk (ax) (ay)))))))) )) (PreH13 : (fp32_isFinite (pointf_cross ((pointf_mk (ax) (ay))) ((pointf_mk (bx) (b_y))) ((pointf_mk (cx) (cy)))) )),
  ((( &( "ax" ) )) # Float  |-> ax)
  **  ((( &( "ay" ) )) # Float  |-> ay)
  **  ((( &( "bx" ) )) # Float  |-> bx)
  **  ((( &( "b_y" ) )) # Float  |-> b_y)
  **  ((( &( "cx" ) )) # Float  |-> cx)
  **  ((( &( "cy" ) )) # Float  |-> cy)
|--
  “ (fp32_isFinite (fp32_sub (bx) (ax)) ) ”
).

Definition point_cross_safety_wit_7_split_goal_1 :=
forall (ax: fp32) (ay: fp32) (bx: fp32) (b_y: fp32) (cx: fp32) (cy: fp32)  (PreH1 : (fp32_isFinite (pointf_get_x ((pointf_mk (ax) (ay)))) )) (PreH2 : (fp32_isFinite (pointf_get_y ((pointf_mk (ax) (ay)))) )) (PreH3 : (fp32_isFinite (pointf_get_x ((pointf_mk (bx) (b_y)))) )) (PreH4 : (fp32_isFinite (pointf_get_y ((pointf_mk (bx) (b_y)))) )) (PreH5 : (fp32_isFinite (pointf_get_x ((pointf_mk (cx) (cy)))) )) (PreH6 : (fp32_isFinite (pointf_get_y ((pointf_mk (cx) (cy)))) )) (PreH7 : (fp32_isFinite (fp32_sub ((pointf_get_x ((pointf_mk (bx) (b_y))))) ((pointf_get_x ((pointf_mk (ax) (ay)))))) )) (PreH8 : (fp32_isFinite (fp32_sub ((pointf_get_y ((pointf_mk (cx) (cy))))) ((pointf_get_y ((pointf_mk (ax) (ay)))))) )) (PreH9 : (fp32_isFinite (fp32_sub ((pointf_get_y ((pointf_mk (bx) (b_y))))) ((pointf_get_y ((pointf_mk (ax) (ay)))))) )) (PreH10 : (fp32_isFinite (fp32_sub ((pointf_get_x ((pointf_mk (cx) (cy))))) ((pointf_get_x ((pointf_mk (ax) (ay)))))) )) (PreH11 : (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x ((pointf_mk (bx) (b_y))))) ((pointf_get_x ((pointf_mk (ax) (ay))))))) ((fp32_sub ((pointf_get_y ((pointf_mk (cx) (cy))))) ((pointf_get_y ((pointf_mk (ax) (ay)))))))) )) (PreH12 : (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y ((pointf_mk (bx) (b_y))))) ((pointf_get_y ((pointf_mk (ax) (ay))))))) ((fp32_sub ((pointf_get_x ((pointf_mk (cx) (cy))))) ((pointf_get_x ((pointf_mk (ax) (ay)))))))) )) (PreH13 : (fp32_isFinite (pointf_cross ((pointf_mk (ax) (ay))) ((pointf_mk (bx) (b_y))) ((pointf_mk (cx) (cy)))) )),
  ((( &( "ax" ) )) # Float  |-> ax)
  **  ((( &( "ay" ) )) # Float  |-> ay)
  **  ((( &( "bx" ) )) # Float  |-> bx)
  **  ((( &( "b_y" ) )) # Float  |-> b_y)
  **  ((( &( "cx" ) )) # Float  |-> cx)
  **  ((( &( "cy" ) )) # Float  |-> cy)
|--
  “ (fp32_isFinite (fp32_sub (bx) (ax)) ) ”
.

Definition point_cross_return_wit_1 :=
(
forall (ax: fp32) (ay: fp32) (bx: fp32) (b_y: fp32) (cx: fp32) (cy: fp32)  (PreH1 : (fp32_isFinite (pointf_get_x ((pointf_mk (ax) (ay)))) )) (PreH2 : (fp32_isFinite (pointf_get_y ((pointf_mk (ax) (ay)))) )) (PreH3 : (fp32_isFinite (pointf_get_x ((pointf_mk (bx) (b_y)))) )) (PreH4 : (fp32_isFinite (pointf_get_y ((pointf_mk (bx) (b_y)))) )) (PreH5 : (fp32_isFinite (pointf_get_x ((pointf_mk (cx) (cy)))) )) (PreH6 : (fp32_isFinite (pointf_get_y ((pointf_mk (cx) (cy)))) )) (PreH7 : (fp32_isFinite (fp32_sub ((pointf_get_x ((pointf_mk (bx) (b_y))))) ((pointf_get_x ((pointf_mk (ax) (ay)))))) )) (PreH8 : (fp32_isFinite (fp32_sub ((pointf_get_y ((pointf_mk (cx) (cy))))) ((pointf_get_y ((pointf_mk (ax) (ay)))))) )) (PreH9 : (fp32_isFinite (fp32_sub ((pointf_get_y ((pointf_mk (bx) (b_y))))) ((pointf_get_y ((pointf_mk (ax) (ay)))))) )) (PreH10 : (fp32_isFinite (fp32_sub ((pointf_get_x ((pointf_mk (cx) (cy))))) ((pointf_get_x ((pointf_mk (ax) (ay)))))) )) (PreH11 : (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x ((pointf_mk (bx) (b_y))))) ((pointf_get_x ((pointf_mk (ax) (ay))))))) ((fp32_sub ((pointf_get_y ((pointf_mk (cx) (cy))))) ((pointf_get_y ((pointf_mk (ax) (ay)))))))) )) (PreH12 : (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y ((pointf_mk (bx) (b_y))))) ((pointf_get_y ((pointf_mk (ax) (ay))))))) ((fp32_sub ((pointf_get_x ((pointf_mk (cx) (cy))))) ((pointf_get_x ((pointf_mk (ax) (ay)))))))) )) (PreH13 : (fp32_isFinite (pointf_cross ((pointf_mk (ax) (ay))) ((pointf_mk (bx) (b_y))) ((pointf_mk (cx) (cy)))) )),
  TT && emp 
|--
  “ (fp32_eq (fp32_sub ((fp32_mul ((fp32_sub (bx) (ax))) ((fp32_sub (cy) (ay))))) ((fp32_mul ((fp32_sub (b_y) (ay))) ((fp32_sub (cx) (ax)))))) (pointf_cross ((pointf_mk (ax) (ay))) ((pointf_mk (bx) (b_y))) ((pointf_mk (cx) (cy))))) ”
  &&  emp
) \/
(
forall (ax: fp32) (ay: fp32) (bx: fp32) (b_y: fp32) (cx: fp32) (cy: fp32)  (PreH1 : (fp32_isFinite (pointf_get_x ((pointf_mk (ax) (ay)))) )) (PreH2 : (fp32_isFinite (pointf_get_y ((pointf_mk (ax) (ay)))) )) (PreH3 : (fp32_isFinite (pointf_get_x ((pointf_mk (bx) (b_y)))) )) (PreH4 : (fp32_isFinite (pointf_get_y ((pointf_mk (bx) (b_y)))) )) (PreH5 : (fp32_isFinite (pointf_get_x ((pointf_mk (cx) (cy)))) )) (PreH6 : (fp32_isFinite (pointf_get_y ((pointf_mk (cx) (cy)))) )) (PreH7 : (fp32_isFinite (fp32_sub ((pointf_get_x ((pointf_mk (bx) (b_y))))) ((pointf_get_x ((pointf_mk (ax) (ay)))))) )) (PreH8 : (fp32_isFinite (fp32_sub ((pointf_get_y ((pointf_mk (cx) (cy))))) ((pointf_get_y ((pointf_mk (ax) (ay)))))) )) (PreH9 : (fp32_isFinite (fp32_sub ((pointf_get_y ((pointf_mk (bx) (b_y))))) ((pointf_get_y ((pointf_mk (ax) (ay)))))) )) (PreH10 : (fp32_isFinite (fp32_sub ((pointf_get_x ((pointf_mk (cx) (cy))))) ((pointf_get_x ((pointf_mk (ax) (ay)))))) )) (PreH11 : (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x ((pointf_mk (bx) (b_y))))) ((pointf_get_x ((pointf_mk (ax) (ay))))))) ((fp32_sub ((pointf_get_y ((pointf_mk (cx) (cy))))) ((pointf_get_y ((pointf_mk (ax) (ay)))))))) )) (PreH12 : (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y ((pointf_mk (bx) (b_y))))) ((pointf_get_y ((pointf_mk (ax) (ay))))))) ((fp32_sub ((pointf_get_x ((pointf_mk (cx) (cy))))) ((pointf_get_x ((pointf_mk (ax) (ay)))))))) )) (PreH13 : (fp32_isFinite (pointf_cross ((pointf_mk (ax) (ay))) ((pointf_mk (bx) (b_y))) ((pointf_mk (cx) (cy)))) )),
  TT && emp 
|--
  “ (fp32_eq (fp32_sub ((fp32_mul ((fp32_sub (bx) (ax))) ((fp32_sub (cy) (ay))))) ((fp32_mul ((fp32_sub (b_y) (ay))) ((fp32_sub (cx) (ax)))))) (pointf_cross ((pointf_mk (ax) (ay))) ((pointf_mk (bx) (b_y))) ((pointf_mk (cx) (cy))))) ”
  &&  emp
).

Definition point_cross_return_wit_1_split_goal_1 :=
forall (ax: fp32) (ay: fp32) (bx: fp32) (b_y: fp32) (cx: fp32) (cy: fp32)  (PreH1 : (fp32_isFinite (pointf_get_x ((pointf_mk (ax) (ay)))) )) (PreH2 : (fp32_isFinite (pointf_get_y ((pointf_mk (ax) (ay)))) )) (PreH3 : (fp32_isFinite (pointf_get_x ((pointf_mk (bx) (b_y)))) )) (PreH4 : (fp32_isFinite (pointf_get_y ((pointf_mk (bx) (b_y)))) )) (PreH5 : (fp32_isFinite (pointf_get_x ((pointf_mk (cx) (cy)))) )) (PreH6 : (fp32_isFinite (pointf_get_y ((pointf_mk (cx) (cy)))) )) (PreH7 : (fp32_isFinite (fp32_sub ((pointf_get_x ((pointf_mk (bx) (b_y))))) ((pointf_get_x ((pointf_mk (ax) (ay)))))) )) (PreH8 : (fp32_isFinite (fp32_sub ((pointf_get_y ((pointf_mk (cx) (cy))))) ((pointf_get_y ((pointf_mk (ax) (ay)))))) )) (PreH9 : (fp32_isFinite (fp32_sub ((pointf_get_y ((pointf_mk (bx) (b_y))))) ((pointf_get_y ((pointf_mk (ax) (ay)))))) )) (PreH10 : (fp32_isFinite (fp32_sub ((pointf_get_x ((pointf_mk (cx) (cy))))) ((pointf_get_x ((pointf_mk (ax) (ay)))))) )) (PreH11 : (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x ((pointf_mk (bx) (b_y))))) ((pointf_get_x ((pointf_mk (ax) (ay))))))) ((fp32_sub ((pointf_get_y ((pointf_mk (cx) (cy))))) ((pointf_get_y ((pointf_mk (ax) (ay)))))))) )) (PreH12 : (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y ((pointf_mk (bx) (b_y))))) ((pointf_get_y ((pointf_mk (ax) (ay))))))) ((fp32_sub ((pointf_get_x ((pointf_mk (cx) (cy))))) ((pointf_get_x ((pointf_mk (ax) (ay)))))))) )) (PreH13 : (fp32_isFinite (pointf_cross ((pointf_mk (ax) (ay))) ((pointf_mk (bx) (b_y))) ((pointf_mk (cx) (cy)))) )),
  (fp32_eq (fp32_sub ((fp32_mul ((fp32_sub (bx) (ax))) ((fp32_sub (cy) (ay))))) ((fp32_mul ((fp32_sub (b_y) (ay))) ((fp32_sub (cx) (ax)))))) (pointf_cross ((pointf_mk (ax) (ay))) ((pointf_mk (bx) (b_y))) ((pointf_mk (cx) (cy)))))
.

(*----- Function swap_points -----*)

Definition swap_points_return_wit_1 :=
(
forall (l: (@list PointF)) (pts: Z) (n: Z) (i: Z) (j: Z)  `(Inhabited PointF) (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= j)) (PreH4 : (j < n)) (PreH5 : (((@Zlength PointF) (l)) = n)),
  (PointFArray.full pts n ((@replace_Znth PointF) (j) ((pointf_mk ((pointf_get_x ((Znth j ((@replace_Znth PointF) (j) ((pointf_mk ((pointf_get_x ((Znth i l inhabitant)))) ((pointf_get_y ((Znth j ((@replace_Znth PointF) (i) ((pointf_mk ((pointf_get_x ((Znth i ((@replace_Znth PointF) (i) ((pointf_mk ((pointf_get_x ((Znth j l inhabitant)))) ((pointf_get_y ((Znth i l inhabitant)))))) (l)) inhabitant)))) ((pointf_get_y ((Znth j ((@replace_Znth PointF) (i) ((pointf_mk ((pointf_get_x ((Znth j l inhabitant)))) ((pointf_get_y ((Znth i l inhabitant)))))) (l)) inhabitant)))))) (((@replace_Znth PointF) (i) ((pointf_mk ((pointf_get_x ((Znth j l inhabitant)))) ((pointf_get_y ((Znth i l inhabitant)))))) (l)))) inhabitant)))))) (((@replace_Znth PointF) (i) ((pointf_mk ((pointf_get_x ((Znth i ((@replace_Znth PointF) (i) ((pointf_mk ((pointf_get_x ((Znth j l inhabitant)))) ((pointf_get_y ((Znth i l inhabitant)))))) (l)) inhabitant)))) ((pointf_get_y ((Znth j ((@replace_Znth PointF) (i) ((pointf_mk ((pointf_get_x ((Znth j l inhabitant)))) ((pointf_get_y ((Znth i l inhabitant)))))) (l)) inhabitant)))))) (((@replace_Znth PointF) (i) ((pointf_mk ((pointf_get_x ((Znth j l inhabitant)))) ((pointf_get_y ((Znth i l inhabitant)))))) (l)))))) inhabitant)))) ((pointf_get_y ((Znth i l inhabitant)))))) (((@replace_Znth PointF) (j) ((pointf_mk ((pointf_get_x ((Znth i l inhabitant)))) ((pointf_get_y ((Znth j ((@replace_Znth PointF) (i) ((pointf_mk ((pointf_get_x ((Znth i ((@replace_Znth PointF) (i) ((pointf_mk ((pointf_get_x ((Znth j l inhabitant)))) ((pointf_get_y ((Znth i l inhabitant)))))) (l)) inhabitant)))) ((pointf_get_y ((Znth j ((@replace_Znth PointF) (i) ((pointf_mk ((pointf_get_x ((Znth j l inhabitant)))) ((pointf_get_y ((Znth i l inhabitant)))))) (l)) inhabitant)))))) (((@replace_Znth PointF) (i) ((pointf_mk ((pointf_get_x ((Znth j l inhabitant)))) ((pointf_get_y ((Znth i l inhabitant)))))) (l)))) inhabitant)))))) (((@replace_Znth PointF) (i) ((pointf_mk ((pointf_get_x ((Znth i ((@replace_Znth PointF) (i) ((pointf_mk ((pointf_get_x ((Znth j l inhabitant)))) ((pointf_get_y ((Znth i l inhabitant)))))) (l)) inhabitant)))) ((pointf_get_y ((Znth j ((@replace_Znth PointF) (i) ((pointf_mk ((pointf_get_x ((Znth j l inhabitant)))) ((pointf_get_y ((Znth i l inhabitant)))))) (l)) inhabitant)))))) (((@replace_Znth PointF) (i) ((pointf_mk ((pointf_get_x ((Znth j l inhabitant)))) ((pointf_get_y ((Znth i l inhabitant)))))) (l)))))))) )
|--
  (PointFArray.full pts n (pointf_swap (l) (i) (j)) )
) \/
(
forall (l: (@list PointF)) (n: Z) (i: Z) (j: Z)  `(Inhabited PointF) (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= j)) (PreH4 : (j < n)) (PreH5 : (((@Zlength PointF) (l)) = n)),
  TT && emp 
|--
  “ (((@replace_Znth PointF) (j) ((pointf_mk ((pointf_get_x ((Znth j ((@replace_Znth PointF) (j) ((pointf_mk ((pointf_get_x ((Znth i l inhabitant)))) ((pointf_get_y ((Znth j ((@replace_Znth PointF) (i) ((pointf_mk ((pointf_get_x ((Znth i ((@replace_Znth PointF) (i) ((pointf_mk ((pointf_get_x ((Znth j l inhabitant)))) ((pointf_get_y ((Znth i l inhabitant)))))) (l)) inhabitant)))) ((pointf_get_y ((Znth j ((@replace_Znth PointF) (i) ((pointf_mk ((pointf_get_x ((Znth j l inhabitant)))) ((pointf_get_y ((Znth i l inhabitant)))))) (l)) inhabitant)))))) (((@replace_Znth PointF) (i) ((pointf_mk ((pointf_get_x ((Znth j l inhabitant)))) ((pointf_get_y ((Znth i l inhabitant)))))) (l)))) inhabitant)))))) (((@replace_Znth PointF) (i) ((pointf_mk ((pointf_get_x ((Znth i ((@replace_Znth PointF) (i) ((pointf_mk ((pointf_get_x ((Znth j l inhabitant)))) ((pointf_get_y ((Znth i l inhabitant)))))) (l)) inhabitant)))) ((pointf_get_y ((Znth j ((@replace_Znth PointF) (i) ((pointf_mk ((pointf_get_x ((Znth j l inhabitant)))) ((pointf_get_y ((Znth i l inhabitant)))))) (l)) inhabitant)))))) (((@replace_Znth PointF) (i) ((pointf_mk ((pointf_get_x ((Znth j l inhabitant)))) ((pointf_get_y ((Znth i l inhabitant)))))) (l)))))) inhabitant)))) ((pointf_get_y ((Znth i l inhabitant)))))) (((@replace_Znth PointF) (j) ((pointf_mk ((pointf_get_x ((Znth i l inhabitant)))) ((pointf_get_y ((Znth j ((@replace_Znth PointF) (i) ((pointf_mk ((pointf_get_x ((Znth i ((@replace_Znth PointF) (i) ((pointf_mk ((pointf_get_x ((Znth j l inhabitant)))) ((pointf_get_y ((Znth i l inhabitant)))))) (l)) inhabitant)))) ((pointf_get_y ((Znth j ((@replace_Znth PointF) (i) ((pointf_mk ((pointf_get_x ((Znth j l inhabitant)))) ((pointf_get_y ((Znth i l inhabitant)))))) (l)) inhabitant)))))) (((@replace_Znth PointF) (i) ((pointf_mk ((pointf_get_x ((Znth j l inhabitant)))) ((pointf_get_y ((Znth i l inhabitant)))))) (l)))) inhabitant)))))) (((@replace_Znth PointF) (i) ((pointf_mk ((pointf_get_x ((Znth i ((@replace_Znth PointF) (i) ((pointf_mk ((pointf_get_x ((Znth j l inhabitant)))) ((pointf_get_y ((Znth i l inhabitant)))))) (l)) inhabitant)))) ((pointf_get_y ((Znth j ((@replace_Znth PointF) (i) ((pointf_mk ((pointf_get_x ((Znth j l inhabitant)))) ((pointf_get_y ((Znth i l inhabitant)))))) (l)) inhabitant)))))) (((@replace_Znth PointF) (i) ((pointf_mk ((pointf_get_x ((Znth j l inhabitant)))) ((pointf_get_y ((Znth i l inhabitant)))))) (l)))))))) = (pointf_swap (l) (i) (j))) ”
  &&  emp
).

Definition swap_points_return_wit_1_split_goal_1 :=
forall (l: (@list PointF)) (n: Z) (i: Z) (j: Z)  `(Inhabited PointF) (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= j)) (PreH4 : (j < n)) (PreH5 : (((@Zlength PointF) (l)) = n)),
  (((@replace_Znth PointF) (j) ((pointf_mk ((pointf_get_x ((Znth j ((@replace_Znth PointF) (j) ((pointf_mk ((pointf_get_x ((Znth i l inhabitant)))) ((pointf_get_y ((Znth j ((@replace_Znth PointF) (i) ((pointf_mk ((pointf_get_x ((Znth i ((@replace_Znth PointF) (i) ((pointf_mk ((pointf_get_x ((Znth j l inhabitant)))) ((pointf_get_y ((Znth i l inhabitant)))))) (l)) inhabitant)))) ((pointf_get_y ((Znth j ((@replace_Znth PointF) (i) ((pointf_mk ((pointf_get_x ((Znth j l inhabitant)))) ((pointf_get_y ((Znth i l inhabitant)))))) (l)) inhabitant)))))) (((@replace_Znth PointF) (i) ((pointf_mk ((pointf_get_x ((Znth j l inhabitant)))) ((pointf_get_y ((Znth i l inhabitant)))))) (l)))) inhabitant)))))) (((@replace_Znth PointF) (i) ((pointf_mk ((pointf_get_x ((Znth i ((@replace_Znth PointF) (i) ((pointf_mk ((pointf_get_x ((Znth j l inhabitant)))) ((pointf_get_y ((Znth i l inhabitant)))))) (l)) inhabitant)))) ((pointf_get_y ((Znth j ((@replace_Znth PointF) (i) ((pointf_mk ((pointf_get_x ((Znth j l inhabitant)))) ((pointf_get_y ((Znth i l inhabitant)))))) (l)) inhabitant)))))) (((@replace_Znth PointF) (i) ((pointf_mk ((pointf_get_x ((Znth j l inhabitant)))) ((pointf_get_y ((Znth i l inhabitant)))))) (l)))))) inhabitant)))) ((pointf_get_y ((Znth i l inhabitant)))))) (((@replace_Znth PointF) (j) ((pointf_mk ((pointf_get_x ((Znth i l inhabitant)))) ((pointf_get_y ((Znth j ((@replace_Znth PointF) (i) ((pointf_mk ((pointf_get_x ((Znth i ((@replace_Znth PointF) (i) ((pointf_mk ((pointf_get_x ((Znth j l inhabitant)))) ((pointf_get_y ((Znth i l inhabitant)))))) (l)) inhabitant)))) ((pointf_get_y ((Znth j ((@replace_Znth PointF) (i) ((pointf_mk ((pointf_get_x ((Znth j l inhabitant)))) ((pointf_get_y ((Znth i l inhabitant)))))) (l)) inhabitant)))))) (((@replace_Znth PointF) (i) ((pointf_mk ((pointf_get_x ((Znth j l inhabitant)))) ((pointf_get_y ((Znth i l inhabitant)))))) (l)))) inhabitant)))))) (((@replace_Znth PointF) (i) ((pointf_mk ((pointf_get_x ((Znth i ((@replace_Znth PointF) (i) ((pointf_mk ((pointf_get_x ((Znth j l inhabitant)))) ((pointf_get_y ((Znth i l inhabitant)))))) (l)) inhabitant)))) ((pointf_get_y ((Znth j ((@replace_Znth PointF) (i) ((pointf_mk ((pointf_get_x ((Znth j l inhabitant)))) ((pointf_get_y ((Znth i l inhabitant)))))) (l)) inhabitant)))))) (((@replace_Znth PointF) (i) ((pointf_mk ((pointf_get_x ((Znth j l inhabitant)))) ((pointf_get_y ((Znth i l inhabitant)))))) (l)))))))) = (pointf_swap (l) (i) (j)))
.

Definition swap_points_partial_solve_wit_1 :=
forall (l: (@list PointF)) (pts: Z) (n: Z) (i: Z) (j: Z)  `(Inhabited PointF) (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= j)) (PreH4 : (j < n)) (PreH5 : (((@Zlength PointF) (l)) = n)),
  (PointFArray.full pts n l )
|--
  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < n) ”
  &&  “ (((@Zlength PointF) (l)) = n) ”
  &&  ((&(((pts + (i * sizeof( "PointF" ))))  # "PointF" ->ₛ "x")) # Float  |-> (pointf_get_x ((Znth i l inhabitant))))
  **  (PointFArray.missing_i pts i 0 n l )
  **  ((&(((pts + (i * sizeof( "PointF" ))))  # "PointF" ->ₛ "y")) # Float  |-> (pointf_get_y ((Znth i l inhabitant))))
.

Definition swap_points_partial_solve_wit_2 :=
forall (l: (@list PointF)) (pts: Z) (n: Z) (i: Z) (j: Z)  `(Inhabited PointF) (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= j)) (PreH4 : (j < n)) (PreH5 : (((@Zlength PointF) (l)) = n)),
  (PointFArray.full pts n l )
|--
  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < n) ”
  &&  “ (((@Zlength PointF) (l)) = n) ”
  &&  ((&(((pts + (i * sizeof( "PointF" ))))  # "PointF" ->ₛ "y")) # Float  |-> (pointf_get_y ((Znth i l inhabitant))))
  **  (PointFArray.missing_i pts i 0 n l )
  **  ((&(((pts + (i * sizeof( "PointF" ))))  # "PointF" ->ₛ "x")) # Float  |-> (pointf_get_x ((Znth i l inhabitant))))
.

Definition swap_points_partial_solve_wit_3 :=
forall (l: (@list PointF)) (pts: Z) (n: Z) (i: Z) (j: Z)  `(Inhabited PointF) (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= j)) (PreH4 : (j < n)) (PreH5 : (((@Zlength PointF) (l)) = n)),
  (PointFArray.full pts n l )
|--
  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < n) ”
  &&  “ (((@Zlength PointF) (l)) = n) ”
  &&  ((&(((pts + (j * sizeof( "PointF" ))))  # "PointF" ->ₛ "x")) # Float  |-> (pointf_get_x ((Znth j l inhabitant))))
  **  (PointFArray.missing_i pts j 0 n l )
  **  ((&(((pts + (j * sizeof( "PointF" ))))  # "PointF" ->ₛ "y")) # Float  |-> (pointf_get_y ((Znth j l inhabitant))))
.

Definition swap_points_partial_solve_wit_4 :=
forall (l: (@list PointF)) (pts: Z) (n: Z) (i: Z) (j: Z)  `(Inhabited PointF) (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= j)) (PreH4 : (j < n)) (PreH5 : (((@Zlength PointF) (l)) = n)),
  (PointFArray.full pts n l )
|--
  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < n) ”
  &&  “ (((@Zlength PointF) (l)) = n) ”
  &&  ((&(((pts + (i * sizeof( "PointF" ))))  # "PointF" ->ₛ "x")) # Float  |->_)
  **  (PointFArray.missing_i pts i 0 n l )
  **  ((&(((pts + (i * sizeof( "PointF" ))))  # "PointF" ->ₛ "y")) # Float  |-> (pointf_get_y ((Znth i l inhabitant))))
.

Definition swap_points_partial_solve_wit_5 :=
forall (l: (@list PointF)) (pts: Z) (n: Z) (i: Z) (j: Z)  `(Inhabited PointF) (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= j)) (PreH4 : (j < n)) (PreH5 : (((@Zlength PointF) (l)) = n)),
  (PointFArray.full pts n ((@replace_Znth PointF) (i) ((pointf_mk ((pointf_get_x ((Znth j l inhabitant)))) ((pointf_get_y ((Znth i l inhabitant)))))) (l)) )
|--
  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < n) ”
  &&  “ (((@Zlength PointF) (l)) = n) ”
  &&  ((&(((pts + (j * sizeof( "PointF" ))))  # "PointF" ->ₛ "y")) # Float  |-> (pointf_get_y ((Znth j ((@replace_Znth PointF) (i) ((pointf_mk ((pointf_get_x ((Znth j l inhabitant)))) ((pointf_get_y ((Znth i l inhabitant)))))) (l)) inhabitant))))
  **  (PointFArray.missing_i pts j 0 n ((@replace_Znth PointF) (i) ((pointf_mk ((pointf_get_x ((Znth j l inhabitant)))) ((pointf_get_y ((Znth i l inhabitant)))))) (l)) )
  **  ((&(((pts + (j * sizeof( "PointF" ))))  # "PointF" ->ₛ "x")) # Float  |-> (pointf_get_x ((Znth j ((@replace_Znth PointF) (i) ((pointf_mk ((pointf_get_x ((Znth j l inhabitant)))) ((pointf_get_y ((Znth i l inhabitant)))))) (l)) inhabitant))))
.

Definition swap_points_partial_solve_wit_6 :=
forall (l: (@list PointF)) (pts: Z) (n: Z) (i: Z) (j: Z)  `(Inhabited PointF) (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= j)) (PreH4 : (j < n)) (PreH5 : (((@Zlength PointF) (l)) = n)),
  (PointFArray.full pts n ((@replace_Znth PointF) (i) ((pointf_mk ((pointf_get_x ((Znth j l inhabitant)))) ((pointf_get_y ((Znth i l inhabitant)))))) (l)) )
|--
  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < n) ”
  &&  “ (((@Zlength PointF) (l)) = n) ”
  &&  ((&(((pts + (i * sizeof( "PointF" ))))  # "PointF" ->ₛ "y")) # Float  |->_)
  **  (PointFArray.missing_i pts i 0 n ((@replace_Znth PointF) (i) ((pointf_mk ((pointf_get_x ((Znth j l inhabitant)))) ((pointf_get_y ((Znth i l inhabitant)))))) (l)) )
  **  ((&(((pts + (i * sizeof( "PointF" ))))  # "PointF" ->ₛ "x")) # Float  |-> (pointf_get_x ((Znth i ((@replace_Znth PointF) (i) ((pointf_mk ((pointf_get_x ((Znth j l inhabitant)))) ((pointf_get_y ((Znth i l inhabitant)))))) (l)) inhabitant))))
.

Definition swap_points_partial_solve_wit_7 :=
forall (l: (@list PointF)) (pts: Z) (n: Z) (i: Z) (j: Z)  `(Inhabited PointF) (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= j)) (PreH4 : (j < n)) (PreH5 : (((@Zlength PointF) (l)) = n)),
  (PointFArray.full pts n ((@replace_Znth PointF) (i) ((pointf_mk ((pointf_get_x ((Znth i ((@replace_Znth PointF) (i) ((pointf_mk ((pointf_get_x ((Znth j l inhabitant)))) ((pointf_get_y ((Znth i l inhabitant)))))) (l)) inhabitant)))) ((pointf_get_y ((Znth j ((@replace_Znth PointF) (i) ((pointf_mk ((pointf_get_x ((Znth j l inhabitant)))) ((pointf_get_y ((Znth i l inhabitant)))))) (l)) inhabitant)))))) (((@replace_Znth PointF) (i) ((pointf_mk ((pointf_get_x ((Znth j l inhabitant)))) ((pointf_get_y ((Znth i l inhabitant)))))) (l)))) )
|--
  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < n) ”
  &&  “ (((@Zlength PointF) (l)) = n) ”
  &&  ((&(((pts + (j * sizeof( "PointF" ))))  # "PointF" ->ₛ "x")) # Float  |->_)
  **  (PointFArray.missing_i pts j 0 n ((@replace_Znth PointF) (i) ((pointf_mk ((pointf_get_x ((Znth i ((@replace_Znth PointF) (i) ((pointf_mk ((pointf_get_x ((Znth j l inhabitant)))) ((pointf_get_y ((Znth i l inhabitant)))))) (l)) inhabitant)))) ((pointf_get_y ((Znth j ((@replace_Znth PointF) (i) ((pointf_mk ((pointf_get_x ((Znth j l inhabitant)))) ((pointf_get_y ((Znth i l inhabitant)))))) (l)) inhabitant)))))) (((@replace_Znth PointF) (i) ((pointf_mk ((pointf_get_x ((Znth j l inhabitant)))) ((pointf_get_y ((Znth i l inhabitant)))))) (l)))) )
  **  ((&(((pts + (j * sizeof( "PointF" ))))  # "PointF" ->ₛ "y")) # Float  |-> (pointf_get_y ((Znth j ((@replace_Znth PointF) (i) ((pointf_mk ((pointf_get_x ((Znth i ((@replace_Znth PointF) (i) ((pointf_mk ((pointf_get_x ((Znth j l inhabitant)))) ((pointf_get_y ((Znth i l inhabitant)))))) (l)) inhabitant)))) ((pointf_get_y ((Znth j ((@replace_Znth PointF) (i) ((pointf_mk ((pointf_get_x ((Znth j l inhabitant)))) ((pointf_get_y ((Znth i l inhabitant)))))) (l)) inhabitant)))))) (((@replace_Znth PointF) (i) ((pointf_mk ((pointf_get_x ((Znth j l inhabitant)))) ((pointf_get_y ((Znth i l inhabitant)))))) (l)))) inhabitant))))
.

Definition swap_points_partial_solve_wit_8 :=
forall (l: (@list PointF)) (pts: Z) (n: Z) (i: Z) (j: Z)  `(Inhabited PointF) (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= j)) (PreH4 : (j < n)) (PreH5 : (((@Zlength PointF) (l)) = n)),
  (PointFArray.full pts n ((@replace_Znth PointF) (j) ((pointf_mk ((pointf_get_x ((Znth i l inhabitant)))) ((pointf_get_y ((Znth j ((@replace_Znth PointF) (i) ((pointf_mk ((pointf_get_x ((Znth i ((@replace_Znth PointF) (i) ((pointf_mk ((pointf_get_x ((Znth j l inhabitant)))) ((pointf_get_y ((Znth i l inhabitant)))))) (l)) inhabitant)))) ((pointf_get_y ((Znth j ((@replace_Znth PointF) (i) ((pointf_mk ((pointf_get_x ((Znth j l inhabitant)))) ((pointf_get_y ((Znth i l inhabitant)))))) (l)) inhabitant)))))) (((@replace_Znth PointF) (i) ((pointf_mk ((pointf_get_x ((Znth j l inhabitant)))) ((pointf_get_y ((Znth i l inhabitant)))))) (l)))) inhabitant)))))) (((@replace_Znth PointF) (i) ((pointf_mk ((pointf_get_x ((Znth i ((@replace_Znth PointF) (i) ((pointf_mk ((pointf_get_x ((Znth j l inhabitant)))) ((pointf_get_y ((Znth i l inhabitant)))))) (l)) inhabitant)))) ((pointf_get_y ((Znth j ((@replace_Znth PointF) (i) ((pointf_mk ((pointf_get_x ((Znth j l inhabitant)))) ((pointf_get_y ((Znth i l inhabitant)))))) (l)) inhabitant)))))) (((@replace_Znth PointF) (i) ((pointf_mk ((pointf_get_x ((Znth j l inhabitant)))) ((pointf_get_y ((Znth i l inhabitant)))))) (l)))))) )
|--
  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < n) ”
  &&  “ (((@Zlength PointF) (l)) = n) ”
  &&  ((&(((pts + (j * sizeof( "PointF" ))))  # "PointF" ->ₛ "y")) # Float  |->_)
  **  (PointFArray.missing_i pts j 0 n ((@replace_Znth PointF) (j) ((pointf_mk ((pointf_get_x ((Znth i l inhabitant)))) ((pointf_get_y ((Znth j ((@replace_Znth PointF) (i) ((pointf_mk ((pointf_get_x ((Znth i ((@replace_Znth PointF) (i) ((pointf_mk ((pointf_get_x ((Znth j l inhabitant)))) ((pointf_get_y ((Znth i l inhabitant)))))) (l)) inhabitant)))) ((pointf_get_y ((Znth j ((@replace_Znth PointF) (i) ((pointf_mk ((pointf_get_x ((Znth j l inhabitant)))) ((pointf_get_y ((Znth i l inhabitant)))))) (l)) inhabitant)))))) (((@replace_Znth PointF) (i) ((pointf_mk ((pointf_get_x ((Znth j l inhabitant)))) ((pointf_get_y ((Znth i l inhabitant)))))) (l)))) inhabitant)))))) (((@replace_Znth PointF) (i) ((pointf_mk ((pointf_get_x ((Znth i ((@replace_Znth PointF) (i) ((pointf_mk ((pointf_get_x ((Znth j l inhabitant)))) ((pointf_get_y ((Znth i l inhabitant)))))) (l)) inhabitant)))) ((pointf_get_y ((Znth j ((@replace_Znth PointF) (i) ((pointf_mk ((pointf_get_x ((Znth j l inhabitant)))) ((pointf_get_y ((Znth i l inhabitant)))))) (l)) inhabitant)))))) (((@replace_Znth PointF) (i) ((pointf_mk ((pointf_get_x ((Znth j l inhabitant)))) ((pointf_get_y ((Znth i l inhabitant)))))) (l)))))) )
  **  ((&(((pts + (j * sizeof( "PointF" ))))  # "PointF" ->ₛ "x")) # Float  |-> (pointf_get_x ((Znth j ((@replace_Znth PointF) (j) ((pointf_mk ((pointf_get_x ((Znth i l inhabitant)))) ((pointf_get_y ((Znth j ((@replace_Znth PointF) (i) ((pointf_mk ((pointf_get_x ((Znth i ((@replace_Znth PointF) (i) ((pointf_mk ((pointf_get_x ((Znth j l inhabitant)))) ((pointf_get_y ((Znth i l inhabitant)))))) (l)) inhabitant)))) ((pointf_get_y ((Znth j ((@replace_Znth PointF) (i) ((pointf_mk ((pointf_get_x ((Znth j l inhabitant)))) ((pointf_get_y ((Znth i l inhabitant)))))) (l)) inhabitant)))))) (((@replace_Znth PointF) (i) ((pointf_mk ((pointf_get_x ((Znth j l inhabitant)))) ((pointf_get_y ((Znth i l inhabitant)))))) (l)))) inhabitant)))))) (((@replace_Znth PointF) (i) ((pointf_mk ((pointf_get_x ((Znth i ((@replace_Znth PointF) (i) ((pointf_mk ((pointf_get_x ((Znth j l inhabitant)))) ((pointf_get_y ((Znth i l inhabitant)))))) (l)) inhabitant)))) ((pointf_get_y ((Znth j ((@replace_Znth PointF) (i) ((pointf_mk ((pointf_get_x ((Znth j l inhabitant)))) ((pointf_get_y ((Znth i l inhabitant)))))) (l)) inhabitant)))))) (((@replace_Znth PointF) (i) ((pointf_mk ((pointf_get_x ((Znth j l inhabitant)))) ((pointf_get_y ((Znth i l inhabitant)))))) (l)))))) inhabitant))))
.

(*----- Function partition_xy_points -----*)

Definition partition_xy_points_safety_wit_1 :=
forall (l: (@list PointF)) (pts: Z) (n: Z) (low: Z) (high: Z)  `(Inhabited PointF) (PreH1 : (0 <= low)) (PreH2 : (low <= high)) (PreH3 : (high < n)) (PreH4 : (0 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (((@Zlength PointF) (l)) = n)) (PreH7 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (l)) )) (PreH8 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (l)) )) (PreH9 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa l ) /\ ((@In PointF) pb l )) /\ ((@In PointF) pc l )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))),
  ((( &( "i" ) )) # Int  |->_)
  **  (PointFArray.full pts n l )
  **  ((( &( "pivot_y" ) )) # Float  |-> (pointf_get_y ((Znth high l inhabitant))))
  **  ((( &( "pivot_x" ) )) # Float  |-> (pointf_get_x ((Znth high l inhabitant))))
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
|--
  “ ((low - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (low - 1 )) ”
.

Definition partition_xy_points_safety_wit_2 :=
forall (l: (@list PointF)) (pts: Z) (n: Z) (low: Z) (high: Z)  `(Inhabited PointF) (PreH1 : (0 <= low)) (PreH2 : (low <= high)) (PreH3 : (high < n)) (PreH4 : (0 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (((@Zlength PointF) (l)) = n)) (PreH7 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (l)) )) (PreH8 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (l)) )) (PreH9 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa l ) /\ ((@In PointF) pb l )) /\ ((@In PointF) pc l )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))),
  ((( &( "i" ) )) # Int  |->_)
  **  (PointFArray.full pts n l )
  **  ((( &( "pivot_y" ) )) # Float  |-> (pointf_get_y ((Znth high l inhabitant))))
  **  ((( &( "pivot_x" ) )) # Float  |-> (pointf_get_x ((Znth high l inhabitant))))
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition partition_xy_points_safety_wit_3 :=
forall (l: (@list PointF)) (pts: Z) (n: Z) (low: Z) (high: Z) (cur: (@list PointF)) (i: Z) (j: Z) (pivot_x: fp32) (pivot_y: fp32) (retval: Z)  `(Inhabited PointF) (PreH1 : (retval = (pointf_cmp_xy ((pointf_mk ((pointf_get_x ((Znth j cur inhabitant)))) ((pointf_get_y ((Znth j cur inhabitant)))))) ((pointf_mk (pivot_x) (pivot_y)))))) (PreH2 : (j < high)) (PreH3 : (0 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (0 <= low)) (PreH6 : (low <= high)) (PreH7 : (high < n)) (PreH8 : ((low - 1 ) <= i)) (PreH9 : (i < j)) (PreH10 : (j <= high)) (PreH11 : (((@Zlength PointF) (cur)) = n)) (PreH12 : (fp32_eq ((Znth high cur inhabitant).(pointf_x) ) pivot_x)) (PreH13 : (fp32_eq ((Znth high cur inhabitant).(pointf_y) ) pivot_y)) (PreH14 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (cur)) )) (PreH15 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (cur)) )) (PreH16 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa cur ) /\ ((@In PointF) pb cur )) /\ ((@In PointF) pc cur )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH17 : (fp32_isFinite (pointf_get_x ((pointf_mk (pivot_x) (pivot_y)))) )) (PreH18 : (fp32_isFinite (pointf_get_y ((pointf_mk (pivot_x) (pivot_y)))) )) (PreH19 : (pointf_xy_partition_scan_inv l cur low high (pointf_mk (pivot_x) (pivot_y)) i j )),
  ((( &( "c" ) )) # Int  |-> retval)
  **  (PointFArray.full pts n cur )
  **  ((( &( "ay" ) )) # Float  |-> (pointf_get_y ((Znth j cur inhabitant))))
  **  ((( &( "ax" ) )) # Float  |-> (pointf_get_x ((Znth j cur inhabitant))))
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "pivot_x" ) )) # Float  |-> pivot_x)
  **  ((( &( "pivot_y" ) )) # Float  |-> pivot_y)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition partition_xy_points_safety_wit_4 :=
forall (l: (@list PointF)) (pts: Z) (n: Z) (low: Z) (high: Z) (cur: (@list PointF)) (i: Z) (j: Z) (pivot_x: fp32) (pivot_y: fp32) (retval: Z)  `(Inhabited PointF) (PreH1 : (retval <= 0)) (PreH2 : (retval = (pointf_cmp_xy ((pointf_mk ((pointf_get_x ((Znth j cur inhabitant)))) ((pointf_get_y ((Znth j cur inhabitant)))))) ((pointf_mk (pivot_x) (pivot_y)))))) (PreH3 : (j < high)) (PreH4 : (0 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (0 <= low)) (PreH7 : (low <= high)) (PreH8 : (high < n)) (PreH9 : ((low - 1 ) <= i)) (PreH10 : (i < j)) (PreH11 : (j <= high)) (PreH12 : (((@Zlength PointF) (cur)) = n)) (PreH13 : (fp32_eq ((Znth high cur inhabitant).(pointf_x) ) pivot_x)) (PreH14 : (fp32_eq ((Znth high cur inhabitant).(pointf_y) ) pivot_y)) (PreH15 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (cur)) )) (PreH16 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (cur)) )) (PreH17 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa cur ) /\ ((@In PointF) pb cur )) /\ ((@In PointF) pc cur )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH18 : (fp32_isFinite (pointf_get_x ((pointf_mk (pivot_x) (pivot_y)))) )) (PreH19 : (fp32_isFinite (pointf_get_y ((pointf_mk (pivot_x) (pivot_y)))) )) (PreH20 : (pointf_xy_partition_scan_inv l cur low high (pointf_mk (pivot_x) (pivot_y)) i j )),
  ((( &( "c" ) )) # Int  |-> retval)
  **  (PointFArray.full pts n cur )
  **  ((( &( "ay" ) )) # Float  |-> (pointf_get_y ((Znth j cur inhabitant))))
  **  ((( &( "ax" ) )) # Float  |-> (pointf_get_x ((Znth j cur inhabitant))))
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "pivot_x" ) )) # Float  |-> pivot_x)
  **  ((( &( "pivot_y" ) )) # Float  |-> pivot_y)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition partition_xy_points_safety_wit_5 :=
forall (l: (@list PointF)) (pts: Z) (n: Z) (low: Z) (high: Z) (cur: (@list PointF)) (i: Z) (j: Z) (pivot_x: fp32) (pivot_y: fp32) (retval: Z)  `(Inhabited PointF) (PreH1 : (retval <= 0)) (PreH2 : (retval = (pointf_cmp_xy ((pointf_mk ((pointf_get_x ((Znth j cur inhabitant)))) ((pointf_get_y ((Znth j cur inhabitant)))))) ((pointf_mk (pivot_x) (pivot_y)))))) (PreH3 : (j < high)) (PreH4 : (0 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (0 <= low)) (PreH7 : (low <= high)) (PreH8 : (high < n)) (PreH9 : ((low - 1 ) <= i)) (PreH10 : (i < j)) (PreH11 : (j <= high)) (PreH12 : (((@Zlength PointF) (cur)) = n)) (PreH13 : (fp32_eq ((Znth high cur inhabitant).(pointf_x) ) pivot_x)) (PreH14 : (fp32_eq ((Znth high cur inhabitant).(pointf_y) ) pivot_y)) (PreH15 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (cur)) )) (PreH16 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (cur)) )) (PreH17 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa cur ) /\ ((@In PointF) pb cur )) /\ ((@In PointF) pc cur )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH18 : (fp32_isFinite (pointf_get_x ((pointf_mk (pivot_x) (pivot_y)))) )) (PreH19 : (fp32_isFinite (pointf_get_y ((pointf_mk (pivot_x) (pivot_y)))) )) (PreH20 : (pointf_xy_partition_scan_inv l cur low high (pointf_mk (pivot_x) (pivot_y)) i j )),
  ((( &( "c" ) )) # Int  |-> retval)
  **  (PointFArray.full pts n cur )
  **  ((( &( "ay" ) )) # Float  |-> (pointf_get_y ((Znth j cur inhabitant))))
  **  ((( &( "ax" ) )) # Float  |-> (pointf_get_x ((Znth j cur inhabitant))))
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "pivot_x" ) )) # Float  |-> pivot_x)
  **  ((( &( "pivot_y" ) )) # Float  |-> pivot_y)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition partition_xy_points_safety_wit_6 :=
forall (l: (@list PointF)) (pts: Z) (n: Z) (low: Z) (high: Z) (cur: (@list PointF)) (i: Z) (j: Z) (pivot_x: fp32) (pivot_y: fp32) (retval: Z)  `(Inhabited PointF) (PreH1 : ((i + 1 ) <> j)) (PreH2 : (retval <= 0)) (PreH3 : (retval = (pointf_cmp_xy ((pointf_mk ((pointf_get_x ((Znth j cur inhabitant)))) ((pointf_get_y ((Znth j cur inhabitant)))))) ((pointf_mk (pivot_x) (pivot_y)))))) (PreH4 : (j < high)) (PreH5 : (0 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (0 <= low)) (PreH8 : (low <= high)) (PreH9 : (high < n)) (PreH10 : ((low - 1 ) <= i)) (PreH11 : (i < j)) (PreH12 : (j <= high)) (PreH13 : (((@Zlength PointF) (cur)) = n)) (PreH14 : (fp32_eq ((Znth high cur inhabitant).(pointf_x) ) pivot_x)) (PreH15 : (fp32_eq ((Znth high cur inhabitant).(pointf_y) ) pivot_y)) (PreH16 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (cur)) )) (PreH17 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (cur)) )) (PreH18 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa cur ) /\ ((@In PointF) pb cur )) /\ ((@In PointF) pc cur )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH19 : (fp32_isFinite (pointf_get_x ((pointf_mk (pivot_x) (pivot_y)))) )) (PreH20 : (fp32_isFinite (pointf_get_y ((pointf_mk (pivot_x) (pivot_y)))) )) (PreH21 : (pointf_xy_partition_scan_inv l cur low high (pointf_mk (pivot_x) (pivot_y)) i j )),
  (PointFArray.full pts n (pointf_swap (cur) ((i + 1 )) (j)) )
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "i" ) )) # Int  |-> (i + 1 ))
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "pivot_x" ) )) # Float  |-> pivot_x)
  **  ((( &( "pivot_y" ) )) # Float  |-> pivot_y)
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition partition_xy_points_safety_wit_7 :=
forall (l: (@list PointF)) (pts: Z) (n: Z) (low: Z) (high: Z) (cur: (@list PointF)) (i: Z) (j: Z) (pivot_x: fp32) (pivot_y: fp32) (retval: Z)  `(Inhabited PointF) (PreH1 : ((i + 1 ) <> j)) (PreH2 : (retval <= 0)) (PreH3 : (retval = (pointf_cmp_xy ((pointf_mk ((pointf_get_x ((Znth j cur inhabitant)))) ((pointf_get_y ((Znth j cur inhabitant)))))) ((pointf_mk (pivot_x) (pivot_y)))))) (PreH4 : (j < high)) (PreH5 : (0 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (0 <= low)) (PreH8 : (low <= high)) (PreH9 : (high < n)) (PreH10 : ((low - 1 ) <= i)) (PreH11 : (i < j)) (PreH12 : (j <= high)) (PreH13 : (((@Zlength PointF) (cur)) = n)) (PreH14 : (fp32_eq ((Znth high cur inhabitant).(pointf_x) ) pivot_x)) (PreH15 : (fp32_eq ((Znth high cur inhabitant).(pointf_y) ) pivot_y)) (PreH16 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (cur)) )) (PreH17 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (cur)) )) (PreH18 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa cur ) /\ ((@In PointF) pb cur )) /\ ((@In PointF) pc cur )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH19 : (fp32_isFinite (pointf_get_x ((pointf_mk (pivot_x) (pivot_y)))) )) (PreH20 : (fp32_isFinite (pointf_get_y ((pointf_mk (pivot_x) (pivot_y)))) )) (PreH21 : (pointf_xy_partition_scan_inv l cur low high (pointf_mk (pivot_x) (pivot_y)) i j )),
  (PointFArray.full pts n (pointf_swap (cur) ((i + 1 )) (j)) )
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "i" ) )) # Int  |-> (i + 1 ))
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "pivot_x" ) )) # Float  |-> pivot_x)
  **  ((( &( "pivot_y" ) )) # Float  |-> pivot_y)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition partition_xy_points_safety_wit_8 :=
forall (l: (@list PointF)) (pts: Z) (n: Z) (low: Z) (high: Z) (cur: (@list PointF)) (i: Z) (j: Z) (pivot_x: fp32) (pivot_y: fp32) (retval: Z)  `(Inhabited PointF) (PreH1 : ((i + 1 ) = j)) (PreH2 : (retval <= 0)) (PreH3 : (retval = (pointf_cmp_xy ((pointf_mk ((pointf_get_x ((Znth j cur inhabitant)))) ((pointf_get_y ((Znth j cur inhabitant)))))) ((pointf_mk (pivot_x) (pivot_y)))))) (PreH4 : (j < high)) (PreH5 : (0 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (0 <= low)) (PreH8 : (low <= high)) (PreH9 : (high < n)) (PreH10 : ((low - 1 ) <= i)) (PreH11 : (i < j)) (PreH12 : (j <= high)) (PreH13 : (((@Zlength PointF) (cur)) = n)) (PreH14 : (fp32_eq ((Znth high cur inhabitant).(pointf_x) ) pivot_x)) (PreH15 : (fp32_eq ((Znth high cur inhabitant).(pointf_y) ) pivot_y)) (PreH16 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (cur)) )) (PreH17 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (cur)) )) (PreH18 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa cur ) /\ ((@In PointF) pb cur )) /\ ((@In PointF) pc cur )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH19 : (fp32_isFinite (pointf_get_x ((pointf_mk (pivot_x) (pivot_y)))) )) (PreH20 : (fp32_isFinite (pointf_get_y ((pointf_mk (pivot_x) (pivot_y)))) )) (PreH21 : (pointf_xy_partition_scan_inv l cur low high (pointf_mk (pivot_x) (pivot_y)) i j )),
  (PointFArray.full pts n cur )
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "i" ) )) # Int  |-> (i + 1 ))
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "pivot_x" ) )) # Float  |-> pivot_x)
  **  ((( &( "pivot_y" ) )) # Float  |-> pivot_y)
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition partition_xy_points_safety_wit_9 :=
forall (l: (@list PointF)) (pts: Z) (n: Z) (low: Z) (high: Z) (cur: (@list PointF)) (i: Z) (j: Z) (pivot_x: fp32) (pivot_y: fp32) (retval: Z)  `(Inhabited PointF) (PreH1 : ((i + 1 ) = j)) (PreH2 : (retval <= 0)) (PreH3 : (retval = (pointf_cmp_xy ((pointf_mk ((pointf_get_x ((Znth j cur inhabitant)))) ((pointf_get_y ((Znth j cur inhabitant)))))) ((pointf_mk (pivot_x) (pivot_y)))))) (PreH4 : (j < high)) (PreH5 : (0 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (0 <= low)) (PreH8 : (low <= high)) (PreH9 : (high < n)) (PreH10 : ((low - 1 ) <= i)) (PreH11 : (i < j)) (PreH12 : (j <= high)) (PreH13 : (((@Zlength PointF) (cur)) = n)) (PreH14 : (fp32_eq ((Znth high cur inhabitant).(pointf_x) ) pivot_x)) (PreH15 : (fp32_eq ((Znth high cur inhabitant).(pointf_y) ) pivot_y)) (PreH16 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (cur)) )) (PreH17 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (cur)) )) (PreH18 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa cur ) /\ ((@In PointF) pb cur )) /\ ((@In PointF) pc cur )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH19 : (fp32_isFinite (pointf_get_x ((pointf_mk (pivot_x) (pivot_y)))) )) (PreH20 : (fp32_isFinite (pointf_get_y ((pointf_mk (pivot_x) (pivot_y)))) )) (PreH21 : (pointf_xy_partition_scan_inv l cur low high (pointf_mk (pivot_x) (pivot_y)) i j )),
  (PointFArray.full pts n cur )
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "i" ) )) # Int  |-> (i + 1 ))
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "pivot_x" ) )) # Float  |-> pivot_x)
  **  ((( &( "pivot_y" ) )) # Float  |-> pivot_y)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition partition_xy_points_safety_wit_10 :=
forall (l: (@list PointF)) (pts: Z) (n: Z) (low: Z) (high: Z) (cur: (@list PointF)) (i: Z) (j: Z) (pivot_x: fp32) (pivot_y: fp32) (retval: Z)  `(Inhabited PointF) (PreH1 : (retval > 0)) (PreH2 : (retval = (pointf_cmp_xy ((pointf_mk ((pointf_get_x ((Znth j cur inhabitant)))) ((pointf_get_y ((Znth j cur inhabitant)))))) ((pointf_mk (pivot_x) (pivot_y)))))) (PreH3 : (j < high)) (PreH4 : (0 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (0 <= low)) (PreH7 : (low <= high)) (PreH8 : (high < n)) (PreH9 : ((low - 1 ) <= i)) (PreH10 : (i < j)) (PreH11 : (j <= high)) (PreH12 : (((@Zlength PointF) (cur)) = n)) (PreH13 : (fp32_eq ((Znth high cur inhabitant).(pointf_x) ) pivot_x)) (PreH14 : (fp32_eq ((Znth high cur inhabitant).(pointf_y) ) pivot_y)) (PreH15 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (cur)) )) (PreH16 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (cur)) )) (PreH17 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa cur ) /\ ((@In PointF) pb cur )) /\ ((@In PointF) pc cur )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH18 : (fp32_isFinite (pointf_get_x ((pointf_mk (pivot_x) (pivot_y)))) )) (PreH19 : (fp32_isFinite (pointf_get_y ((pointf_mk (pivot_x) (pivot_y)))) )) (PreH20 : (pointf_xy_partition_scan_inv l cur low high (pointf_mk (pivot_x) (pivot_y)) i j )),
  (PointFArray.full pts n cur )
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "pivot_x" ) )) # Float  |-> pivot_x)
  **  ((( &( "pivot_y" ) )) # Float  |-> pivot_y)
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition partition_xy_points_safety_wit_11 :=
forall (l: (@list PointF)) (pts: Z) (n: Z) (low: Z) (high: Z) (cur: (@list PointF)) (i: Z) (j: Z) (pivot_x: fp32) (pivot_y: fp32) (retval: Z)  `(Inhabited PointF) (PreH1 : (retval > 0)) (PreH2 : (retval = (pointf_cmp_xy ((pointf_mk ((pointf_get_x ((Znth j cur inhabitant)))) ((pointf_get_y ((Znth j cur inhabitant)))))) ((pointf_mk (pivot_x) (pivot_y)))))) (PreH3 : (j < high)) (PreH4 : (0 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (0 <= low)) (PreH7 : (low <= high)) (PreH8 : (high < n)) (PreH9 : ((low - 1 ) <= i)) (PreH10 : (i < j)) (PreH11 : (j <= high)) (PreH12 : (((@Zlength PointF) (cur)) = n)) (PreH13 : (fp32_eq ((Znth high cur inhabitant).(pointf_x) ) pivot_x)) (PreH14 : (fp32_eq ((Znth high cur inhabitant).(pointf_y) ) pivot_y)) (PreH15 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (cur)) )) (PreH16 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (cur)) )) (PreH17 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa cur ) /\ ((@In PointF) pb cur )) /\ ((@In PointF) pc cur )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH18 : (fp32_isFinite (pointf_get_x ((pointf_mk (pivot_x) (pivot_y)))) )) (PreH19 : (fp32_isFinite (pointf_get_y ((pointf_mk (pivot_x) (pivot_y)))) )) (PreH20 : (pointf_xy_partition_scan_inv l cur low high (pointf_mk (pivot_x) (pivot_y)) i j )),
  (PointFArray.full pts n cur )
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "pivot_x" ) )) # Float  |-> pivot_x)
  **  ((( &( "pivot_y" ) )) # Float  |-> pivot_y)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition partition_xy_points_safety_wit_12 :=
forall (l: (@list PointF)) (pts: Z) (n: Z) (low: Z) (high: Z) (cur: (@list PointF)) (i: Z) (j: Z) (pivot_x: fp32) (pivot_y: fp32)  `(Inhabited PointF) (PreH1 : (j >= high)) (PreH2 : (0 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= low)) (PreH5 : (low <= high)) (PreH6 : (high < n)) (PreH7 : ((low - 1 ) <= i)) (PreH8 : (i < j)) (PreH9 : (j <= high)) (PreH10 : (((@Zlength PointF) (cur)) = n)) (PreH11 : (fp32_eq ((Znth high cur inhabitant).(pointf_x) ) pivot_x)) (PreH12 : (fp32_eq ((Znth high cur inhabitant).(pointf_y) ) pivot_y)) (PreH13 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (cur)) )) (PreH14 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (cur)) )) (PreH15 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa cur ) /\ ((@In PointF) pb cur )) /\ ((@In PointF) pc cur )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH16 : (fp32_isFinite (pointf_get_x ((pointf_mk (pivot_x) (pivot_y)))) )) (PreH17 : (fp32_isFinite (pointf_get_y ((pointf_mk (pivot_x) (pivot_y)))) )) (PreH18 : (pointf_xy_partition_scan_inv l cur low high (pointf_mk (pivot_x) (pivot_y)) i j )),
  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "pivot_x" ) )) # Float  |-> pivot_x)
  **  ((( &( "pivot_y" ) )) # Float  |-> pivot_y)
  **  (PointFArray.full pts n cur )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition partition_xy_points_safety_wit_13 :=
forall (l: (@list PointF)) (pts: Z) (n: Z) (low: Z) (high: Z) (cur: (@list PointF)) (i: Z) (j: Z) (pivot_x: fp32) (pivot_y: fp32)  `(Inhabited PointF) (PreH1 : (j >= high)) (PreH2 : (0 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= low)) (PreH5 : (low <= high)) (PreH6 : (high < n)) (PreH7 : ((low - 1 ) <= i)) (PreH8 : (i < j)) (PreH9 : (j <= high)) (PreH10 : (((@Zlength PointF) (cur)) = n)) (PreH11 : (fp32_eq ((Znth high cur inhabitant).(pointf_x) ) pivot_x)) (PreH12 : (fp32_eq ((Znth high cur inhabitant).(pointf_y) ) pivot_y)) (PreH13 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (cur)) )) (PreH14 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (cur)) )) (PreH15 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa cur ) /\ ((@In PointF) pb cur )) /\ ((@In PointF) pc cur )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH16 : (fp32_isFinite (pointf_get_x ((pointf_mk (pivot_x) (pivot_y)))) )) (PreH17 : (fp32_isFinite (pointf_get_y ((pointf_mk (pivot_x) (pivot_y)))) )) (PreH18 : (pointf_xy_partition_scan_inv l cur low high (pointf_mk (pivot_x) (pivot_y)) i j )),
  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "pivot_x" ) )) # Float  |-> pivot_x)
  **  ((( &( "pivot_y" ) )) # Float  |-> pivot_y)
  **  (PointFArray.full pts n cur )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition partition_xy_points_entail_wit_1 :=
(
forall (l: (@list PointF)) (pts: Z) (n: Z) (low: Z) (high: Z)  `(Inhabited PointF) (PreH1 : (0 <= low)) (PreH2 : (low <= high)) (PreH3 : (high < n)) (PreH4 : (0 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (((@Zlength PointF) (l)) = n)) (PreH7 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (l)) )) (PreH8 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (l)) )) (PreH9 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa l ) /\ ((@In PointF) pb l )) /\ ((@In PointF) pc l )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))),
  (PointFArray.full pts n l )
|--
  EX (cur: (@list PointF)) ,
  “ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= low) ”
  &&  “ (low <= high) ”
  &&  “ (high < n) ”
  &&  “ ((low - 1 ) <= (low - 1 )) ”
  &&  “ ((low - 1 ) < low) ”
  &&  “ (low <= high) ”
  &&  “ (((@Zlength PointF) (cur)) = n) ”
  &&  “ (fp32_eq ((Znth high cur inhabitant).(pointf_x) ) (pointf_get_x ((Znth high l inhabitant)))) ”
  &&  “ (fp32_eq ((Znth high cur inhabitant).(pointf_y) ) (pointf_get_y ((Znth high l inhabitant)))) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (cur)) ) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (cur)) ) ”
  &&  “ forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa cur ) /\ ((@In PointF) pb cur )) /\ ((@In PointF) pc cur )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) ))) ”
  &&  “ (fp32_isFinite (pointf_get_x ((pointf_mk ((pointf_get_x ((Znth high l inhabitant)))) ((pointf_get_y ((Znth high l inhabitant))))))) ) ”
  &&  “ (fp32_isFinite (pointf_get_y ((pointf_mk ((pointf_get_x ((Znth high l inhabitant)))) ((pointf_get_y ((Znth high l inhabitant))))))) ) ”
  &&  “ (pointf_xy_partition_scan_inv l cur low high (pointf_mk ((pointf_get_x ((Znth high l inhabitant)))) ((pointf_get_y ((Znth high l inhabitant))))) (low - 1 ) low ) ”
  &&  (PointFArray.full pts n cur )
) \/
(
forall (l: (@list PointF)) (n: Z) (low: Z) (high: Z)  `(Inhabited PointF) (PreH1 : (0 <= low)) (PreH2 : (low <= high)) (PreH3 : (high < n)) (PreH4 : (0 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (((@Zlength PointF) (l)) = n)) (PreH7 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (l)) )) (PreH8 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (l)) )) (PreH9 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa l ) /\ ((@In PointF) pb l )) /\ ((@In PointF) pc l )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))),
  TT && emp 
|--
  “ (pointf_xy_partition_scan_inv l l low high (pointf_mk ((pointf_get_x ((Znth high l inhabitant)))) ((pointf_get_y ((Znth high l inhabitant))))) (low - 1 ) low ) ”
  &&  “ (fp32_isFinite (pointf_get_y ((pointf_mk ((pointf_get_x ((Znth high l inhabitant)))) ((pointf_get_y ((Znth high l inhabitant))))))) ) ”
  &&  “ (fp32_isFinite (pointf_get_x ((pointf_mk ((pointf_get_x ((Znth high l inhabitant)))) ((pointf_get_y ((Znth high l inhabitant))))))) ) ”
  &&  “ (fp32_eq ((Znth high l inhabitant).(pointf_y) ) (pointf_get_y ((Znth high l inhabitant)))) ”
  &&  “ (fp32_eq ((Znth high l inhabitant).(pointf_x) ) (pointf_get_x ((Znth high l inhabitant)))) ”
  &&  emp
).

Definition partition_xy_points_entail_wit_1_split_goal_1 :=
forall (l: (@list PointF)) (n: Z) (low: Z) (high: Z)  `(Inhabited PointF) (PreH1 : (0 <= low)) (PreH2 : (low <= high)) (PreH3 : (high < n)) (PreH4 : (0 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (((@Zlength PointF) (l)) = n)) (PreH7 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (l)) )) (PreH8 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (l)) )) (PreH9 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa l ) /\ ((@In PointF) pb l )) /\ ((@In PointF) pc l )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))),
  (pointf_xy_partition_scan_inv l l low high (pointf_mk ((pointf_get_x ((Znth high l inhabitant)))) ((pointf_get_y ((Znth high l inhabitant))))) (low - 1 ) low )
.

Definition partition_xy_points_entail_wit_1_split_goal_2 :=
forall (l: (@list PointF)) (n: Z) (low: Z) (high: Z)  `(Inhabited PointF) (PreH1 : (0 <= low)) (PreH2 : (low <= high)) (PreH3 : (high < n)) (PreH4 : (0 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (((@Zlength PointF) (l)) = n)) (PreH7 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (l)) )) (PreH8 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (l)) )) (PreH9 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa l ) /\ ((@In PointF) pb l )) /\ ((@In PointF) pc l )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))),
  (fp32_isFinite (pointf_get_y ((pointf_mk ((pointf_get_x ((Znth high l inhabitant)))) ((pointf_get_y ((Znth high l inhabitant))))))) )
.

Definition partition_xy_points_entail_wit_1_split_goal_3 :=
forall (l: (@list PointF)) (n: Z) (low: Z) (high: Z)  `(Inhabited PointF) (PreH1 : (0 <= low)) (PreH2 : (low <= high)) (PreH3 : (high < n)) (PreH4 : (0 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (((@Zlength PointF) (l)) = n)) (PreH7 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (l)) )) (PreH8 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (l)) )) (PreH9 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa l ) /\ ((@In PointF) pb l )) /\ ((@In PointF) pc l )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))),
  (fp32_isFinite (pointf_get_x ((pointf_mk ((pointf_get_x ((Znth high l inhabitant)))) ((pointf_get_y ((Znth high l inhabitant))))))) )
.

Definition partition_xy_points_entail_wit_1_split_goal_4 :=
forall (l: (@list PointF)) (n: Z) (low: Z) (high: Z)  `(Inhabited PointF) (PreH1 : (0 <= low)) (PreH2 : (low <= high)) (PreH3 : (high < n)) (PreH4 : (0 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (((@Zlength PointF) (l)) = n)) (PreH7 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (l)) )) (PreH8 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (l)) )) (PreH9 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa l ) /\ ((@In PointF) pb l )) /\ ((@In PointF) pc l )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))),
  (fp32_eq ((Znth high l inhabitant).(pointf_y) ) (pointf_get_y ((Znth high l inhabitant))))
.

Definition partition_xy_points_entail_wit_1_split_goal_5 :=
forall (l: (@list PointF)) (n: Z) (low: Z) (high: Z)  `(Inhabited PointF) (PreH1 : (0 <= low)) (PreH2 : (low <= high)) (PreH3 : (high < n)) (PreH4 : (0 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (((@Zlength PointF) (l)) = n)) (PreH7 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (l)) )) (PreH8 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (l)) )) (PreH9 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa l ) /\ ((@In PointF) pb l )) /\ ((@In PointF) pc l )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))),
  (fp32_eq ((Znth high l inhabitant).(pointf_x) ) (pointf_get_x ((Znth high l inhabitant))))
.

Definition partition_xy_points_entail_wit_2_1 :=
(
forall (l: (@list PointF)) (pts: Z) (n: Z) (low: Z) (high: Z) (cur: (@list PointF)) (i: Z) (j: Z) (pivot_x: fp32) (pivot_y: fp32) (retval: Z)  `(Inhabited PointF) (PreH1 : ((i + 1 ) <> j)) (PreH2 : (retval <= 0)) (PreH3 : (retval = (pointf_cmp_xy ((pointf_mk ((pointf_get_x ((Znth j cur inhabitant)))) ((pointf_get_y ((Znth j cur inhabitant)))))) ((pointf_mk (pivot_x) (pivot_y)))))) (PreH4 : (j < high)) (PreH5 : (0 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (0 <= low)) (PreH8 : (low <= high)) (PreH9 : (high < n)) (PreH10 : ((low - 1 ) <= i)) (PreH11 : (i < j)) (PreH12 : (j <= high)) (PreH13 : (((@Zlength PointF) (cur)) = n)) (PreH14 : (fp32_eq ((Znth high cur inhabitant).(pointf_x) ) pivot_x)) (PreH15 : (fp32_eq ((Znth high cur inhabitant).(pointf_y) ) pivot_y)) (PreH16 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (cur)) )) (PreH17 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (cur)) )) (PreH18 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa cur ) /\ ((@In PointF) pb cur )) /\ ((@In PointF) pc cur )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH19 : (fp32_isFinite (pointf_get_x ((pointf_mk (pivot_x) (pivot_y)))) )) (PreH20 : (fp32_isFinite (pointf_get_y ((pointf_mk (pivot_x) (pivot_y)))) )) (PreH21 : (pointf_xy_partition_scan_inv l cur low high (pointf_mk (pivot_x) (pivot_y)) i j )),
  (PointFArray.full pts n (pointf_swap (cur) ((i + 1 )) (j)) )
|--
  EX (cur_2: (@list PointF)) ,
  “ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= low) ”
  &&  “ (low <= high) ”
  &&  “ (high < n) ”
  &&  “ ((low - 1 ) <= (i + 1 )) ”
  &&  “ ((i + 1 ) < (j + 1 )) ”
  &&  “ ((j + 1 ) <= high) ”
  &&  “ (((@Zlength PointF) (cur_2)) = n) ”
  &&  “ (fp32_eq ((Znth high cur_2 inhabitant).(pointf_x) ) pivot_x) ”
  &&  “ (fp32_eq ((Znth high cur_2 inhabitant).(pointf_y) ) pivot_y) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (cur_2)) ) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (cur_2)) ) ”
  &&  “ forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa cur_2 ) /\ ((@In PointF) pb cur_2 )) /\ ((@In PointF) pc cur_2 )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) ))) ”
  &&  “ (fp32_isFinite (pointf_get_x ((pointf_mk (pivot_x) (pivot_y)))) ) ”
  &&  “ (fp32_isFinite (pointf_get_y ((pointf_mk (pivot_x) (pivot_y)))) ) ”
  &&  “ (pointf_xy_partition_scan_inv l cur_2 low high (pointf_mk (pivot_x) (pivot_y)) (i + 1 ) (j + 1 ) ) ”
  &&  (PointFArray.full pts n cur_2 )
) \/
(
forall (l: (@list PointF)) (n: Z) (low: Z) (high: Z) (cur: (@list PointF)) (i: Z) (j: Z) (pivot_x: fp32) (pivot_y: fp32) (retval: Z)  `(Inhabited PointF) (PreH1 : ((i + 1 ) <> j)) (PreH2 : (retval <= 0)) (PreH3 : (retval = (pointf_cmp_xy ((pointf_mk ((pointf_get_x ((Znth j cur inhabitant)))) ((pointf_get_y ((Znth j cur inhabitant)))))) ((pointf_mk (pivot_x) (pivot_y)))))) (PreH4 : (j < high)) (PreH5 : (0 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (0 <= low)) (PreH8 : (low <= high)) (PreH9 : (high < n)) (PreH10 : ((low - 1 ) <= i)) (PreH11 : (i < j)) (PreH12 : (j <= high)) (PreH13 : (((@Zlength PointF) (cur)) = n)) (PreH14 : (fp32_eq ((Znth high cur inhabitant).(pointf_x) ) pivot_x)) (PreH15 : (fp32_eq ((Znth high cur inhabitant).(pointf_y) ) pivot_y)) (PreH16 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (cur)) )) (PreH17 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (cur)) )) (PreH18 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa cur ) /\ ((@In PointF) pb cur )) /\ ((@In PointF) pc cur )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH19 : (fp32_isFinite (pointf_get_x ((pointf_mk (pivot_x) (pivot_y)))) )) (PreH20 : (fp32_isFinite (pointf_get_y ((pointf_mk (pivot_x) (pivot_y)))) )) (PreH21 : (pointf_xy_partition_scan_inv l cur low high (pointf_mk (pivot_x) (pivot_y)) i j )),
  TT && emp 
|--
  “ (pointf_xy_partition_scan_inv l (pointf_swap (cur) ((i + 1 )) (j)) low high (pointf_mk (pivot_x) (pivot_y)) (i + 1 ) (j + 1 ) ) ”
  &&  “ forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa (pointf_swap (cur) ((i + 1 )) (j)) ) /\ ((@In PointF) pb (pointf_swap (cur) ((i + 1 )) (j)) )) /\ ((@In PointF) pc (pointf_swap (cur) ((i + 1 )) (j)) )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) ))) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) ((pointf_swap (cur) ((i + 1 )) (j)))) ) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) ((pointf_swap (cur) ((i + 1 )) (j)))) ) ”
  &&  “ (fp32_eq ((Znth high (pointf_swap (cur) ((i + 1 )) (j)) inhabitant).(pointf_y) ) pivot_y) ”
  &&  “ (fp32_eq ((Znth high (pointf_swap (cur) ((i + 1 )) (j)) inhabitant).(pointf_x) ) pivot_x) ”
  &&  “ (((@Zlength PointF) ((pointf_swap (cur) ((i + 1 )) (j)))) = n) ”
  &&  emp
).

Definition partition_xy_points_entail_wit_2_1_split_goal_1 :=
forall (l: (@list PointF)) (n: Z) (low: Z) (high: Z) (cur: (@list PointF)) (i: Z) (j: Z) (pivot_x: fp32) (pivot_y: fp32) (retval: Z)  `(Inhabited PointF) (PreH1 : ((i + 1 ) <> j)) (PreH2 : (retval <= 0)) (PreH3 : (retval = (pointf_cmp_xy ((pointf_mk ((pointf_get_x ((Znth j cur inhabitant)))) ((pointf_get_y ((Znth j cur inhabitant)))))) ((pointf_mk (pivot_x) (pivot_y)))))) (PreH4 : (j < high)) (PreH5 : (0 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (0 <= low)) (PreH8 : (low <= high)) (PreH9 : (high < n)) (PreH10 : ((low - 1 ) <= i)) (PreH11 : (i < j)) (PreH12 : (j <= high)) (PreH13 : (((@Zlength PointF) (cur)) = n)) (PreH14 : (fp32_eq ((Znth high cur inhabitant).(pointf_x) ) pivot_x)) (PreH15 : (fp32_eq ((Znth high cur inhabitant).(pointf_y) ) pivot_y)) (PreH16 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (cur)) )) (PreH17 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (cur)) )) (PreH18 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa cur ) /\ ((@In PointF) pb cur )) /\ ((@In PointF) pc cur )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH19 : (fp32_isFinite (pointf_get_x ((pointf_mk (pivot_x) (pivot_y)))) )) (PreH20 : (fp32_isFinite (pointf_get_y ((pointf_mk (pivot_x) (pivot_y)))) )) (PreH21 : (pointf_xy_partition_scan_inv l cur low high (pointf_mk (pivot_x) (pivot_y)) i j )),
  (pointf_xy_partition_scan_inv l (pointf_swap (cur) ((i + 1 )) (j)) low high (pointf_mk (pivot_x) (pivot_y)) (i + 1 ) (j + 1 ) )
.

Definition partition_xy_points_entail_wit_2_1_split_goal_2 :=
forall (l: (@list PointF)) (n: Z) (low: Z) (high: Z) (cur: (@list PointF)) (i: Z) (j: Z) (pivot_x: fp32) (pivot_y: fp32) (retval: Z)  `(Inhabited PointF) (PreH1 : ((i + 1 ) <> j)) (PreH2 : (retval <= 0)) (PreH3 : (retval = (pointf_cmp_xy ((pointf_mk ((pointf_get_x ((Znth j cur inhabitant)))) ((pointf_get_y ((Znth j cur inhabitant)))))) ((pointf_mk (pivot_x) (pivot_y)))))) (PreH4 : (j < high)) (PreH5 : (0 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (0 <= low)) (PreH8 : (low <= high)) (PreH9 : (high < n)) (PreH10 : ((low - 1 ) <= i)) (PreH11 : (i < j)) (PreH12 : (j <= high)) (PreH13 : (((@Zlength PointF) (cur)) = n)) (PreH14 : (fp32_eq ((Znth high cur inhabitant).(pointf_x) ) pivot_x)) (PreH15 : (fp32_eq ((Znth high cur inhabitant).(pointf_y) ) pivot_y)) (PreH16 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (cur)) )) (PreH17 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (cur)) )) (PreH18 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa cur ) /\ ((@In PointF) pb cur )) /\ ((@In PointF) pc cur )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH19 : (fp32_isFinite (pointf_get_x ((pointf_mk (pivot_x) (pivot_y)))) )) (PreH20 : (fp32_isFinite (pointf_get_y ((pointf_mk (pivot_x) (pivot_y)))) )) (PreH21 : (pointf_xy_partition_scan_inv l cur low high (pointf_mk (pivot_x) (pivot_y)) i j )),
  forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa (pointf_swap (cur) ((i + 1 )) (j)) ) /\ ((@In PointF) pb (pointf_swap (cur) ((i + 1 )) (j)) )) /\ ((@In PointF) pc (pointf_swap (cur) ((i + 1 )) (j)) )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))
.

Definition partition_xy_points_entail_wit_2_1_split_goal_3 :=
forall (l: (@list PointF)) (n: Z) (low: Z) (high: Z) (cur: (@list PointF)) (i: Z) (j: Z) (pivot_x: fp32) (pivot_y: fp32) (retval: Z)  `(Inhabited PointF) (PreH1 : ((i + 1 ) <> j)) (PreH2 : (retval <= 0)) (PreH3 : (retval = (pointf_cmp_xy ((pointf_mk ((pointf_get_x ((Znth j cur inhabitant)))) ((pointf_get_y ((Znth j cur inhabitant)))))) ((pointf_mk (pivot_x) (pivot_y)))))) (PreH4 : (j < high)) (PreH5 : (0 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (0 <= low)) (PreH8 : (low <= high)) (PreH9 : (high < n)) (PreH10 : ((low - 1 ) <= i)) (PreH11 : (i < j)) (PreH12 : (j <= high)) (PreH13 : (((@Zlength PointF) (cur)) = n)) (PreH14 : (fp32_eq ((Znth high cur inhabitant).(pointf_x) ) pivot_x)) (PreH15 : (fp32_eq ((Znth high cur inhabitant).(pointf_y) ) pivot_y)) (PreH16 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (cur)) )) (PreH17 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (cur)) )) (PreH18 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa cur ) /\ ((@In PointF) pb cur )) /\ ((@In PointF) pc cur )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH19 : (fp32_isFinite (pointf_get_x ((pointf_mk (pivot_x) (pivot_y)))) )) (PreH20 : (fp32_isFinite (pointf_get_y ((pointf_mk (pivot_x) (pivot_y)))) )) (PreH21 : (pointf_xy_partition_scan_inv l cur low high (pointf_mk (pivot_x) (pivot_y)) i j )),
  ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) ((pointf_swap (cur) ((i + 1 )) (j)))) )
.

Definition partition_xy_points_entail_wit_2_1_split_goal_4 :=
forall (l: (@list PointF)) (n: Z) (low: Z) (high: Z) (cur: (@list PointF)) (i: Z) (j: Z) (pivot_x: fp32) (pivot_y: fp32) (retval: Z)  `(Inhabited PointF) (PreH1 : ((i + 1 ) <> j)) (PreH2 : (retval <= 0)) (PreH3 : (retval = (pointf_cmp_xy ((pointf_mk ((pointf_get_x ((Znth j cur inhabitant)))) ((pointf_get_y ((Znth j cur inhabitant)))))) ((pointf_mk (pivot_x) (pivot_y)))))) (PreH4 : (j < high)) (PreH5 : (0 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (0 <= low)) (PreH8 : (low <= high)) (PreH9 : (high < n)) (PreH10 : ((low - 1 ) <= i)) (PreH11 : (i < j)) (PreH12 : (j <= high)) (PreH13 : (((@Zlength PointF) (cur)) = n)) (PreH14 : (fp32_eq ((Znth high cur inhabitant).(pointf_x) ) pivot_x)) (PreH15 : (fp32_eq ((Znth high cur inhabitant).(pointf_y) ) pivot_y)) (PreH16 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (cur)) )) (PreH17 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (cur)) )) (PreH18 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa cur ) /\ ((@In PointF) pb cur )) /\ ((@In PointF) pc cur )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH19 : (fp32_isFinite (pointf_get_x ((pointf_mk (pivot_x) (pivot_y)))) )) (PreH20 : (fp32_isFinite (pointf_get_y ((pointf_mk (pivot_x) (pivot_y)))) )) (PreH21 : (pointf_xy_partition_scan_inv l cur low high (pointf_mk (pivot_x) (pivot_y)) i j )),
  ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) ((pointf_swap (cur) ((i + 1 )) (j)))) )
.

Definition partition_xy_points_entail_wit_2_1_split_goal_5 :=
forall (l: (@list PointF)) (n: Z) (low: Z) (high: Z) (cur: (@list PointF)) (i: Z) (j: Z) (pivot_x: fp32) (pivot_y: fp32) (retval: Z)  `(Inhabited PointF) (PreH1 : ((i + 1 ) <> j)) (PreH2 : (retval <= 0)) (PreH3 : (retval = (pointf_cmp_xy ((pointf_mk ((pointf_get_x ((Znth j cur inhabitant)))) ((pointf_get_y ((Znth j cur inhabitant)))))) ((pointf_mk (pivot_x) (pivot_y)))))) (PreH4 : (j < high)) (PreH5 : (0 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (0 <= low)) (PreH8 : (low <= high)) (PreH9 : (high < n)) (PreH10 : ((low - 1 ) <= i)) (PreH11 : (i < j)) (PreH12 : (j <= high)) (PreH13 : (((@Zlength PointF) (cur)) = n)) (PreH14 : (fp32_eq ((Znth high cur inhabitant).(pointf_x) ) pivot_x)) (PreH15 : (fp32_eq ((Znth high cur inhabitant).(pointf_y) ) pivot_y)) (PreH16 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (cur)) )) (PreH17 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (cur)) )) (PreH18 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa cur ) /\ ((@In PointF) pb cur )) /\ ((@In PointF) pc cur )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH19 : (fp32_isFinite (pointf_get_x ((pointf_mk (pivot_x) (pivot_y)))) )) (PreH20 : (fp32_isFinite (pointf_get_y ((pointf_mk (pivot_x) (pivot_y)))) )) (PreH21 : (pointf_xy_partition_scan_inv l cur low high (pointf_mk (pivot_x) (pivot_y)) i j )),
  (fp32_eq ((Znth high (pointf_swap (cur) ((i + 1 )) (j)) inhabitant).(pointf_y) ) pivot_y)
.

Definition partition_xy_points_entail_wit_2_1_split_goal_6 :=
forall (l: (@list PointF)) (n: Z) (low: Z) (high: Z) (cur: (@list PointF)) (i: Z) (j: Z) (pivot_x: fp32) (pivot_y: fp32) (retval: Z)  `(Inhabited PointF) (PreH1 : ((i + 1 ) <> j)) (PreH2 : (retval <= 0)) (PreH3 : (retval = (pointf_cmp_xy ((pointf_mk ((pointf_get_x ((Znth j cur inhabitant)))) ((pointf_get_y ((Znth j cur inhabitant)))))) ((pointf_mk (pivot_x) (pivot_y)))))) (PreH4 : (j < high)) (PreH5 : (0 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (0 <= low)) (PreH8 : (low <= high)) (PreH9 : (high < n)) (PreH10 : ((low - 1 ) <= i)) (PreH11 : (i < j)) (PreH12 : (j <= high)) (PreH13 : (((@Zlength PointF) (cur)) = n)) (PreH14 : (fp32_eq ((Znth high cur inhabitant).(pointf_x) ) pivot_x)) (PreH15 : (fp32_eq ((Znth high cur inhabitant).(pointf_y) ) pivot_y)) (PreH16 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (cur)) )) (PreH17 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (cur)) )) (PreH18 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa cur ) /\ ((@In PointF) pb cur )) /\ ((@In PointF) pc cur )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH19 : (fp32_isFinite (pointf_get_x ((pointf_mk (pivot_x) (pivot_y)))) )) (PreH20 : (fp32_isFinite (pointf_get_y ((pointf_mk (pivot_x) (pivot_y)))) )) (PreH21 : (pointf_xy_partition_scan_inv l cur low high (pointf_mk (pivot_x) (pivot_y)) i j )),
  (fp32_eq ((Znth high (pointf_swap (cur) ((i + 1 )) (j)) inhabitant).(pointf_x) ) pivot_x)
.

Definition partition_xy_points_entail_wit_2_1_split_goal_7 :=
forall (l: (@list PointF)) (n: Z) (low: Z) (high: Z) (cur: (@list PointF)) (i: Z) (j: Z) (pivot_x: fp32) (pivot_y: fp32) (retval: Z)  `(Inhabited PointF) (PreH1 : ((i + 1 ) <> j)) (PreH2 : (retval <= 0)) (PreH3 : (retval = (pointf_cmp_xy ((pointf_mk ((pointf_get_x ((Znth j cur inhabitant)))) ((pointf_get_y ((Znth j cur inhabitant)))))) ((pointf_mk (pivot_x) (pivot_y)))))) (PreH4 : (j < high)) (PreH5 : (0 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (0 <= low)) (PreH8 : (low <= high)) (PreH9 : (high < n)) (PreH10 : ((low - 1 ) <= i)) (PreH11 : (i < j)) (PreH12 : (j <= high)) (PreH13 : (((@Zlength PointF) (cur)) = n)) (PreH14 : (fp32_eq ((Znth high cur inhabitant).(pointf_x) ) pivot_x)) (PreH15 : (fp32_eq ((Znth high cur inhabitant).(pointf_y) ) pivot_y)) (PreH16 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (cur)) )) (PreH17 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (cur)) )) (PreH18 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa cur ) /\ ((@In PointF) pb cur )) /\ ((@In PointF) pc cur )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH19 : (fp32_isFinite (pointf_get_x ((pointf_mk (pivot_x) (pivot_y)))) )) (PreH20 : (fp32_isFinite (pointf_get_y ((pointf_mk (pivot_x) (pivot_y)))) )) (PreH21 : (pointf_xy_partition_scan_inv l cur low high (pointf_mk (pivot_x) (pivot_y)) i j )),
  (((@Zlength PointF) ((pointf_swap (cur) ((i + 1 )) (j)))) = n)
.

Definition partition_xy_points_entail_wit_2_2 :=
(
forall (l: (@list PointF)) (pts: Z) (n: Z) (low: Z) (high: Z) (cur: (@list PointF)) (i: Z) (j: Z) (pivot_x: fp32) (pivot_y: fp32) (retval: Z)  `(Inhabited PointF) (PreH1 : ((i + 1 ) = j)) (PreH2 : (retval <= 0)) (PreH3 : (retval = (pointf_cmp_xy ((pointf_mk ((pointf_get_x ((Znth j cur inhabitant)))) ((pointf_get_y ((Znth j cur inhabitant)))))) ((pointf_mk (pivot_x) (pivot_y)))))) (PreH4 : (j < high)) (PreH5 : (0 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (0 <= low)) (PreH8 : (low <= high)) (PreH9 : (high < n)) (PreH10 : ((low - 1 ) <= i)) (PreH11 : (i < j)) (PreH12 : (j <= high)) (PreH13 : (((@Zlength PointF) (cur)) = n)) (PreH14 : (fp32_eq ((Znth high cur inhabitant).(pointf_x) ) pivot_x)) (PreH15 : (fp32_eq ((Znth high cur inhabitant).(pointf_y) ) pivot_y)) (PreH16 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (cur)) )) (PreH17 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (cur)) )) (PreH18 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa cur ) /\ ((@In PointF) pb cur )) /\ ((@In PointF) pc cur )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH19 : (fp32_isFinite (pointf_get_x ((pointf_mk (pivot_x) (pivot_y)))) )) (PreH20 : (fp32_isFinite (pointf_get_y ((pointf_mk (pivot_x) (pivot_y)))) )) (PreH21 : (pointf_xy_partition_scan_inv l cur low high (pointf_mk (pivot_x) (pivot_y)) i j )),
  (PointFArray.full pts n cur )
|--
  EX (cur_2: (@list PointF)) ,
  “ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= low) ”
  &&  “ (low <= high) ”
  &&  “ (high < n) ”
  &&  “ ((low - 1 ) <= (i + 1 )) ”
  &&  “ ((i + 1 ) < (j + 1 )) ”
  &&  “ ((j + 1 ) <= high) ”
  &&  “ (((@Zlength PointF) (cur_2)) = n) ”
  &&  “ (fp32_eq ((Znth high cur_2 inhabitant).(pointf_x) ) pivot_x) ”
  &&  “ (fp32_eq ((Znth high cur_2 inhabitant).(pointf_y) ) pivot_y) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (cur_2)) ) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (cur_2)) ) ”
  &&  “ forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa cur_2 ) /\ ((@In PointF) pb cur_2 )) /\ ((@In PointF) pc cur_2 )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) ))) ”
  &&  “ (fp32_isFinite (pointf_get_x ((pointf_mk (pivot_x) (pivot_y)))) ) ”
  &&  “ (fp32_isFinite (pointf_get_y ((pointf_mk (pivot_x) (pivot_y)))) ) ”
  &&  “ (pointf_xy_partition_scan_inv l cur_2 low high (pointf_mk (pivot_x) (pivot_y)) (i + 1 ) (j + 1 ) ) ”
  &&  (PointFArray.full pts n cur_2 )
) \/
(
forall (l: (@list PointF)) (n: Z) (low: Z) (high: Z) (cur: (@list PointF)) (i: Z) (j: Z) (pivot_x: fp32) (pivot_y: fp32) (retval: Z)  `(Inhabited PointF) (PreH1 : ((i + 1 ) = j)) (PreH2 : (retval <= 0)) (PreH3 : (retval = (pointf_cmp_xy ((pointf_mk ((pointf_get_x ((Znth j cur inhabitant)))) ((pointf_get_y ((Znth j cur inhabitant)))))) ((pointf_mk (pivot_x) (pivot_y)))))) (PreH4 : (j < high)) (PreH5 : (0 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (0 <= low)) (PreH8 : (low <= high)) (PreH9 : (high < n)) (PreH10 : ((low - 1 ) <= i)) (PreH11 : (i < j)) (PreH12 : (j <= high)) (PreH13 : (((@Zlength PointF) (cur)) = n)) (PreH14 : (fp32_eq ((Znth high cur inhabitant).(pointf_x) ) pivot_x)) (PreH15 : (fp32_eq ((Znth high cur inhabitant).(pointf_y) ) pivot_y)) (PreH16 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (cur)) )) (PreH17 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (cur)) )) (PreH18 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa cur ) /\ ((@In PointF) pb cur )) /\ ((@In PointF) pc cur )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH19 : (fp32_isFinite (pointf_get_x ((pointf_mk (pivot_x) (pivot_y)))) )) (PreH20 : (fp32_isFinite (pointf_get_y ((pointf_mk (pivot_x) (pivot_y)))) )) (PreH21 : (pointf_xy_partition_scan_inv l cur low high (pointf_mk (pivot_x) (pivot_y)) i j )),
  TT && emp 
|--
  “ (pointf_xy_partition_scan_inv l cur low high (pointf_mk (pivot_x) (pivot_y)) (i + 1 ) ((i + 1 ) + 1 ) ) ”
  &&  emp
).

Definition partition_xy_points_entail_wit_2_2_split_goal_1 :=
forall (l: (@list PointF)) (n: Z) (low: Z) (high: Z) (cur: (@list PointF)) (i: Z) (j: Z) (pivot_x: fp32) (pivot_y: fp32) (retval: Z)  `(Inhabited PointF) (PreH1 : ((i + 1 ) = j)) (PreH2 : (retval <= 0)) (PreH3 : (retval = (pointf_cmp_xy ((pointf_mk ((pointf_get_x ((Znth j cur inhabitant)))) ((pointf_get_y ((Znth j cur inhabitant)))))) ((pointf_mk (pivot_x) (pivot_y)))))) (PreH4 : (j < high)) (PreH5 : (0 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (0 <= low)) (PreH8 : (low <= high)) (PreH9 : (high < n)) (PreH10 : ((low - 1 ) <= i)) (PreH11 : (i < j)) (PreH12 : (j <= high)) (PreH13 : (((@Zlength PointF) (cur)) = n)) (PreH14 : (fp32_eq ((Znth high cur inhabitant).(pointf_x) ) pivot_x)) (PreH15 : (fp32_eq ((Znth high cur inhabitant).(pointf_y) ) pivot_y)) (PreH16 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (cur)) )) (PreH17 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (cur)) )) (PreH18 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa cur ) /\ ((@In PointF) pb cur )) /\ ((@In PointF) pc cur )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH19 : (fp32_isFinite (pointf_get_x ((pointf_mk (pivot_x) (pivot_y)))) )) (PreH20 : (fp32_isFinite (pointf_get_y ((pointf_mk (pivot_x) (pivot_y)))) )) (PreH21 : (pointf_xy_partition_scan_inv l cur low high (pointf_mk (pivot_x) (pivot_y)) i j )),
  (pointf_xy_partition_scan_inv l cur low high (pointf_mk (pivot_x) (pivot_y)) (i + 1 ) ((i + 1 ) + 1 ) )
.

Definition partition_xy_points_entail_wit_2_3 :=
(
forall (l: (@list PointF)) (pts: Z) (n: Z) (low: Z) (high: Z) (cur: (@list PointF)) (i: Z) (j: Z) (pivot_x: fp32) (pivot_y: fp32) (retval: Z)  `(Inhabited PointF) (PreH1 : (retval > 0)) (PreH2 : (retval = (pointf_cmp_xy ((pointf_mk ((pointf_get_x ((Znth j cur inhabitant)))) ((pointf_get_y ((Znth j cur inhabitant)))))) ((pointf_mk (pivot_x) (pivot_y)))))) (PreH3 : (j < high)) (PreH4 : (0 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (0 <= low)) (PreH7 : (low <= high)) (PreH8 : (high < n)) (PreH9 : ((low - 1 ) <= i)) (PreH10 : (i < j)) (PreH11 : (j <= high)) (PreH12 : (((@Zlength PointF) (cur)) = n)) (PreH13 : (fp32_eq ((Znth high cur inhabitant).(pointf_x) ) pivot_x)) (PreH14 : (fp32_eq ((Znth high cur inhabitant).(pointf_y) ) pivot_y)) (PreH15 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (cur)) )) (PreH16 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (cur)) )) (PreH17 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa cur ) /\ ((@In PointF) pb cur )) /\ ((@In PointF) pc cur )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH18 : (fp32_isFinite (pointf_get_x ((pointf_mk (pivot_x) (pivot_y)))) )) (PreH19 : (fp32_isFinite (pointf_get_y ((pointf_mk (pivot_x) (pivot_y)))) )) (PreH20 : (pointf_xy_partition_scan_inv l cur low high (pointf_mk (pivot_x) (pivot_y)) i j )),
  (PointFArray.full pts n cur )
|--
  EX (cur_2: (@list PointF)) ,
  “ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= low) ”
  &&  “ (low <= high) ”
  &&  “ (high < n) ”
  &&  “ ((low - 1 ) <= i) ”
  &&  “ (i < (j + 1 )) ”
  &&  “ ((j + 1 ) <= high) ”
  &&  “ (((@Zlength PointF) (cur_2)) = n) ”
  &&  “ (fp32_eq ((Znth high cur_2 inhabitant).(pointf_x) ) pivot_x) ”
  &&  “ (fp32_eq ((Znth high cur_2 inhabitant).(pointf_y) ) pivot_y) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (cur_2)) ) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (cur_2)) ) ”
  &&  “ forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa cur_2 ) /\ ((@In PointF) pb cur_2 )) /\ ((@In PointF) pc cur_2 )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) ))) ”
  &&  “ (fp32_isFinite (pointf_get_x ((pointf_mk (pivot_x) (pivot_y)))) ) ”
  &&  “ (fp32_isFinite (pointf_get_y ((pointf_mk (pivot_x) (pivot_y)))) ) ”
  &&  “ (pointf_xy_partition_scan_inv l cur_2 low high (pointf_mk (pivot_x) (pivot_y)) i (j + 1 ) ) ”
  &&  (PointFArray.full pts n cur_2 )
) \/
(
forall (l: (@list PointF)) (n: Z) (low: Z) (high: Z) (cur: (@list PointF)) (i: Z) (j: Z) (pivot_x: fp32) (pivot_y: fp32) (retval: Z)  `(Inhabited PointF) (PreH1 : (retval > 0)) (PreH2 : (retval = (pointf_cmp_xy ((pointf_mk ((pointf_get_x ((Znth j cur inhabitant)))) ((pointf_get_y ((Znth j cur inhabitant)))))) ((pointf_mk (pivot_x) (pivot_y)))))) (PreH3 : (j < high)) (PreH4 : (0 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (0 <= low)) (PreH7 : (low <= high)) (PreH8 : (high < n)) (PreH9 : ((low - 1 ) <= i)) (PreH10 : (i < j)) (PreH11 : (j <= high)) (PreH12 : (((@Zlength PointF) (cur)) = n)) (PreH13 : (fp32_eq ((Znth high cur inhabitant).(pointf_x) ) pivot_x)) (PreH14 : (fp32_eq ((Znth high cur inhabitant).(pointf_y) ) pivot_y)) (PreH15 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (cur)) )) (PreH16 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (cur)) )) (PreH17 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa cur ) /\ ((@In PointF) pb cur )) /\ ((@In PointF) pc cur )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH18 : (fp32_isFinite (pointf_get_x ((pointf_mk (pivot_x) (pivot_y)))) )) (PreH19 : (fp32_isFinite (pointf_get_y ((pointf_mk (pivot_x) (pivot_y)))) )) (PreH20 : (pointf_xy_partition_scan_inv l cur low high (pointf_mk (pivot_x) (pivot_y)) i j )),
  TT && emp 
|--
  “ (pointf_xy_partition_scan_inv l cur low high (pointf_mk (pivot_x) (pivot_y)) i (j + 1 ) ) ”
  &&  emp
).

Definition partition_xy_points_entail_wit_2_3_split_goal_1 :=
forall (l: (@list PointF)) (n: Z) (low: Z) (high: Z) (cur: (@list PointF)) (i: Z) (j: Z) (pivot_x: fp32) (pivot_y: fp32) (retval: Z)  `(Inhabited PointF) (PreH1 : (retval > 0)) (PreH2 : (retval = (pointf_cmp_xy ((pointf_mk ((pointf_get_x ((Znth j cur inhabitant)))) ((pointf_get_y ((Znth j cur inhabitant)))))) ((pointf_mk (pivot_x) (pivot_y)))))) (PreH3 : (j < high)) (PreH4 : (0 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (0 <= low)) (PreH7 : (low <= high)) (PreH8 : (high < n)) (PreH9 : ((low - 1 ) <= i)) (PreH10 : (i < j)) (PreH11 : (j <= high)) (PreH12 : (((@Zlength PointF) (cur)) = n)) (PreH13 : (fp32_eq ((Znth high cur inhabitant).(pointf_x) ) pivot_x)) (PreH14 : (fp32_eq ((Znth high cur inhabitant).(pointf_y) ) pivot_y)) (PreH15 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (cur)) )) (PreH16 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (cur)) )) (PreH17 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa cur ) /\ ((@In PointF) pb cur )) /\ ((@In PointF) pc cur )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH18 : (fp32_isFinite (pointf_get_x ((pointf_mk (pivot_x) (pivot_y)))) )) (PreH19 : (fp32_isFinite (pointf_get_y ((pointf_mk (pivot_x) (pivot_y)))) )) (PreH20 : (pointf_xy_partition_scan_inv l cur low high (pointf_mk (pivot_x) (pivot_y)) i j )),
  (pointf_xy_partition_scan_inv l cur low high (pointf_mk (pivot_x) (pivot_y)) i (j + 1 ) )
.

Definition partition_xy_points_return_wit_1 :=
(
forall (l: (@list PointF)) (pts: Z) (n: Z) (low: Z) (high: Z) (cur: (@list PointF)) (i: Z) (j: Z) (pivot_x: fp32) (pivot_y: fp32)  `(Inhabited PointF) (PreH1 : ((i + 1 ) <> high)) (PreH2 : (j >= high)) (PreH3 : (0 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (0 <= low)) (PreH6 : (low <= high)) (PreH7 : (high < n)) (PreH8 : ((low - 1 ) <= i)) (PreH9 : (i < j)) (PreH10 : (j <= high)) (PreH11 : (((@Zlength PointF) (cur)) = n)) (PreH12 : (fp32_eq ((Znth high cur inhabitant).(pointf_x) ) pivot_x)) (PreH13 : (fp32_eq ((Znth high cur inhabitant).(pointf_y) ) pivot_y)) (PreH14 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (cur)) )) (PreH15 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (cur)) )) (PreH16 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa cur ) /\ ((@In PointF) pb cur )) /\ ((@In PointF) pc cur )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH17 : (fp32_isFinite (pointf_get_x ((pointf_mk (pivot_x) (pivot_y)))) )) (PreH18 : (fp32_isFinite (pointf_get_y ((pointf_mk (pivot_x) (pivot_y)))) )) (PreH19 : (pointf_xy_partition_scan_inv l cur low high (pointf_mk (pivot_x) (pivot_y)) i j )),
  (PointFArray.full pts n (pointf_swap (cur) ((i + 1 )) (high)) )
|--
  EX (out: (@list PointF)) ,
  “ (low <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= high) ”
  &&  “ (pointf_permutation l out ) ”
  &&  “ (pointf_same_outside_range l out low high ) ”
  &&  “ (pointf_xy_partitioned_at out low high (i + 1 ) ) ”
  &&  (PointFArray.full pts n out )
) \/
(
forall (l: (@list PointF)) (n: Z) (low: Z) (high: Z) (cur: (@list PointF)) (i: Z) (j: Z) (pivot_x: fp32) (pivot_y: fp32)  `(Inhabited PointF) (PreH1 : ((i + 1 ) <> high)) (PreH2 : (j >= high)) (PreH3 : (0 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (0 <= low)) (PreH6 : (low <= high)) (PreH7 : (high < n)) (PreH8 : ((low - 1 ) <= i)) (PreH9 : (i < j)) (PreH10 : (j <= high)) (PreH11 : (((@Zlength PointF) (cur)) = n)) (PreH12 : (fp32_eq ((Znth high cur inhabitant).(pointf_x) ) pivot_x)) (PreH13 : (fp32_eq ((Znth high cur inhabitant).(pointf_y) ) pivot_y)) (PreH14 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (cur)) )) (PreH15 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (cur)) )) (PreH16 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa cur ) /\ ((@In PointF) pb cur )) /\ ((@In PointF) pc cur )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH17 : (fp32_isFinite (pointf_get_x ((pointf_mk (pivot_x) (pivot_y)))) )) (PreH18 : (fp32_isFinite (pointf_get_y ((pointf_mk (pivot_x) (pivot_y)))) )) (PreH19 : (pointf_xy_partition_scan_inv l cur low high (pointf_mk (pivot_x) (pivot_y)) i j )),
  TT && emp 
|--
  “ (pointf_xy_partitioned_at (pointf_swap (cur) ((i + 1 )) (high)) low high (i + 1 ) ) ”
  &&  “ (pointf_same_outside_range l (pointf_swap (cur) ((i + 1 )) (high)) low high ) ”
  &&  “ (pointf_permutation l (pointf_swap (cur) ((i + 1 )) (high)) ) ”
  &&  emp
).

Definition partition_xy_points_return_wit_1_split_goal_1 :=
forall (l: (@list PointF)) (n: Z) (low: Z) (high: Z) (cur: (@list PointF)) (i: Z) (j: Z) (pivot_x: fp32) (pivot_y: fp32)  `(Inhabited PointF) (PreH1 : ((i + 1 ) <> high)) (PreH2 : (j >= high)) (PreH3 : (0 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (0 <= low)) (PreH6 : (low <= high)) (PreH7 : (high < n)) (PreH8 : ((low - 1 ) <= i)) (PreH9 : (i < j)) (PreH10 : (j <= high)) (PreH11 : (((@Zlength PointF) (cur)) = n)) (PreH12 : (fp32_eq ((Znth high cur inhabitant).(pointf_x) ) pivot_x)) (PreH13 : (fp32_eq ((Znth high cur inhabitant).(pointf_y) ) pivot_y)) (PreH14 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (cur)) )) (PreH15 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (cur)) )) (PreH16 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa cur ) /\ ((@In PointF) pb cur )) /\ ((@In PointF) pc cur )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH17 : (fp32_isFinite (pointf_get_x ((pointf_mk (pivot_x) (pivot_y)))) )) (PreH18 : (fp32_isFinite (pointf_get_y ((pointf_mk (pivot_x) (pivot_y)))) )) (PreH19 : (pointf_xy_partition_scan_inv l cur low high (pointf_mk (pivot_x) (pivot_y)) i j )),
  (pointf_xy_partitioned_at (pointf_swap (cur) ((i + 1 )) (high)) low high (i + 1 ) )
.

Definition partition_xy_points_return_wit_1_split_goal_2 :=
forall (l: (@list PointF)) (n: Z) (low: Z) (high: Z) (cur: (@list PointF)) (i: Z) (j: Z) (pivot_x: fp32) (pivot_y: fp32)  `(Inhabited PointF) (PreH1 : ((i + 1 ) <> high)) (PreH2 : (j >= high)) (PreH3 : (0 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (0 <= low)) (PreH6 : (low <= high)) (PreH7 : (high < n)) (PreH8 : ((low - 1 ) <= i)) (PreH9 : (i < j)) (PreH10 : (j <= high)) (PreH11 : (((@Zlength PointF) (cur)) = n)) (PreH12 : (fp32_eq ((Znth high cur inhabitant).(pointf_x) ) pivot_x)) (PreH13 : (fp32_eq ((Znth high cur inhabitant).(pointf_y) ) pivot_y)) (PreH14 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (cur)) )) (PreH15 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (cur)) )) (PreH16 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa cur ) /\ ((@In PointF) pb cur )) /\ ((@In PointF) pc cur )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH17 : (fp32_isFinite (pointf_get_x ((pointf_mk (pivot_x) (pivot_y)))) )) (PreH18 : (fp32_isFinite (pointf_get_y ((pointf_mk (pivot_x) (pivot_y)))) )) (PreH19 : (pointf_xy_partition_scan_inv l cur low high (pointf_mk (pivot_x) (pivot_y)) i j )),
  (pointf_same_outside_range l (pointf_swap (cur) ((i + 1 )) (high)) low high )
.

Definition partition_xy_points_return_wit_1_split_goal_3 :=
forall (l: (@list PointF)) (n: Z) (low: Z) (high: Z) (cur: (@list PointF)) (i: Z) (j: Z) (pivot_x: fp32) (pivot_y: fp32)  `(Inhabited PointF) (PreH1 : ((i + 1 ) <> high)) (PreH2 : (j >= high)) (PreH3 : (0 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (0 <= low)) (PreH6 : (low <= high)) (PreH7 : (high < n)) (PreH8 : ((low - 1 ) <= i)) (PreH9 : (i < j)) (PreH10 : (j <= high)) (PreH11 : (((@Zlength PointF) (cur)) = n)) (PreH12 : (fp32_eq ((Znth high cur inhabitant).(pointf_x) ) pivot_x)) (PreH13 : (fp32_eq ((Znth high cur inhabitant).(pointf_y) ) pivot_y)) (PreH14 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (cur)) )) (PreH15 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (cur)) )) (PreH16 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa cur ) /\ ((@In PointF) pb cur )) /\ ((@In PointF) pc cur )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH17 : (fp32_isFinite (pointf_get_x ((pointf_mk (pivot_x) (pivot_y)))) )) (PreH18 : (fp32_isFinite (pointf_get_y ((pointf_mk (pivot_x) (pivot_y)))) )) (PreH19 : (pointf_xy_partition_scan_inv l cur low high (pointf_mk (pivot_x) (pivot_y)) i j )),
  (pointf_permutation l (pointf_swap (cur) ((i + 1 )) (high)) )
.

Definition partition_xy_points_return_wit_2 :=
(
forall (l: (@list PointF)) (pts: Z) (n: Z) (low: Z) (high: Z) (cur: (@list PointF)) (i: Z) (j: Z) (pivot_x: fp32) (pivot_y: fp32)  `(Inhabited PointF) (PreH1 : ((i + 1 ) = high)) (PreH2 : (j >= high)) (PreH3 : (0 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (0 <= low)) (PreH6 : (low <= high)) (PreH7 : (high < n)) (PreH8 : ((low - 1 ) <= i)) (PreH9 : (i < j)) (PreH10 : (j <= high)) (PreH11 : (((@Zlength PointF) (cur)) = n)) (PreH12 : (fp32_eq ((Znth high cur inhabitant).(pointf_x) ) pivot_x)) (PreH13 : (fp32_eq ((Znth high cur inhabitant).(pointf_y) ) pivot_y)) (PreH14 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (cur)) )) (PreH15 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (cur)) )) (PreH16 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa cur ) /\ ((@In PointF) pb cur )) /\ ((@In PointF) pc cur )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH17 : (fp32_isFinite (pointf_get_x ((pointf_mk (pivot_x) (pivot_y)))) )) (PreH18 : (fp32_isFinite (pointf_get_y ((pointf_mk (pivot_x) (pivot_y)))) )) (PreH19 : (pointf_xy_partition_scan_inv l cur low high (pointf_mk (pivot_x) (pivot_y)) i j )),
  (PointFArray.full pts n cur )
|--
  EX (out: (@list PointF)) ,
  “ (low <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= high) ”
  &&  “ (pointf_permutation l out ) ”
  &&  “ (pointf_same_outside_range l out low high ) ”
  &&  “ (pointf_xy_partitioned_at out low high (i + 1 ) ) ”
  &&  (PointFArray.full pts n out )
) \/
(
forall (l: (@list PointF)) (n: Z) (low: Z) (high: Z) (cur: (@list PointF)) (i: Z) (j: Z) (pivot_x: fp32) (pivot_y: fp32)  `(Inhabited PointF) (PreH1 : ((i + 1 ) = high)) (PreH2 : (j >= high)) (PreH3 : (0 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (0 <= low)) (PreH6 : (low <= high)) (PreH7 : (high < n)) (PreH8 : ((low - 1 ) <= i)) (PreH9 : (i < j)) (PreH10 : (j <= high)) (PreH11 : (((@Zlength PointF) (cur)) = n)) (PreH12 : (fp32_eq ((Znth high cur inhabitant).(pointf_x) ) pivot_x)) (PreH13 : (fp32_eq ((Znth high cur inhabitant).(pointf_y) ) pivot_y)) (PreH14 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (cur)) )) (PreH15 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (cur)) )) (PreH16 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa cur ) /\ ((@In PointF) pb cur )) /\ ((@In PointF) pc cur )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH17 : (fp32_isFinite (pointf_get_x ((pointf_mk (pivot_x) (pivot_y)))) )) (PreH18 : (fp32_isFinite (pointf_get_y ((pointf_mk (pivot_x) (pivot_y)))) )) (PreH19 : (pointf_xy_partition_scan_inv l cur low high (pointf_mk (pivot_x) (pivot_y)) i j )),
  TT && emp 
|--
  “ (pointf_xy_partitioned_at cur low (i + 1 ) (i + 1 ) ) ”
  &&  “ (pointf_same_outside_range l cur low (i + 1 ) ) ”
  &&  “ (pointf_permutation l cur ) ”
  &&  emp
).

Definition partition_xy_points_return_wit_2_split_goal_1 :=
forall (l: (@list PointF)) (n: Z) (low: Z) (high: Z) (cur: (@list PointF)) (i: Z) (j: Z) (pivot_x: fp32) (pivot_y: fp32)  `(Inhabited PointF) (PreH1 : ((i + 1 ) = high)) (PreH2 : (j >= high)) (PreH3 : (0 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (0 <= low)) (PreH6 : (low <= high)) (PreH7 : (high < n)) (PreH8 : ((low - 1 ) <= i)) (PreH9 : (i < j)) (PreH10 : (j <= high)) (PreH11 : (((@Zlength PointF) (cur)) = n)) (PreH12 : (fp32_eq ((Znth high cur inhabitant).(pointf_x) ) pivot_x)) (PreH13 : (fp32_eq ((Znth high cur inhabitant).(pointf_y) ) pivot_y)) (PreH14 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (cur)) )) (PreH15 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (cur)) )) (PreH16 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa cur ) /\ ((@In PointF) pb cur )) /\ ((@In PointF) pc cur )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH17 : (fp32_isFinite (pointf_get_x ((pointf_mk (pivot_x) (pivot_y)))) )) (PreH18 : (fp32_isFinite (pointf_get_y ((pointf_mk (pivot_x) (pivot_y)))) )) (PreH19 : (pointf_xy_partition_scan_inv l cur low high (pointf_mk (pivot_x) (pivot_y)) i j )),
  (pointf_xy_partitioned_at cur low (i + 1 ) (i + 1 ) )
.

Definition partition_xy_points_return_wit_2_split_goal_2 :=
forall (l: (@list PointF)) (n: Z) (low: Z) (high: Z) (cur: (@list PointF)) (i: Z) (j: Z) (pivot_x: fp32) (pivot_y: fp32)  `(Inhabited PointF) (PreH1 : ((i + 1 ) = high)) (PreH2 : (j >= high)) (PreH3 : (0 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (0 <= low)) (PreH6 : (low <= high)) (PreH7 : (high < n)) (PreH8 : ((low - 1 ) <= i)) (PreH9 : (i < j)) (PreH10 : (j <= high)) (PreH11 : (((@Zlength PointF) (cur)) = n)) (PreH12 : (fp32_eq ((Znth high cur inhabitant).(pointf_x) ) pivot_x)) (PreH13 : (fp32_eq ((Znth high cur inhabitant).(pointf_y) ) pivot_y)) (PreH14 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (cur)) )) (PreH15 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (cur)) )) (PreH16 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa cur ) /\ ((@In PointF) pb cur )) /\ ((@In PointF) pc cur )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH17 : (fp32_isFinite (pointf_get_x ((pointf_mk (pivot_x) (pivot_y)))) )) (PreH18 : (fp32_isFinite (pointf_get_y ((pointf_mk (pivot_x) (pivot_y)))) )) (PreH19 : (pointf_xy_partition_scan_inv l cur low high (pointf_mk (pivot_x) (pivot_y)) i j )),
  (pointf_same_outside_range l cur low (i + 1 ) )
.

Definition partition_xy_points_return_wit_2_split_goal_3 :=
forall (l: (@list PointF)) (n: Z) (low: Z) (high: Z) (cur: (@list PointF)) (i: Z) (j: Z) (pivot_x: fp32) (pivot_y: fp32)  `(Inhabited PointF) (PreH1 : ((i + 1 ) = high)) (PreH2 : (j >= high)) (PreH3 : (0 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (0 <= low)) (PreH6 : (low <= high)) (PreH7 : (high < n)) (PreH8 : ((low - 1 ) <= i)) (PreH9 : (i < j)) (PreH10 : (j <= high)) (PreH11 : (((@Zlength PointF) (cur)) = n)) (PreH12 : (fp32_eq ((Znth high cur inhabitant).(pointf_x) ) pivot_x)) (PreH13 : (fp32_eq ((Znth high cur inhabitant).(pointf_y) ) pivot_y)) (PreH14 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (cur)) )) (PreH15 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (cur)) )) (PreH16 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa cur ) /\ ((@In PointF) pb cur )) /\ ((@In PointF) pc cur )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH17 : (fp32_isFinite (pointf_get_x ((pointf_mk (pivot_x) (pivot_y)))) )) (PreH18 : (fp32_isFinite (pointf_get_y ((pointf_mk (pivot_x) (pivot_y)))) )) (PreH19 : (pointf_xy_partition_scan_inv l cur low high (pointf_mk (pivot_x) (pivot_y)) i j )),
  (pointf_permutation l cur )
.

Definition partition_xy_points_partial_solve_wit_1 :=
forall (l: (@list PointF)) (pts: Z) (n: Z) (low: Z) (high: Z)  `(Inhabited PointF) (PreH1 : (0 <= low)) (PreH2 : (low <= high)) (PreH3 : (high < n)) (PreH4 : (0 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (((@Zlength PointF) (l)) = n)) (PreH7 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (l)) )) (PreH8 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (l)) )) (PreH9 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa l ) /\ ((@In PointF) pb l )) /\ ((@In PointF) pc l )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))),
  (PointFArray.full pts n l )
|--
  “ (0 <= low) ”
  &&  “ (low <= high) ”
  &&  “ (high < n) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (((@Zlength PointF) (l)) = n) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (l)) ) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (l)) ) ”
  &&  “ forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa l ) /\ ((@In PointF) pb l )) /\ ((@In PointF) pc l )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) ))) ”
  &&  ((&(((pts + (high * sizeof( "PointF" ))))  # "PointF" ->ₛ "x")) # Float  |-> (pointf_get_x ((Znth high l inhabitant))))
  **  (PointFArray.missing_i pts high 0 n l )
  **  ((&(((pts + (high * sizeof( "PointF" ))))  # "PointF" ->ₛ "y")) # Float  |-> (pointf_get_y ((Znth high l inhabitant))))
.

Definition partition_xy_points_partial_solve_wit_2 :=
forall (l: (@list PointF)) (pts: Z) (n: Z) (low: Z) (high: Z)  `(Inhabited PointF) (PreH1 : (0 <= low)) (PreH2 : (low <= high)) (PreH3 : (high < n)) (PreH4 : (0 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (((@Zlength PointF) (l)) = n)) (PreH7 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (l)) )) (PreH8 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (l)) )) (PreH9 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa l ) /\ ((@In PointF) pb l )) /\ ((@In PointF) pc l )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))),
  (PointFArray.full pts n l )
|--
  “ (0 <= low) ”
  &&  “ (low <= high) ”
  &&  “ (high < n) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (((@Zlength PointF) (l)) = n) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (l)) ) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (l)) ) ”
  &&  “ forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa l ) /\ ((@In PointF) pb l )) /\ ((@In PointF) pc l )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) ))) ”
  &&  ((&(((pts + (high * sizeof( "PointF" ))))  # "PointF" ->ₛ "y")) # Float  |-> (pointf_get_y ((Znth high l inhabitant))))
  **  (PointFArray.missing_i pts high 0 n l )
  **  ((&(((pts + (high * sizeof( "PointF" ))))  # "PointF" ->ₛ "x")) # Float  |-> (pointf_get_x ((Znth high l inhabitant))))
.

Definition partition_xy_points_partial_solve_wit_3 :=
forall (l: (@list PointF)) (pts: Z) (n: Z) (low: Z) (high: Z) (cur: (@list PointF)) (i: Z) (j: Z) (pivot_x: fp32) (pivot_y: fp32)  `(Inhabited PointF) (PreH1 : (j < high)) (PreH2 : (0 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= low)) (PreH5 : (low <= high)) (PreH6 : (high < n)) (PreH7 : ((low - 1 ) <= i)) (PreH8 : (i < j)) (PreH9 : (j <= high)) (PreH10 : (((@Zlength PointF) (cur)) = n)) (PreH11 : (fp32_eq ((Znth high cur inhabitant).(pointf_x) ) pivot_x)) (PreH12 : (fp32_eq ((Znth high cur inhabitant).(pointf_y) ) pivot_y)) (PreH13 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (cur)) )) (PreH14 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (cur)) )) (PreH15 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa cur ) /\ ((@In PointF) pb cur )) /\ ((@In PointF) pc cur )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH16 : (fp32_isFinite (pointf_get_x ((pointf_mk (pivot_x) (pivot_y)))) )) (PreH17 : (fp32_isFinite (pointf_get_y ((pointf_mk (pivot_x) (pivot_y)))) )) (PreH18 : (pointf_xy_partition_scan_inv l cur low high (pointf_mk (pivot_x) (pivot_y)) i j )),
  (PointFArray.full pts n cur )
|--
  “ (j < high) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= low) ”
  &&  “ (low <= high) ”
  &&  “ (high < n) ”
  &&  “ ((low - 1 ) <= i) ”
  &&  “ (i < j) ”
  &&  “ (j <= high) ”
  &&  “ (((@Zlength PointF) (cur)) = n) ”
  &&  “ (fp32_eq ((Znth high cur inhabitant).(pointf_x) ) pivot_x) ”
  &&  “ (fp32_eq ((Znth high cur inhabitant).(pointf_y) ) pivot_y) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (cur)) ) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (cur)) ) ”
  &&  “ forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa cur ) /\ ((@In PointF) pb cur )) /\ ((@In PointF) pc cur )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) ))) ”
  &&  “ (fp32_isFinite (pointf_get_x ((pointf_mk (pivot_x) (pivot_y)))) ) ”
  &&  “ (fp32_isFinite (pointf_get_y ((pointf_mk (pivot_x) (pivot_y)))) ) ”
  &&  “ (pointf_xy_partition_scan_inv l cur low high (pointf_mk (pivot_x) (pivot_y)) i j ) ”
  &&  ((&(((pts + (j * sizeof( "PointF" ))))  # "PointF" ->ₛ "x")) # Float  |-> (pointf_get_x ((Znth j cur inhabitant))))
  **  (PointFArray.missing_i pts j 0 n cur )
  **  ((&(((pts + (j * sizeof( "PointF" ))))  # "PointF" ->ₛ "y")) # Float  |-> (pointf_get_y ((Znth j cur inhabitant))))
.

Definition partition_xy_points_partial_solve_wit_4 :=
forall (l: (@list PointF)) (pts: Z) (n: Z) (low: Z) (high: Z) (cur: (@list PointF)) (i: Z) (j: Z) (pivot_x: fp32) (pivot_y: fp32)  `(Inhabited PointF) (PreH1 : (j < high)) (PreH2 : (0 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= low)) (PreH5 : (low <= high)) (PreH6 : (high < n)) (PreH7 : ((low - 1 ) <= i)) (PreH8 : (i < j)) (PreH9 : (j <= high)) (PreH10 : (((@Zlength PointF) (cur)) = n)) (PreH11 : (fp32_eq ((Znth high cur inhabitant).(pointf_x) ) pivot_x)) (PreH12 : (fp32_eq ((Znth high cur inhabitant).(pointf_y) ) pivot_y)) (PreH13 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (cur)) )) (PreH14 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (cur)) )) (PreH15 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa cur ) /\ ((@In PointF) pb cur )) /\ ((@In PointF) pc cur )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH16 : (fp32_isFinite (pointf_get_x ((pointf_mk (pivot_x) (pivot_y)))) )) (PreH17 : (fp32_isFinite (pointf_get_y ((pointf_mk (pivot_x) (pivot_y)))) )) (PreH18 : (pointf_xy_partition_scan_inv l cur low high (pointf_mk (pivot_x) (pivot_y)) i j )),
  (PointFArray.full pts n cur )
|--
  “ (j < high) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= low) ”
  &&  “ (low <= high) ”
  &&  “ (high < n) ”
  &&  “ ((low - 1 ) <= i) ”
  &&  “ (i < j) ”
  &&  “ (j <= high) ”
  &&  “ (((@Zlength PointF) (cur)) = n) ”
  &&  “ (fp32_eq ((Znth high cur inhabitant).(pointf_x) ) pivot_x) ”
  &&  “ (fp32_eq ((Znth high cur inhabitant).(pointf_y) ) pivot_y) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (cur)) ) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (cur)) ) ”
  &&  “ forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa cur ) /\ ((@In PointF) pb cur )) /\ ((@In PointF) pc cur )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) ))) ”
  &&  “ (fp32_isFinite (pointf_get_x ((pointf_mk (pivot_x) (pivot_y)))) ) ”
  &&  “ (fp32_isFinite (pointf_get_y ((pointf_mk (pivot_x) (pivot_y)))) ) ”
  &&  “ (pointf_xy_partition_scan_inv l cur low high (pointf_mk (pivot_x) (pivot_y)) i j ) ”
  &&  ((&(((pts + (j * sizeof( "PointF" ))))  # "PointF" ->ₛ "y")) # Float  |-> (pointf_get_y ((Znth j cur inhabitant))))
  **  (PointFArray.missing_i pts j 0 n cur )
  **  ((&(((pts + (j * sizeof( "PointF" ))))  # "PointF" ->ₛ "x")) # Float  |-> (pointf_get_x ((Znth j cur inhabitant))))
.

Definition partition_xy_points_partial_solve_wit_5_pure :=
(
forall (l: (@list PointF)) (pts: Z) (n: Z) (low: Z) (high: Z) (cur: (@list PointF)) (i: Z) (j: Z) (pivot_x: fp32) (pivot_y: fp32)  `(Inhabited PointF) (PreH1 : (j < high)) (PreH2 : (0 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= low)) (PreH5 : (low <= high)) (PreH6 : (high < n)) (PreH7 : ((low - 1 ) <= i)) (PreH8 : (i < j)) (PreH9 : (j <= high)) (PreH10 : (((@Zlength PointF) (cur)) = n)) (PreH11 : (fp32_eq ((Znth high cur inhabitant).(pointf_x) ) pivot_x)) (PreH12 : (fp32_eq ((Znth high cur inhabitant).(pointf_y) ) pivot_y)) (PreH13 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (cur)) )) (PreH14 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (cur)) )) (PreH15 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa cur ) /\ ((@In PointF) pb cur )) /\ ((@In PointF) pc cur )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH16 : (fp32_isFinite (pointf_get_x ((pointf_mk (pivot_x) (pivot_y)))) )) (PreH17 : (fp32_isFinite (pointf_get_y ((pointf_mk (pivot_x) (pivot_y)))) )) (PreH18 : (pointf_xy_partition_scan_inv l cur low high (pointf_mk (pivot_x) (pivot_y)) i j )),
  ((( &( "c" ) )) # Int  |->_)
  **  (PointFArray.full pts n cur )
  **  ((( &( "ay" ) )) # Float  |-> (pointf_get_y ((Znth j cur inhabitant))))
  **  ((( &( "ax" ) )) # Float  |-> (pointf_get_x ((Znth j cur inhabitant))))
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "pivot_x" ) )) # Float  |-> pivot_x)
  **  ((( &( "pivot_y" ) )) # Float  |-> pivot_y)
|--
  “ (fp32_isFinite (pointf_get_y ((pointf_mk ((pointf_get_x ((Znth j cur inhabitant)))) ((pointf_get_y ((Znth j cur inhabitant))))))) ) ”
  &&  “ (fp32_isFinite (pointf_get_x ((pointf_mk ((pointf_get_x ((Znth j cur inhabitant)))) ((pointf_get_y ((Znth j cur inhabitant))))))) ) ”
) \/
(
forall (l: (@list PointF)) (pts: Z) (n: Z) (low: Z) (high: Z) (cur: (@list PointF)) (i: Z) (j: Z) (pivot_x: fp32) (pivot_y: fp32)  `(Inhabited PointF) (PreH1 : (j <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (high <= INT_MAX)) (PreH4 : (low <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (j >= INT_MIN)) (PreH7 : (i >= INT_MIN)) (PreH8 : (high >= INT_MIN)) (PreH9 : (low >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : (j < high)) (PreH12 : (0 <= n)) (PreH13 : (n <= 50000)) (PreH14 : (0 <= low)) (PreH15 : (low <= high)) (PreH16 : (high < n)) (PreH17 : ((low - 1 ) <= i)) (PreH18 : (i < j)) (PreH19 : (j <= high)) (PreH20 : (((@Zlength PointF) (cur)) = n)) (PreH21 : (fp32_eq ((Znth high cur inhabitant).(pointf_x) ) pivot_x)) (PreH22 : (fp32_eq ((Znth high cur inhabitant).(pointf_y) ) pivot_y)) (PreH23 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (cur)) )) (PreH24 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (cur)) )) (PreH25 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa cur ) /\ ((@In PointF) pb cur )) /\ ((@In PointF) pc cur )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH26 : (fp32_isFinite (pointf_get_x ((pointf_mk (pivot_x) (pivot_y)))) )) (PreH27 : (fp32_isFinite (pointf_get_y ((pointf_mk (pivot_x) (pivot_y)))) )) (PreH28 : (pointf_xy_partition_scan_inv l cur low high (pointf_mk (pivot_x) (pivot_y)) i j )),
  ((( &( "c" ) )) # Int  |->_)
  **  (PointFArray.full pts n cur )
  **  ((( &( "ay" ) )) # Float  |-> (pointf_get_y ((Znth j cur inhabitant))))
  **  ((( &( "ax" ) )) # Float  |-> (pointf_get_x ((Znth j cur inhabitant))))
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "pivot_x" ) )) # Float  |-> pivot_x)
  **  ((( &( "pivot_y" ) )) # Float  |-> pivot_y)
|--
  “ (fp32_isFinite (pointf_get_x ((pointf_mk ((pointf_get_x ((Znth j cur inhabitant)))) ((pointf_get_y ((Znth j cur inhabitant))))))) ) ”
  &&  “ (fp32_isFinite (pointf_get_y ((pointf_mk ((pointf_get_x ((Znth j cur inhabitant)))) ((pointf_get_y ((Znth j cur inhabitant))))))) ) ”
).

Definition partition_xy_points_partial_solve_wit_5_pure_split_goal_1 :=
forall (l: (@list PointF)) (pts: Z) (n: Z) (low: Z) (high: Z) (cur: (@list PointF)) (i: Z) (j: Z) (pivot_x: fp32) (pivot_y: fp32)  `(Inhabited PointF) (PreH1 : (j <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (high <= INT_MAX)) (PreH4 : (low <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (j >= INT_MIN)) (PreH7 : (i >= INT_MIN)) (PreH8 : (high >= INT_MIN)) (PreH9 : (low >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : (j < high)) (PreH12 : (0 <= n)) (PreH13 : (n <= 50000)) (PreH14 : (0 <= low)) (PreH15 : (low <= high)) (PreH16 : (high < n)) (PreH17 : ((low - 1 ) <= i)) (PreH18 : (i < j)) (PreH19 : (j <= high)) (PreH20 : (((@Zlength PointF) (cur)) = n)) (PreH21 : (fp32_eq ((Znth high cur inhabitant).(pointf_x) ) pivot_x)) (PreH22 : (fp32_eq ((Znth high cur inhabitant).(pointf_y) ) pivot_y)) (PreH23 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (cur)) )) (PreH24 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (cur)) )) (PreH25 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa cur ) /\ ((@In PointF) pb cur )) /\ ((@In PointF) pc cur )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH26 : (fp32_isFinite (pointf_get_x ((pointf_mk (pivot_x) (pivot_y)))) )) (PreH27 : (fp32_isFinite (pointf_get_y ((pointf_mk (pivot_x) (pivot_y)))) )) (PreH28 : (pointf_xy_partition_scan_inv l cur low high (pointf_mk (pivot_x) (pivot_y)) i j )),
  ((( &( "c" ) )) # Int  |->_)
  **  (PointFArray.full pts n cur )
  **  ((( &( "ay" ) )) # Float  |-> (pointf_get_y ((Znth j cur inhabitant))))
  **  ((( &( "ax" ) )) # Float  |-> (pointf_get_x ((Znth j cur inhabitant))))
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "pivot_x" ) )) # Float  |-> pivot_x)
  **  ((( &( "pivot_y" ) )) # Float  |-> pivot_y)
|--
  “ (fp32_isFinite (pointf_get_x ((pointf_mk ((pointf_get_x ((Znth j cur inhabitant)))) ((pointf_get_y ((Znth j cur inhabitant))))))) ) ”
.

Definition partition_xy_points_partial_solve_wit_5_pure_split_goal_2 :=
forall (l: (@list PointF)) (pts: Z) (n: Z) (low: Z) (high: Z) (cur: (@list PointF)) (i: Z) (j: Z) (pivot_x: fp32) (pivot_y: fp32)  `(Inhabited PointF) (PreH1 : (j <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (high <= INT_MAX)) (PreH4 : (low <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (j >= INT_MIN)) (PreH7 : (i >= INT_MIN)) (PreH8 : (high >= INT_MIN)) (PreH9 : (low >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : (j < high)) (PreH12 : (0 <= n)) (PreH13 : (n <= 50000)) (PreH14 : (0 <= low)) (PreH15 : (low <= high)) (PreH16 : (high < n)) (PreH17 : ((low - 1 ) <= i)) (PreH18 : (i < j)) (PreH19 : (j <= high)) (PreH20 : (((@Zlength PointF) (cur)) = n)) (PreH21 : (fp32_eq ((Znth high cur inhabitant).(pointf_x) ) pivot_x)) (PreH22 : (fp32_eq ((Znth high cur inhabitant).(pointf_y) ) pivot_y)) (PreH23 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (cur)) )) (PreH24 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (cur)) )) (PreH25 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa cur ) /\ ((@In PointF) pb cur )) /\ ((@In PointF) pc cur )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH26 : (fp32_isFinite (pointf_get_x ((pointf_mk (pivot_x) (pivot_y)))) )) (PreH27 : (fp32_isFinite (pointf_get_y ((pointf_mk (pivot_x) (pivot_y)))) )) (PreH28 : (pointf_xy_partition_scan_inv l cur low high (pointf_mk (pivot_x) (pivot_y)) i j )),
  ((( &( "c" ) )) # Int  |->_)
  **  (PointFArray.full pts n cur )
  **  ((( &( "ay" ) )) # Float  |-> (pointf_get_y ((Znth j cur inhabitant))))
  **  ((( &( "ax" ) )) # Float  |-> (pointf_get_x ((Znth j cur inhabitant))))
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "pivot_x" ) )) # Float  |-> pivot_x)
  **  ((( &( "pivot_y" ) )) # Float  |-> pivot_y)
|--
  “ (fp32_isFinite (pointf_get_y ((pointf_mk ((pointf_get_x ((Znth j cur inhabitant)))) ((pointf_get_y ((Znth j cur inhabitant))))))) ) ”
.

Definition partition_xy_points_partial_solve_wit_5_aux :=
forall (l: (@list PointF)) (pts: Z) (n: Z) (low: Z) (high: Z) (cur: (@list PointF)) (i: Z) (j: Z) (pivot_x: fp32) (pivot_y: fp32)  `(Inhabited PointF) (PreH1 : (j < high)) (PreH2 : (0 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= low)) (PreH5 : (low <= high)) (PreH6 : (high < n)) (PreH7 : ((low - 1 ) <= i)) (PreH8 : (i < j)) (PreH9 : (j <= high)) (PreH10 : (((@Zlength PointF) (cur)) = n)) (PreH11 : (fp32_eq ((Znth high cur inhabitant).(pointf_x) ) pivot_x)) (PreH12 : (fp32_eq ((Znth high cur inhabitant).(pointf_y) ) pivot_y)) (PreH13 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (cur)) )) (PreH14 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (cur)) )) (PreH15 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa cur ) /\ ((@In PointF) pb cur )) /\ ((@In PointF) pc cur )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH16 : (fp32_isFinite (pointf_get_x ((pointf_mk (pivot_x) (pivot_y)))) )) (PreH17 : (fp32_isFinite (pointf_get_y ((pointf_mk (pivot_x) (pivot_y)))) )) (PreH18 : (pointf_xy_partition_scan_inv l cur low high (pointf_mk (pivot_x) (pivot_y)) i j )),
  (PointFArray.full pts n cur )
|--
  “ (fp32_isFinite (pointf_get_x ((pointf_mk ((pointf_get_x ((Znth j cur inhabitant)))) ((pointf_get_y ((Znth j cur inhabitant))))))) ) ”
  &&  “ (fp32_isFinite (pointf_get_y ((pointf_mk ((pointf_get_x ((Znth j cur inhabitant)))) ((pointf_get_y ((Znth j cur inhabitant))))))) ) ”
  &&  “ (fp32_isFinite (pointf_get_x ((pointf_mk (pivot_x) (pivot_y)))) ) ”
  &&  “ (fp32_isFinite (pointf_get_y ((pointf_mk (pivot_x) (pivot_y)))) ) ”
  &&  “ (j < high) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= low) ”
  &&  “ (low <= high) ”
  &&  “ (high < n) ”
  &&  “ ((low - 1 ) <= i) ”
  &&  “ (i < j) ”
  &&  “ (j <= high) ”
  &&  “ (((@Zlength PointF) (cur)) = n) ”
  &&  “ (fp32_eq ((Znth high cur inhabitant).(pointf_x) ) pivot_x) ”
  &&  “ (fp32_eq ((Znth high cur inhabitant).(pointf_y) ) pivot_y) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (cur)) ) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (cur)) ) ”
  &&  “ forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa cur ) /\ ((@In PointF) pb cur )) /\ ((@In PointF) pc cur )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) ))) ”
  &&  “ (fp32_isFinite (pointf_get_x ((pointf_mk (pivot_x) (pivot_y)))) ) ”
  &&  “ (fp32_isFinite (pointf_get_y ((pointf_mk (pivot_x) (pivot_y)))) ) ”
  &&  “ (pointf_xy_partition_scan_inv l cur low high (pointf_mk (pivot_x) (pivot_y)) i j ) ”
  &&  (PointFArray.full pts n cur )
.

Definition partition_xy_points_partial_solve_wit_5 := partition_xy_points_partial_solve_wit_5_pure -> partition_xy_points_partial_solve_wit_5_aux.

Definition partition_xy_points_partial_solve_wit_6 :=
forall (l: (@list PointF)) (pts: Z) (n: Z) (low: Z) (high: Z) (cur: (@list PointF)) (i: Z) (j: Z) (pivot_x: fp32) (pivot_y: fp32) (retval: Z)  `(Inhabited PointF) (PreH1 : ((i + 1 ) <> j)) (PreH2 : (retval <= 0)) (PreH3 : (retval = (pointf_cmp_xy ((pointf_mk ((pointf_get_x ((Znth j cur inhabitant)))) ((pointf_get_y ((Znth j cur inhabitant)))))) ((pointf_mk (pivot_x) (pivot_y)))))) (PreH4 : (j < high)) (PreH5 : (0 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (0 <= low)) (PreH8 : (low <= high)) (PreH9 : (high < n)) (PreH10 : ((low - 1 ) <= i)) (PreH11 : (i < j)) (PreH12 : (j <= high)) (PreH13 : (((@Zlength PointF) (cur)) = n)) (PreH14 : (fp32_eq ((Znth high cur inhabitant).(pointf_x) ) pivot_x)) (PreH15 : (fp32_eq ((Znth high cur inhabitant).(pointf_y) ) pivot_y)) (PreH16 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (cur)) )) (PreH17 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (cur)) )) (PreH18 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa cur ) /\ ((@In PointF) pb cur )) /\ ((@In PointF) pc cur )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH19 : (fp32_isFinite (pointf_get_x ((pointf_mk (pivot_x) (pivot_y)))) )) (PreH20 : (fp32_isFinite (pointf_get_y ((pointf_mk (pivot_x) (pivot_y)))) )) (PreH21 : (pointf_xy_partition_scan_inv l cur low high (pointf_mk (pivot_x) (pivot_y)) i j )),
  (PointFArray.full pts n cur )
|--
  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < n) ”
  &&  “ (((@Zlength PointF) (cur)) = n) ”
  &&  “ ((i + 1 ) <> j) ”
  &&  “ (retval <= 0) ”
  &&  “ (retval = (pointf_cmp_xy ((pointf_mk ((pointf_get_x ((Znth j cur inhabitant)))) ((pointf_get_y ((Znth j cur inhabitant)))))) ((pointf_mk (pivot_x) (pivot_y))))) ”
  &&  “ (j < high) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= low) ”
  &&  “ (low <= high) ”
  &&  “ (high < n) ”
  &&  “ ((low - 1 ) <= i) ”
  &&  “ (i < j) ”
  &&  “ (j <= high) ”
  &&  “ (((@Zlength PointF) (cur)) = n) ”
  &&  “ (fp32_eq ((Znth high cur inhabitant).(pointf_x) ) pivot_x) ”
  &&  “ (fp32_eq ((Znth high cur inhabitant).(pointf_y) ) pivot_y) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (cur)) ) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (cur)) ) ”
  &&  “ forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa cur ) /\ ((@In PointF) pb cur )) /\ ((@In PointF) pc cur )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) ))) ”
  &&  “ (fp32_isFinite (pointf_get_x ((pointf_mk (pivot_x) (pivot_y)))) ) ”
  &&  “ (fp32_isFinite (pointf_get_y ((pointf_mk (pivot_x) (pivot_y)))) ) ”
  &&  “ (pointf_xy_partition_scan_inv l cur low high (pointf_mk (pivot_x) (pivot_y)) i j ) ”
  &&  (PointFArray.full pts n cur )
.

Definition partition_xy_points_partial_solve_wit_7 :=
forall (l: (@list PointF)) (pts: Z) (n: Z) (low: Z) (high: Z) (cur: (@list PointF)) (i: Z) (j: Z) (pivot_x: fp32) (pivot_y: fp32)  `(Inhabited PointF) (PreH1 : ((i + 1 ) <> high)) (PreH2 : (j >= high)) (PreH3 : (0 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (0 <= low)) (PreH6 : (low <= high)) (PreH7 : (high < n)) (PreH8 : ((low - 1 ) <= i)) (PreH9 : (i < j)) (PreH10 : (j <= high)) (PreH11 : (((@Zlength PointF) (cur)) = n)) (PreH12 : (fp32_eq ((Znth high cur inhabitant).(pointf_x) ) pivot_x)) (PreH13 : (fp32_eq ((Znth high cur inhabitant).(pointf_y) ) pivot_y)) (PreH14 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (cur)) )) (PreH15 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (cur)) )) (PreH16 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa cur ) /\ ((@In PointF) pb cur )) /\ ((@In PointF) pc cur )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH17 : (fp32_isFinite (pointf_get_x ((pointf_mk (pivot_x) (pivot_y)))) )) (PreH18 : (fp32_isFinite (pointf_get_y ((pointf_mk (pivot_x) (pivot_y)))) )) (PreH19 : (pointf_xy_partition_scan_inv l cur low high (pointf_mk (pivot_x) (pivot_y)) i j )),
  (PointFArray.full pts n cur )
|--
  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) < n) ”
  &&  “ (0 <= high) ”
  &&  “ (high < n) ”
  &&  “ (((@Zlength PointF) (cur)) = n) ”
  &&  “ ((i + 1 ) <> high) ”
  &&  “ (j >= high) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= low) ”
  &&  “ (low <= high) ”
  &&  “ (high < n) ”
  &&  “ ((low - 1 ) <= i) ”
  &&  “ (i < j) ”
  &&  “ (j <= high) ”
  &&  “ (((@Zlength PointF) (cur)) = n) ”
  &&  “ (fp32_eq ((Znth high cur inhabitant).(pointf_x) ) pivot_x) ”
  &&  “ (fp32_eq ((Znth high cur inhabitant).(pointf_y) ) pivot_y) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (cur)) ) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (cur)) ) ”
  &&  “ forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa cur ) /\ ((@In PointF) pb cur )) /\ ((@In PointF) pc cur )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) ))) ”
  &&  “ (fp32_isFinite (pointf_get_x ((pointf_mk (pivot_x) (pivot_y)))) ) ”
  &&  “ (fp32_isFinite (pointf_get_y ((pointf_mk (pivot_x) (pivot_y)))) ) ”
  &&  “ (pointf_xy_partition_scan_inv l cur low high (pointf_mk (pivot_x) (pivot_y)) i j ) ”
  &&  (PointFArray.full pts n cur )
.

(*----- Function quicksort_xy_points -----*)

Definition quicksort_xy_points_safety_wit_1 :=
forall (l: (@list PointF)) (pts: Z) (n: Z) (left: Z) (right: Z) (retval: Z) (out: (@list PointF))  (PreH1 : (retval > left)) (PreH2 : (left <= retval)) (PreH3 : (retval <= right)) (PreH4 : (pointf_permutation l out )) (PreH5 : (pointf_same_outside_range l out left right )) (PreH6 : (pointf_xy_partitioned_at out left right retval )) (PreH7 : (left < right)) (PreH8 : (0 <= n)) (PreH9 : (n <= 50000)) (PreH10 : (0 <= left)) (PreH11 : ((-1) <= right)) (PreH12 : (right < n)) (PreH13 : (((@Zlength PointF) (l)) = n)) (PreH14 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (l)) )) (PreH15 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (l)) )) (PreH16 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa l ) /\ ((@In PointF) pb l )) /\ ((@In PointF) pc l )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))),
  (PointFArray.full pts n out )
  **  ((( &( "p" ) )) # Int  |-> retval)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
|--
  “ ((retval - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (retval - 1 )) ”
.

Definition quicksort_xy_points_safety_wit_2 :=
forall (l: (@list PointF)) (pts: Z) (n: Z) (left: Z) (right: Z) (retval: Z) (out: (@list PointF))  (PreH1 : (retval > left)) (PreH2 : (left <= retval)) (PreH3 : (retval <= right)) (PreH4 : (pointf_permutation l out )) (PreH5 : (pointf_same_outside_range l out left right )) (PreH6 : (pointf_xy_partitioned_at out left right retval )) (PreH7 : (left < right)) (PreH8 : (0 <= n)) (PreH9 : (n <= 50000)) (PreH10 : (0 <= left)) (PreH11 : ((-1) <= right)) (PreH12 : (right < n)) (PreH13 : (((@Zlength PointF) (l)) = n)) (PreH14 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (l)) )) (PreH15 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (l)) )) (PreH16 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa l ) /\ ((@In PointF) pb l )) /\ ((@In PointF) pc l )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))),
  (PointFArray.full pts n out )
  **  ((( &( "p" ) )) # Int  |-> retval)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition quicksort_xy_points_safety_wit_3 :=
forall (l: (@list PointF)) (pts: Z) (n: Z) (left: Z) (right: Z) (retval: Z) (out: (@list PointF))  (PreH1 : (retval >= right)) (PreH2 : (retval <= left)) (PreH3 : (left <= retval)) (PreH4 : (retval <= right)) (PreH5 : (pointf_permutation l out )) (PreH6 : (pointf_same_outside_range l out left right )) (PreH7 : (pointf_xy_partitioned_at out left right retval )) (PreH8 : (left < right)) (PreH9 : (0 <= n)) (PreH10 : (n <= 50000)) (PreH11 : (0 <= left)) (PreH12 : ((-1) <= right)) (PreH13 : (right < n)) (PreH14 : (((@Zlength PointF) (l)) = n)) (PreH15 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (l)) )) (PreH16 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (l)) )) (PreH17 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa l ) /\ ((@In PointF) pb l )) /\ ((@In PointF) pc l )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))),
  (PointFArray.full pts n out )
  **  ((( &( "p" ) )) # Int  |-> retval)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
|--
  “ False ”
.

Definition quicksort_xy_points_safety_wit_4 :=
forall (l: (@list PointF)) (pts: Z) (n: Z) (left: Z) (right: Z) (retval: Z) (out: (@list PointF)) (out_2: (@list PointF))  (PreH1 : (retval < right)) (PreH2 : (pointf_permutation out out_2 )) (PreH3 : (pointf_same_outside_range out out_2 left (retval - 1 ) )) (PreH4 : (pointf_xy_sorted_range out_2 left (retval - 1 ) )) (PreH5 : (retval > left)) (PreH6 : (left <= retval)) (PreH7 : (retval <= right)) (PreH8 : (pointf_permutation l out )) (PreH9 : (pointf_same_outside_range l out left right )) (PreH10 : (pointf_xy_partitioned_at out left right retval )) (PreH11 : (left < right)) (PreH12 : (0 <= n)) (PreH13 : (n <= 50000)) (PreH14 : (0 <= left)) (PreH15 : ((-1) <= right)) (PreH16 : (right < n)) (PreH17 : (((@Zlength PointF) (l)) = n)) (PreH18 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (l)) )) (PreH19 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (l)) )) (PreH20 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa l ) /\ ((@In PointF) pb l )) /\ ((@In PointF) pc l )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))),
  (PointFArray.full pts n out_2 )
  **  ((( &( "p" ) )) # Int  |-> retval)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
|--
  “ ((retval + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (retval + 1 )) ”
.

Definition quicksort_xy_points_safety_wit_5 :=
forall (l: (@list PointF)) (pts: Z) (n: Z) (left: Z) (right: Z) (retval: Z) (out: (@list PointF)) (out_2: (@list PointF))  (PreH1 : (retval < right)) (PreH2 : (pointf_permutation out out_2 )) (PreH3 : (pointf_same_outside_range out out_2 left (retval - 1 ) )) (PreH4 : (pointf_xy_sorted_range out_2 left (retval - 1 ) )) (PreH5 : (retval > left)) (PreH6 : (left <= retval)) (PreH7 : (retval <= right)) (PreH8 : (pointf_permutation l out )) (PreH9 : (pointf_same_outside_range l out left right )) (PreH10 : (pointf_xy_partitioned_at out left right retval )) (PreH11 : (left < right)) (PreH12 : (0 <= n)) (PreH13 : (n <= 50000)) (PreH14 : (0 <= left)) (PreH15 : ((-1) <= right)) (PreH16 : (right < n)) (PreH17 : (((@Zlength PointF) (l)) = n)) (PreH18 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (l)) )) (PreH19 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (l)) )) (PreH20 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa l ) /\ ((@In PointF) pb l )) /\ ((@In PointF) pc l )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))),
  (PointFArray.full pts n out_2 )
  **  ((( &( "p" ) )) # Int  |-> retval)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition quicksort_xy_points_safety_wit_6 :=
forall (l: (@list PointF)) (pts: Z) (n: Z) (left: Z) (right: Z) (retval: Z) (out: (@list PointF))  (PreH1 : (retval < right)) (PreH2 : (retval <= left)) (PreH3 : (left <= retval)) (PreH4 : (retval <= right)) (PreH5 : (pointf_permutation l out )) (PreH6 : (pointf_same_outside_range l out left right )) (PreH7 : (pointf_xy_partitioned_at out left right retval )) (PreH8 : (left < right)) (PreH9 : (0 <= n)) (PreH10 : (n <= 50000)) (PreH11 : (0 <= left)) (PreH12 : ((-1) <= right)) (PreH13 : (right < n)) (PreH14 : (((@Zlength PointF) (l)) = n)) (PreH15 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (l)) )) (PreH16 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (l)) )) (PreH17 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa l ) /\ ((@In PointF) pb l )) /\ ((@In PointF) pc l )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))),
  (PointFArray.full pts n out )
  **  ((( &( "p" ) )) # Int  |-> retval)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
|--
  “ ((retval + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (retval + 1 )) ”
.

Definition quicksort_xy_points_safety_wit_7 :=
forall (l: (@list PointF)) (pts: Z) (n: Z) (left: Z) (right: Z) (retval: Z) (out: (@list PointF))  (PreH1 : (retval < right)) (PreH2 : (retval <= left)) (PreH3 : (left <= retval)) (PreH4 : (retval <= right)) (PreH5 : (pointf_permutation l out )) (PreH6 : (pointf_same_outside_range l out left right )) (PreH7 : (pointf_xy_partitioned_at out left right retval )) (PreH8 : (left < right)) (PreH9 : (0 <= n)) (PreH10 : (n <= 50000)) (PreH11 : (0 <= left)) (PreH12 : ((-1) <= right)) (PreH13 : (right < n)) (PreH14 : (((@Zlength PointF) (l)) = n)) (PreH15 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (l)) )) (PreH16 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (l)) )) (PreH17 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa l ) /\ ((@In PointF) pb l )) /\ ((@In PointF) pc l )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))),
  (PointFArray.full pts n out )
  **  ((( &( "p" ) )) # Int  |-> retval)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition quicksort_xy_points_return_wit_1 :=
(
forall (l: (@list PointF)) (pts: Z) (n: Z) (left: Z) (right: Z) (retval: Z) (out: (@list PointF)) (out_2: (@list PointF)) (out_3: (@list PointF))  (PreH1 : (pointf_permutation out_2 out_3 )) (PreH2 : (pointf_same_outside_range out_2 out_3 (retval + 1 ) right )) (PreH3 : (pointf_xy_sorted_range out_3 (retval + 1 ) right )) (PreH4 : (retval < right)) (PreH5 : (pointf_permutation out out_2 )) (PreH6 : (pointf_same_outside_range out out_2 left (retval - 1 ) )) (PreH7 : (pointf_xy_sorted_range out_2 left (retval - 1 ) )) (PreH8 : (retval > left)) (PreH9 : (left <= retval)) (PreH10 : (retval <= right)) (PreH11 : (pointf_permutation l out )) (PreH12 : (pointf_same_outside_range l out left right )) (PreH13 : (pointf_xy_partitioned_at out left right retval )) (PreH14 : (left < right)) (PreH15 : (0 <= n)) (PreH16 : (n <= 50000)) (PreH17 : (0 <= left)) (PreH18 : ((-1) <= right)) (PreH19 : (right < n)) (PreH20 : (((@Zlength PointF) (l)) = n)) (PreH21 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (l)) )) (PreH22 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (l)) )) (PreH23 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa l ) /\ ((@In PointF) pb l )) /\ ((@In PointF) pc l )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))),
  (PointFArray.full pts n out_3 )
|--
  EX (out_4: (@list PointF)) ,
  “ (pointf_permutation l out_4 ) ”
  &&  “ (pointf_same_outside_range l out_4 left right ) ”
  &&  “ (pointf_xy_sorted_range out_4 left right ) ”
  &&  (PointFArray.full pts n out_4 )
) \/
(
forall (l: (@list PointF)) (n: Z) (left: Z) (right: Z) (retval: Z) (out: (@list PointF)) (out_2: (@list PointF)) (out_3: (@list PointF))  (PreH1 : (pointf_permutation out_2 out_3 )) (PreH2 : (pointf_same_outside_range out_2 out_3 (retval + 1 ) right )) (PreH3 : (pointf_xy_sorted_range out_3 (retval + 1 ) right )) (PreH4 : (retval < right)) (PreH5 : (pointf_permutation out out_2 )) (PreH6 : (pointf_same_outside_range out out_2 left (retval - 1 ) )) (PreH7 : (pointf_xy_sorted_range out_2 left (retval - 1 ) )) (PreH8 : (retval > left)) (PreH9 : (left <= retval)) (PreH10 : (retval <= right)) (PreH11 : (pointf_permutation l out )) (PreH12 : (pointf_same_outside_range l out left right )) (PreH13 : (pointf_xy_partitioned_at out left right retval )) (PreH14 : (left < right)) (PreH15 : (0 <= n)) (PreH16 : (n <= 50000)) (PreH17 : (0 <= left)) (PreH18 : ((-1) <= right)) (PreH19 : (right < n)) (PreH20 : (((@Zlength PointF) (l)) = n)) (PreH21 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (l)) )) (PreH22 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (l)) )) (PreH23 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa l ) /\ ((@In PointF) pb l )) /\ ((@In PointF) pc l )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))),
  TT && emp 
|--
  “ (pointf_xy_sorted_range out_3 left right ) ”
  &&  “ (pointf_same_outside_range l out_3 left right ) ”
  &&  “ (pointf_permutation l out_3 ) ”
  &&  emp
).

Definition quicksort_xy_points_return_wit_1_split_goal_1 :=
forall (l: (@list PointF)) (n: Z) (left: Z) (right: Z) (retval: Z) (out: (@list PointF)) (out_2: (@list PointF)) (out_3: (@list PointF))  (PreH1 : (pointf_permutation out_2 out_3 )) (PreH2 : (pointf_same_outside_range out_2 out_3 (retval + 1 ) right )) (PreH3 : (pointf_xy_sorted_range out_3 (retval + 1 ) right )) (PreH4 : (retval < right)) (PreH5 : (pointf_permutation out out_2 )) (PreH6 : (pointf_same_outside_range out out_2 left (retval - 1 ) )) (PreH7 : (pointf_xy_sorted_range out_2 left (retval - 1 ) )) (PreH8 : (retval > left)) (PreH9 : (left <= retval)) (PreH10 : (retval <= right)) (PreH11 : (pointf_permutation l out )) (PreH12 : (pointf_same_outside_range l out left right )) (PreH13 : (pointf_xy_partitioned_at out left right retval )) (PreH14 : (left < right)) (PreH15 : (0 <= n)) (PreH16 : (n <= 50000)) (PreH17 : (0 <= left)) (PreH18 : ((-1) <= right)) (PreH19 : (right < n)) (PreH20 : (((@Zlength PointF) (l)) = n)) (PreH21 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (l)) )) (PreH22 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (l)) )) (PreH23 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa l ) /\ ((@In PointF) pb l )) /\ ((@In PointF) pc l )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))),
  (pointf_xy_sorted_range out_3 left right )
.

Definition quicksort_xy_points_return_wit_1_split_goal_2 :=
forall (l: (@list PointF)) (n: Z) (left: Z) (right: Z) (retval: Z) (out: (@list PointF)) (out_2: (@list PointF)) (out_3: (@list PointF))  (PreH1 : (pointf_permutation out_2 out_3 )) (PreH2 : (pointf_same_outside_range out_2 out_3 (retval + 1 ) right )) (PreH3 : (pointf_xy_sorted_range out_3 (retval + 1 ) right )) (PreH4 : (retval < right)) (PreH5 : (pointf_permutation out out_2 )) (PreH6 : (pointf_same_outside_range out out_2 left (retval - 1 ) )) (PreH7 : (pointf_xy_sorted_range out_2 left (retval - 1 ) )) (PreH8 : (retval > left)) (PreH9 : (left <= retval)) (PreH10 : (retval <= right)) (PreH11 : (pointf_permutation l out )) (PreH12 : (pointf_same_outside_range l out left right )) (PreH13 : (pointf_xy_partitioned_at out left right retval )) (PreH14 : (left < right)) (PreH15 : (0 <= n)) (PreH16 : (n <= 50000)) (PreH17 : (0 <= left)) (PreH18 : ((-1) <= right)) (PreH19 : (right < n)) (PreH20 : (((@Zlength PointF) (l)) = n)) (PreH21 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (l)) )) (PreH22 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (l)) )) (PreH23 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa l ) /\ ((@In PointF) pb l )) /\ ((@In PointF) pc l )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))),
  (pointf_same_outside_range l out_3 left right )
.

Definition quicksort_xy_points_return_wit_1_split_goal_3 :=
forall (l: (@list PointF)) (n: Z) (left: Z) (right: Z) (retval: Z) (out: (@list PointF)) (out_2: (@list PointF)) (out_3: (@list PointF))  (PreH1 : (pointf_permutation out_2 out_3 )) (PreH2 : (pointf_same_outside_range out_2 out_3 (retval + 1 ) right )) (PreH3 : (pointf_xy_sorted_range out_3 (retval + 1 ) right )) (PreH4 : (retval < right)) (PreH5 : (pointf_permutation out out_2 )) (PreH6 : (pointf_same_outside_range out out_2 left (retval - 1 ) )) (PreH7 : (pointf_xy_sorted_range out_2 left (retval - 1 ) )) (PreH8 : (retval > left)) (PreH9 : (left <= retval)) (PreH10 : (retval <= right)) (PreH11 : (pointf_permutation l out )) (PreH12 : (pointf_same_outside_range l out left right )) (PreH13 : (pointf_xy_partitioned_at out left right retval )) (PreH14 : (left < right)) (PreH15 : (0 <= n)) (PreH16 : (n <= 50000)) (PreH17 : (0 <= left)) (PreH18 : ((-1) <= right)) (PreH19 : (right < n)) (PreH20 : (((@Zlength PointF) (l)) = n)) (PreH21 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (l)) )) (PreH22 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (l)) )) (PreH23 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa l ) /\ ((@In PointF) pb l )) /\ ((@In PointF) pc l )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))),
  (pointf_permutation l out_3 )
.

Definition quicksort_xy_points_return_wit_2 :=
(
forall (l: (@list PointF)) (pts: Z) (n: Z) (left: Z) (right: Z) (retval: Z) (out: (@list PointF)) (out_2: (@list PointF))  (PreH1 : (pointf_permutation out out_2 )) (PreH2 : (pointf_same_outside_range out out_2 (retval + 1 ) right )) (PreH3 : (pointf_xy_sorted_range out_2 (retval + 1 ) right )) (PreH4 : (retval < right)) (PreH5 : (retval <= left)) (PreH6 : (left <= retval)) (PreH7 : (retval <= right)) (PreH8 : (pointf_permutation l out )) (PreH9 : (pointf_same_outside_range l out left right )) (PreH10 : (pointf_xy_partitioned_at out left right retval )) (PreH11 : (left < right)) (PreH12 : (0 <= n)) (PreH13 : (n <= 50000)) (PreH14 : (0 <= left)) (PreH15 : ((-1) <= right)) (PreH16 : (right < n)) (PreH17 : (((@Zlength PointF) (l)) = n)) (PreH18 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (l)) )) (PreH19 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (l)) )) (PreH20 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa l ) /\ ((@In PointF) pb l )) /\ ((@In PointF) pc l )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))),
  (PointFArray.full pts n out_2 )
|--
  EX (out_3: (@list PointF)) ,
  “ (pointf_permutation l out_3 ) ”
  &&  “ (pointf_same_outside_range l out_3 left right ) ”
  &&  “ (pointf_xy_sorted_range out_3 left right ) ”
  &&  (PointFArray.full pts n out_3 )
) \/
(
forall (l: (@list PointF)) (n: Z) (left: Z) (right: Z) (retval: Z) (out: (@list PointF)) (out_2: (@list PointF))  (PreH1 : (pointf_permutation out out_2 )) (PreH2 : (pointf_same_outside_range out out_2 (retval + 1 ) right )) (PreH3 : (pointf_xy_sorted_range out_2 (retval + 1 ) right )) (PreH4 : (retval < right)) (PreH5 : (retval <= left)) (PreH6 : (left <= retval)) (PreH7 : (retval <= right)) (PreH8 : (pointf_permutation l out )) (PreH9 : (pointf_same_outside_range l out left right )) (PreH10 : (pointf_xy_partitioned_at out left right retval )) (PreH11 : (left < right)) (PreH12 : (0 <= n)) (PreH13 : (n <= 50000)) (PreH14 : (0 <= left)) (PreH15 : ((-1) <= right)) (PreH16 : (right < n)) (PreH17 : (((@Zlength PointF) (l)) = n)) (PreH18 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (l)) )) (PreH19 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (l)) )) (PreH20 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa l ) /\ ((@In PointF) pb l )) /\ ((@In PointF) pc l )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))),
  TT && emp 
|--
  “ (pointf_xy_sorted_range out_2 left right ) ”
  &&  “ (pointf_same_outside_range l out_2 left right ) ”
  &&  “ (pointf_permutation l out_2 ) ”
  &&  emp
).

Definition quicksort_xy_points_return_wit_2_split_goal_1 :=
forall (l: (@list PointF)) (n: Z) (left: Z) (right: Z) (retval: Z) (out: (@list PointF)) (out_2: (@list PointF))  (PreH1 : (pointf_permutation out out_2 )) (PreH2 : (pointf_same_outside_range out out_2 (retval + 1 ) right )) (PreH3 : (pointf_xy_sorted_range out_2 (retval + 1 ) right )) (PreH4 : (retval < right)) (PreH5 : (retval <= left)) (PreH6 : (left <= retval)) (PreH7 : (retval <= right)) (PreH8 : (pointf_permutation l out )) (PreH9 : (pointf_same_outside_range l out left right )) (PreH10 : (pointf_xy_partitioned_at out left right retval )) (PreH11 : (left < right)) (PreH12 : (0 <= n)) (PreH13 : (n <= 50000)) (PreH14 : (0 <= left)) (PreH15 : ((-1) <= right)) (PreH16 : (right < n)) (PreH17 : (((@Zlength PointF) (l)) = n)) (PreH18 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (l)) )) (PreH19 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (l)) )) (PreH20 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa l ) /\ ((@In PointF) pb l )) /\ ((@In PointF) pc l )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))),
  (pointf_xy_sorted_range out_2 left right )
.

Definition quicksort_xy_points_return_wit_2_split_goal_2 :=
forall (l: (@list PointF)) (n: Z) (left: Z) (right: Z) (retval: Z) (out: (@list PointF)) (out_2: (@list PointF))  (PreH1 : (pointf_permutation out out_2 )) (PreH2 : (pointf_same_outside_range out out_2 (retval + 1 ) right )) (PreH3 : (pointf_xy_sorted_range out_2 (retval + 1 ) right )) (PreH4 : (retval < right)) (PreH5 : (retval <= left)) (PreH6 : (left <= retval)) (PreH7 : (retval <= right)) (PreH8 : (pointf_permutation l out )) (PreH9 : (pointf_same_outside_range l out left right )) (PreH10 : (pointf_xy_partitioned_at out left right retval )) (PreH11 : (left < right)) (PreH12 : (0 <= n)) (PreH13 : (n <= 50000)) (PreH14 : (0 <= left)) (PreH15 : ((-1) <= right)) (PreH16 : (right < n)) (PreH17 : (((@Zlength PointF) (l)) = n)) (PreH18 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (l)) )) (PreH19 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (l)) )) (PreH20 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa l ) /\ ((@In PointF) pb l )) /\ ((@In PointF) pc l )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))),
  (pointf_same_outside_range l out_2 left right )
.

Definition quicksort_xy_points_return_wit_2_split_goal_3 :=
forall (l: (@list PointF)) (n: Z) (left: Z) (right: Z) (retval: Z) (out: (@list PointF)) (out_2: (@list PointF))  (PreH1 : (pointf_permutation out out_2 )) (PreH2 : (pointf_same_outside_range out out_2 (retval + 1 ) right )) (PreH3 : (pointf_xy_sorted_range out_2 (retval + 1 ) right )) (PreH4 : (retval < right)) (PreH5 : (retval <= left)) (PreH6 : (left <= retval)) (PreH7 : (retval <= right)) (PreH8 : (pointf_permutation l out )) (PreH9 : (pointf_same_outside_range l out left right )) (PreH10 : (pointf_xy_partitioned_at out left right retval )) (PreH11 : (left < right)) (PreH12 : (0 <= n)) (PreH13 : (n <= 50000)) (PreH14 : (0 <= left)) (PreH15 : ((-1) <= right)) (PreH16 : (right < n)) (PreH17 : (((@Zlength PointF) (l)) = n)) (PreH18 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (l)) )) (PreH19 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (l)) )) (PreH20 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa l ) /\ ((@In PointF) pb l )) /\ ((@In PointF) pc l )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))),
  (pointf_permutation l out_2 )
.

Definition quicksort_xy_points_return_wit_3 :=
(
forall (l: (@list PointF)) (pts: Z) (n: Z) (left: Z) (right: Z) (retval: Z) (out: (@list PointF)) (out_2: (@list PointF))  (PreH1 : (retval >= right)) (PreH2 : (pointf_permutation out out_2 )) (PreH3 : (pointf_same_outside_range out out_2 left (retval - 1 ) )) (PreH4 : (pointf_xy_sorted_range out_2 left (retval - 1 ) )) (PreH5 : (retval > left)) (PreH6 : (left <= retval)) (PreH7 : (retval <= right)) (PreH8 : (pointf_permutation l out )) (PreH9 : (pointf_same_outside_range l out left right )) (PreH10 : (pointf_xy_partitioned_at out left right retval )) (PreH11 : (left < right)) (PreH12 : (0 <= n)) (PreH13 : (n <= 50000)) (PreH14 : (0 <= left)) (PreH15 : ((-1) <= right)) (PreH16 : (right < n)) (PreH17 : (((@Zlength PointF) (l)) = n)) (PreH18 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (l)) )) (PreH19 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (l)) )) (PreH20 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa l ) /\ ((@In PointF) pb l )) /\ ((@In PointF) pc l )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))),
  (PointFArray.full pts n out_2 )
|--
  EX (out_3: (@list PointF)) ,
  “ (pointf_permutation l out_3 ) ”
  &&  “ (pointf_same_outside_range l out_3 left right ) ”
  &&  “ (pointf_xy_sorted_range out_3 left right ) ”
  &&  (PointFArray.full pts n out_3 )
) \/
(
forall (l: (@list PointF)) (n: Z) (left: Z) (right: Z) (retval: Z) (out: (@list PointF)) (out_2: (@list PointF))  (PreH1 : (retval >= right)) (PreH2 : (pointf_permutation out out_2 )) (PreH3 : (pointf_same_outside_range out out_2 left (retval - 1 ) )) (PreH4 : (pointf_xy_sorted_range out_2 left (retval - 1 ) )) (PreH5 : (retval > left)) (PreH6 : (left <= retval)) (PreH7 : (retval <= right)) (PreH8 : (pointf_permutation l out )) (PreH9 : (pointf_same_outside_range l out left right )) (PreH10 : (pointf_xy_partitioned_at out left right retval )) (PreH11 : (left < right)) (PreH12 : (0 <= n)) (PreH13 : (n <= 50000)) (PreH14 : (0 <= left)) (PreH15 : ((-1) <= right)) (PreH16 : (right < n)) (PreH17 : (((@Zlength PointF) (l)) = n)) (PreH18 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (l)) )) (PreH19 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (l)) )) (PreH20 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa l ) /\ ((@In PointF) pb l )) /\ ((@In PointF) pc l )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))),
  TT && emp 
|--
  “ (pointf_xy_sorted_range out_2 left right ) ”
  &&  “ (pointf_same_outside_range l out_2 left right ) ”
  &&  “ (pointf_permutation l out_2 ) ”
  &&  emp
).

Definition quicksort_xy_points_return_wit_3_split_goal_1 :=
forall (l: (@list PointF)) (n: Z) (left: Z) (right: Z) (retval: Z) (out: (@list PointF)) (out_2: (@list PointF))  (PreH1 : (retval >= right)) (PreH2 : (pointf_permutation out out_2 )) (PreH3 : (pointf_same_outside_range out out_2 left (retval - 1 ) )) (PreH4 : (pointf_xy_sorted_range out_2 left (retval - 1 ) )) (PreH5 : (retval > left)) (PreH6 : (left <= retval)) (PreH7 : (retval <= right)) (PreH8 : (pointf_permutation l out )) (PreH9 : (pointf_same_outside_range l out left right )) (PreH10 : (pointf_xy_partitioned_at out left right retval )) (PreH11 : (left < right)) (PreH12 : (0 <= n)) (PreH13 : (n <= 50000)) (PreH14 : (0 <= left)) (PreH15 : ((-1) <= right)) (PreH16 : (right < n)) (PreH17 : (((@Zlength PointF) (l)) = n)) (PreH18 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (l)) )) (PreH19 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (l)) )) (PreH20 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa l ) /\ ((@In PointF) pb l )) /\ ((@In PointF) pc l )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))),
  (pointf_xy_sorted_range out_2 left right )
.

Definition quicksort_xy_points_return_wit_3_split_goal_2 :=
forall (l: (@list PointF)) (n: Z) (left: Z) (right: Z) (retval: Z) (out: (@list PointF)) (out_2: (@list PointF))  (PreH1 : (retval >= right)) (PreH2 : (pointf_permutation out out_2 )) (PreH3 : (pointf_same_outside_range out out_2 left (retval - 1 ) )) (PreH4 : (pointf_xy_sorted_range out_2 left (retval - 1 ) )) (PreH5 : (retval > left)) (PreH6 : (left <= retval)) (PreH7 : (retval <= right)) (PreH8 : (pointf_permutation l out )) (PreH9 : (pointf_same_outside_range l out left right )) (PreH10 : (pointf_xy_partitioned_at out left right retval )) (PreH11 : (left < right)) (PreH12 : (0 <= n)) (PreH13 : (n <= 50000)) (PreH14 : (0 <= left)) (PreH15 : ((-1) <= right)) (PreH16 : (right < n)) (PreH17 : (((@Zlength PointF) (l)) = n)) (PreH18 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (l)) )) (PreH19 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (l)) )) (PreH20 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa l ) /\ ((@In PointF) pb l )) /\ ((@In PointF) pc l )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))),
  (pointf_same_outside_range l out_2 left right )
.

Definition quicksort_xy_points_return_wit_3_split_goal_3 :=
forall (l: (@list PointF)) (n: Z) (left: Z) (right: Z) (retval: Z) (out: (@list PointF)) (out_2: (@list PointF))  (PreH1 : (retval >= right)) (PreH2 : (pointf_permutation out out_2 )) (PreH3 : (pointf_same_outside_range out out_2 left (retval - 1 ) )) (PreH4 : (pointf_xy_sorted_range out_2 left (retval - 1 ) )) (PreH5 : (retval > left)) (PreH6 : (left <= retval)) (PreH7 : (retval <= right)) (PreH8 : (pointf_permutation l out )) (PreH9 : (pointf_same_outside_range l out left right )) (PreH10 : (pointf_xy_partitioned_at out left right retval )) (PreH11 : (left < right)) (PreH12 : (0 <= n)) (PreH13 : (n <= 50000)) (PreH14 : (0 <= left)) (PreH15 : ((-1) <= right)) (PreH16 : (right < n)) (PreH17 : (((@Zlength PointF) (l)) = n)) (PreH18 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (l)) )) (PreH19 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (l)) )) (PreH20 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa l ) /\ ((@In PointF) pb l )) /\ ((@In PointF) pc l )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))),
  (pointf_permutation l out_2 )
.

Definition quicksort_xy_points_return_wit_4 :=
(
forall (l: (@list PointF)) (pts: Z) (n: Z) (left: Z) (right: Z)  (PreH1 : (left >= right)) (PreH2 : (0 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= left)) (PreH5 : ((-1) <= right)) (PreH6 : (right < n)) (PreH7 : (((@Zlength PointF) (l)) = n)) (PreH8 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (l)) )) (PreH9 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (l)) )) (PreH10 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa l ) /\ ((@In PointF) pb l )) /\ ((@In PointF) pc l )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))),
  (PointFArray.full pts n l )
|--
  EX (out: (@list PointF)) ,
  “ (pointf_permutation l out ) ”
  &&  “ (pointf_same_outside_range l out left right ) ”
  &&  “ (pointf_xy_sorted_range out left right ) ”
  &&  (PointFArray.full pts n out )
) \/
(
forall (l: (@list PointF)) (n: Z) (left: Z) (right: Z)  (PreH1 : (left >= right)) (PreH2 : (0 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= left)) (PreH5 : ((-1) <= right)) (PreH6 : (right < n)) (PreH7 : (((@Zlength PointF) (l)) = n)) (PreH8 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (l)) )) (PreH9 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (l)) )) (PreH10 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa l ) /\ ((@In PointF) pb l )) /\ ((@In PointF) pc l )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))),
  TT && emp 
|--
  “ (pointf_xy_sorted_range l left right ) ”
  &&  “ (pointf_same_outside_range l l left right ) ”
  &&  “ (pointf_permutation l l ) ”
  &&  emp
).

Definition quicksort_xy_points_return_wit_4_split_goal_1 :=
forall (l: (@list PointF)) (n: Z) (left: Z) (right: Z)  (PreH1 : (left >= right)) (PreH2 : (0 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= left)) (PreH5 : ((-1) <= right)) (PreH6 : (right < n)) (PreH7 : (((@Zlength PointF) (l)) = n)) (PreH8 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (l)) )) (PreH9 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (l)) )) (PreH10 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa l ) /\ ((@In PointF) pb l )) /\ ((@In PointF) pc l )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))),
  (pointf_xy_sorted_range l left right )
.

Definition quicksort_xy_points_return_wit_4_split_goal_2 :=
forall (l: (@list PointF)) (n: Z) (left: Z) (right: Z)  (PreH1 : (left >= right)) (PreH2 : (0 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= left)) (PreH5 : ((-1) <= right)) (PreH6 : (right < n)) (PreH7 : (((@Zlength PointF) (l)) = n)) (PreH8 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (l)) )) (PreH9 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (l)) )) (PreH10 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa l ) /\ ((@In PointF) pb l )) /\ ((@In PointF) pc l )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))),
  (pointf_same_outside_range l l left right )
.

Definition quicksort_xy_points_return_wit_4_split_goal_3 :=
forall (l: (@list PointF)) (n: Z) (left: Z) (right: Z)  (PreH1 : (left >= right)) (PreH2 : (0 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= left)) (PreH5 : ((-1) <= right)) (PreH6 : (right < n)) (PreH7 : (((@Zlength PointF) (l)) = n)) (PreH8 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (l)) )) (PreH9 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (l)) )) (PreH10 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa l ) /\ ((@In PointF) pb l )) /\ ((@In PointF) pc l )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))),
  (pointf_permutation l l )
.

Definition quicksort_xy_points_partial_solve_wit_1 :=
forall (l: (@list PointF)) (pts: Z) (n: Z) (left: Z) (right: Z)  (PreH1 : (left < right)) (PreH2 : (0 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= left)) (PreH5 : ((-1) <= right)) (PreH6 : (right < n)) (PreH7 : (((@Zlength PointF) (l)) = n)) (PreH8 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (l)) )) (PreH9 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (l)) )) (PreH10 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa l ) /\ ((@In PointF) pb l )) /\ ((@In PointF) pc l )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))),
  (PointFArray.full pts n l )
|--
  “ (0 <= left) ”
  &&  “ (left <= right) ”
  &&  “ (right < n) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (((@Zlength PointF) (l)) = n) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (l)) ) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (l)) ) ”
  &&  “ forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa l ) /\ ((@In PointF) pb l )) /\ ((@In PointF) pc l )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) ))) ”
  &&  “ (left < right) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= left) ”
  &&  “ ((-1) <= right) ”
  &&  “ (right < n) ”
  &&  “ (((@Zlength PointF) (l)) = n) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (l)) ) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (l)) ) ”
  &&  “ forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa l ) /\ ((@In PointF) pb l )) /\ ((@In PointF) pc l )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) ))) ”
  &&  (PointFArray.full pts n l )
.

Definition quicksort_xy_points_partial_solve_wit_2_pure :=
(
forall (l: (@list PointF)) (pts: Z) (n: Z) (left: Z) (right: Z) (retval: Z) (out: (@list PointF))  (PreH1 : (retval > left)) (PreH2 : (left <= retval)) (PreH3 : (retval <= right)) (PreH4 : (pointf_permutation l out )) (PreH5 : (pointf_same_outside_range l out left right )) (PreH6 : (pointf_xy_partitioned_at out left right retval )) (PreH7 : (left < right)) (PreH8 : (0 <= n)) (PreH9 : (n <= 50000)) (PreH10 : (0 <= left)) (PreH11 : ((-1) <= right)) (PreH12 : (right < n)) (PreH13 : (((@Zlength PointF) (l)) = n)) (PreH14 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (l)) )) (PreH15 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (l)) )) (PreH16 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa l ) /\ ((@In PointF) pb l )) /\ ((@In PointF) pc l )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))),
  (PointFArray.full pts n out )
  **  ((( &( "p" ) )) # Int  |-> retval)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
|--
  “ forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa out ) /\ ((@In PointF) pb out )) /\ ((@In PointF) pc out )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) ))) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (out)) ) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (out)) ) ”
  &&  “ (((@Zlength PointF) (out)) = n) ”
) \/
(
forall (l: (@list PointF)) (pts: Z) (n: Z) (left: Z) (right: Z) (retval: Z) (out: (@list PointF))  (PreH1 : (right <= INT_MAX)) (PreH2 : (left <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (retval <= INT_MAX)) (PreH5 : (right >= INT_MIN)) (PreH6 : (left >= INT_MIN)) (PreH7 : (n >= INT_MIN)) (PreH8 : (retval >= INT_MIN)) (PreH9 : (retval > left)) (PreH10 : (left <= retval)) (PreH11 : (retval <= right)) (PreH12 : (pointf_permutation l out )) (PreH13 : (pointf_same_outside_range l out left right )) (PreH14 : (pointf_xy_partitioned_at out left right retval )) (PreH15 : (left < right)) (PreH16 : (0 <= n)) (PreH17 : (n <= 50000)) (PreH18 : (0 <= left)) (PreH19 : ((-1) <= right)) (PreH20 : (right < n)) (PreH21 : (((@Zlength PointF) (l)) = n)) (PreH22 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (l)) )) (PreH23 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (l)) )) (PreH24 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa l ) /\ ((@In PointF) pb l )) /\ ((@In PointF) pc l )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))),
  (PointFArray.full pts n out )
  **  ((( &( "p" ) )) # Int  |-> retval)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
|--
  “ (((@Zlength PointF) (out)) = n) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (out)) ) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (out)) ) ”
  &&  “ forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa out ) /\ ((@In PointF) pb out )) /\ ((@In PointF) pc out )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) ))) ”
).

Definition quicksort_xy_points_partial_solve_wit_2_pure_split_goal_1 :=
forall (l: (@list PointF)) (pts: Z) (n: Z) (left: Z) (right: Z) (retval: Z) (out: (@list PointF))  (PreH1 : (right <= INT_MAX)) (PreH2 : (left <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (retval <= INT_MAX)) (PreH5 : (right >= INT_MIN)) (PreH6 : (left >= INT_MIN)) (PreH7 : (n >= INT_MIN)) (PreH8 : (retval >= INT_MIN)) (PreH9 : (retval > left)) (PreH10 : (left <= retval)) (PreH11 : (retval <= right)) (PreH12 : (pointf_permutation l out )) (PreH13 : (pointf_same_outside_range l out left right )) (PreH14 : (pointf_xy_partitioned_at out left right retval )) (PreH15 : (left < right)) (PreH16 : (0 <= n)) (PreH17 : (n <= 50000)) (PreH18 : (0 <= left)) (PreH19 : ((-1) <= right)) (PreH20 : (right < n)) (PreH21 : (((@Zlength PointF) (l)) = n)) (PreH22 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (l)) )) (PreH23 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (l)) )) (PreH24 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa l ) /\ ((@In PointF) pb l )) /\ ((@In PointF) pc l )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))),
  (PointFArray.full pts n out )
  **  ((( &( "p" ) )) # Int  |-> retval)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
|--
  “ (((@Zlength PointF) (out)) = n) ”
.

Definition quicksort_xy_points_partial_solve_wit_2_pure_split_goal_2 :=
forall (l: (@list PointF)) (pts: Z) (n: Z) (left: Z) (right: Z) (retval: Z) (out: (@list PointF))  (PreH1 : (right <= INT_MAX)) (PreH2 : (left <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (retval <= INT_MAX)) (PreH5 : (right >= INT_MIN)) (PreH6 : (left >= INT_MIN)) (PreH7 : (n >= INT_MIN)) (PreH8 : (retval >= INT_MIN)) (PreH9 : (retval > left)) (PreH10 : (left <= retval)) (PreH11 : (retval <= right)) (PreH12 : (pointf_permutation l out )) (PreH13 : (pointf_same_outside_range l out left right )) (PreH14 : (pointf_xy_partitioned_at out left right retval )) (PreH15 : (left < right)) (PreH16 : (0 <= n)) (PreH17 : (n <= 50000)) (PreH18 : (0 <= left)) (PreH19 : ((-1) <= right)) (PreH20 : (right < n)) (PreH21 : (((@Zlength PointF) (l)) = n)) (PreH22 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (l)) )) (PreH23 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (l)) )) (PreH24 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa l ) /\ ((@In PointF) pb l )) /\ ((@In PointF) pc l )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))),
  (PointFArray.full pts n out )
  **  ((( &( "p" ) )) # Int  |-> retval)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
|--
  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (out)) ) ”
.

Definition quicksort_xy_points_partial_solve_wit_2_pure_split_goal_3 :=
forall (l: (@list PointF)) (pts: Z) (n: Z) (left: Z) (right: Z) (retval: Z) (out: (@list PointF))  (PreH1 : (right <= INT_MAX)) (PreH2 : (left <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (retval <= INT_MAX)) (PreH5 : (right >= INT_MIN)) (PreH6 : (left >= INT_MIN)) (PreH7 : (n >= INT_MIN)) (PreH8 : (retval >= INT_MIN)) (PreH9 : (retval > left)) (PreH10 : (left <= retval)) (PreH11 : (retval <= right)) (PreH12 : (pointf_permutation l out )) (PreH13 : (pointf_same_outside_range l out left right )) (PreH14 : (pointf_xy_partitioned_at out left right retval )) (PreH15 : (left < right)) (PreH16 : (0 <= n)) (PreH17 : (n <= 50000)) (PreH18 : (0 <= left)) (PreH19 : ((-1) <= right)) (PreH20 : (right < n)) (PreH21 : (((@Zlength PointF) (l)) = n)) (PreH22 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (l)) )) (PreH23 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (l)) )) (PreH24 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa l ) /\ ((@In PointF) pb l )) /\ ((@In PointF) pc l )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))),
  (PointFArray.full pts n out )
  **  ((( &( "p" ) )) # Int  |-> retval)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
|--
  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (out)) ) ”
.

Definition quicksort_xy_points_partial_solve_wit_2_pure_split_goal_4 :=
forall (l: (@list PointF)) (pts: Z) (n: Z) (left: Z) (right: Z) (retval: Z) (out: (@list PointF))  (PreH1 : (right <= INT_MAX)) (PreH2 : (left <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (retval <= INT_MAX)) (PreH5 : (right >= INT_MIN)) (PreH6 : (left >= INT_MIN)) (PreH7 : (n >= INT_MIN)) (PreH8 : (retval >= INT_MIN)) (PreH9 : (retval > left)) (PreH10 : (left <= retval)) (PreH11 : (retval <= right)) (PreH12 : (pointf_permutation l out )) (PreH13 : (pointf_same_outside_range l out left right )) (PreH14 : (pointf_xy_partitioned_at out left right retval )) (PreH15 : (left < right)) (PreH16 : (0 <= n)) (PreH17 : (n <= 50000)) (PreH18 : (0 <= left)) (PreH19 : ((-1) <= right)) (PreH20 : (right < n)) (PreH21 : (((@Zlength PointF) (l)) = n)) (PreH22 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (l)) )) (PreH23 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (l)) )) (PreH24 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa l ) /\ ((@In PointF) pb l )) /\ ((@In PointF) pc l )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))),
  (PointFArray.full pts n out )
  **  ((( &( "p" ) )) # Int  |-> retval)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
|--
  “ forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa out ) /\ ((@In PointF) pb out )) /\ ((@In PointF) pc out )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) ))) ”
.

Definition quicksort_xy_points_partial_solve_wit_2_aux :=
forall (l: (@list PointF)) (pts: Z) (n: Z) (left: Z) (right: Z) (retval: Z) (out: (@list PointF))  (PreH1 : (retval > left)) (PreH2 : (left <= retval)) (PreH3 : (retval <= right)) (PreH4 : (pointf_permutation l out )) (PreH5 : (pointf_same_outside_range l out left right )) (PreH6 : (pointf_xy_partitioned_at out left right retval )) (PreH7 : (left < right)) (PreH8 : (0 <= n)) (PreH9 : (n <= 50000)) (PreH10 : (0 <= left)) (PreH11 : ((-1) <= right)) (PreH12 : (right < n)) (PreH13 : (((@Zlength PointF) (l)) = n)) (PreH14 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (l)) )) (PreH15 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (l)) )) (PreH16 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa l ) /\ ((@In PointF) pb l )) /\ ((@In PointF) pc l )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))),
  (PointFArray.full pts n out )
|--
  “ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= left) ”
  &&  “ ((-1) <= (retval - 1 )) ”
  &&  “ ((retval - 1 ) < n) ”
  &&  “ (((@Zlength PointF) (out)) = n) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (out)) ) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (out)) ) ”
  &&  “ forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa out ) /\ ((@In PointF) pb out )) /\ ((@In PointF) pc out )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) ))) ”
  &&  “ (retval > left) ”
  &&  “ (left <= retval) ”
  &&  “ (retval <= right) ”
  &&  “ (pointf_permutation l out ) ”
  &&  “ (pointf_same_outside_range l out left right ) ”
  &&  “ (pointf_xy_partitioned_at out left right retval ) ”
  &&  “ (left < right) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= left) ”
  &&  “ ((-1) <= right) ”
  &&  “ (right < n) ”
  &&  “ (((@Zlength PointF) (l)) = n) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (l)) ) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (l)) ) ”
  &&  “ forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa l ) /\ ((@In PointF) pb l )) /\ ((@In PointF) pc l )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) ))) ”
  &&  (PointFArray.full pts n out )
.

Definition quicksort_xy_points_partial_solve_wit_2 := quicksort_xy_points_partial_solve_wit_2_pure -> quicksort_xy_points_partial_solve_wit_2_aux.

Definition quicksort_xy_points_partial_solve_wit_3_pure :=
(
forall (l: (@list PointF)) (pts: Z) (n: Z) (left: Z) (right: Z) (retval: Z) (out: (@list PointF)) (out_2: (@list PointF))  (PreH1 : (retval < right)) (PreH2 : (pointf_permutation out out_2 )) (PreH3 : (pointf_same_outside_range out out_2 left (retval - 1 ) )) (PreH4 : (pointf_xy_sorted_range out_2 left (retval - 1 ) )) (PreH5 : (retval > left)) (PreH6 : (left <= retval)) (PreH7 : (retval <= right)) (PreH8 : (pointf_permutation l out )) (PreH9 : (pointf_same_outside_range l out left right )) (PreH10 : (pointf_xy_partitioned_at out left right retval )) (PreH11 : (left < right)) (PreH12 : (0 <= n)) (PreH13 : (n <= 50000)) (PreH14 : (0 <= left)) (PreH15 : ((-1) <= right)) (PreH16 : (right < n)) (PreH17 : (((@Zlength PointF) (l)) = n)) (PreH18 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (l)) )) (PreH19 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (l)) )) (PreH20 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa l ) /\ ((@In PointF) pb l )) /\ ((@In PointF) pc l )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))),
  (PointFArray.full pts n out_2 )
  **  ((( &( "p" ) )) # Int  |-> retval)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
|--
  “ forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa out_2 ) /\ ((@In PointF) pb out_2 )) /\ ((@In PointF) pc out_2 )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) ))) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (out_2)) ) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (out_2)) ) ”
  &&  “ (((@Zlength PointF) (out_2)) = n) ”
) \/
(
forall (l: (@list PointF)) (pts: Z) (n: Z) (left: Z) (right: Z) (retval: Z) (out: (@list PointF)) (out_2: (@list PointF))  (PreH1 : (right <= INT_MAX)) (PreH2 : (left <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (retval <= INT_MAX)) (PreH5 : (right >= INT_MIN)) (PreH6 : (left >= INT_MIN)) (PreH7 : (n >= INT_MIN)) (PreH8 : (retval >= INT_MIN)) (PreH9 : (retval < right)) (PreH10 : (pointf_permutation out out_2 )) (PreH11 : (pointf_same_outside_range out out_2 left (retval - 1 ) )) (PreH12 : (pointf_xy_sorted_range out_2 left (retval - 1 ) )) (PreH13 : (retval > left)) (PreH14 : (left <= retval)) (PreH15 : (retval <= right)) (PreH16 : (pointf_permutation l out )) (PreH17 : (pointf_same_outside_range l out left right )) (PreH18 : (pointf_xy_partitioned_at out left right retval )) (PreH19 : (left < right)) (PreH20 : (0 <= n)) (PreH21 : (n <= 50000)) (PreH22 : (0 <= left)) (PreH23 : ((-1) <= right)) (PreH24 : (right < n)) (PreH25 : (((@Zlength PointF) (l)) = n)) (PreH26 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (l)) )) (PreH27 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (l)) )) (PreH28 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa l ) /\ ((@In PointF) pb l )) /\ ((@In PointF) pc l )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))),
  (PointFArray.full pts n out_2 )
  **  ((( &( "p" ) )) # Int  |-> retval)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
|--
  “ (((@Zlength PointF) (out_2)) = n) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (out_2)) ) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (out_2)) ) ”
  &&  “ forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa out_2 ) /\ ((@In PointF) pb out_2 )) /\ ((@In PointF) pc out_2 )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) ))) ”
).

Definition quicksort_xy_points_partial_solve_wit_3_pure_split_goal_1 :=
forall (l: (@list PointF)) (pts: Z) (n: Z) (left: Z) (right: Z) (retval: Z) (out: (@list PointF)) (out_2: (@list PointF))  (PreH1 : (right <= INT_MAX)) (PreH2 : (left <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (retval <= INT_MAX)) (PreH5 : (right >= INT_MIN)) (PreH6 : (left >= INT_MIN)) (PreH7 : (n >= INT_MIN)) (PreH8 : (retval >= INT_MIN)) (PreH9 : (retval < right)) (PreH10 : (pointf_permutation out out_2 )) (PreH11 : (pointf_same_outside_range out out_2 left (retval - 1 ) )) (PreH12 : (pointf_xy_sorted_range out_2 left (retval - 1 ) )) (PreH13 : (retval > left)) (PreH14 : (left <= retval)) (PreH15 : (retval <= right)) (PreH16 : (pointf_permutation l out )) (PreH17 : (pointf_same_outside_range l out left right )) (PreH18 : (pointf_xy_partitioned_at out left right retval )) (PreH19 : (left < right)) (PreH20 : (0 <= n)) (PreH21 : (n <= 50000)) (PreH22 : (0 <= left)) (PreH23 : ((-1) <= right)) (PreH24 : (right < n)) (PreH25 : (((@Zlength PointF) (l)) = n)) (PreH26 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (l)) )) (PreH27 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (l)) )) (PreH28 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa l ) /\ ((@In PointF) pb l )) /\ ((@In PointF) pc l )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))),
  (PointFArray.full pts n out_2 )
  **  ((( &( "p" ) )) # Int  |-> retval)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
|--
  “ (((@Zlength PointF) (out_2)) = n) ”
.

Definition quicksort_xy_points_partial_solve_wit_3_pure_split_goal_2 :=
forall (l: (@list PointF)) (pts: Z) (n: Z) (left: Z) (right: Z) (retval: Z) (out: (@list PointF)) (out_2: (@list PointF))  (PreH1 : (right <= INT_MAX)) (PreH2 : (left <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (retval <= INT_MAX)) (PreH5 : (right >= INT_MIN)) (PreH6 : (left >= INT_MIN)) (PreH7 : (n >= INT_MIN)) (PreH8 : (retval >= INT_MIN)) (PreH9 : (retval < right)) (PreH10 : (pointf_permutation out out_2 )) (PreH11 : (pointf_same_outside_range out out_2 left (retval - 1 ) )) (PreH12 : (pointf_xy_sorted_range out_2 left (retval - 1 ) )) (PreH13 : (retval > left)) (PreH14 : (left <= retval)) (PreH15 : (retval <= right)) (PreH16 : (pointf_permutation l out )) (PreH17 : (pointf_same_outside_range l out left right )) (PreH18 : (pointf_xy_partitioned_at out left right retval )) (PreH19 : (left < right)) (PreH20 : (0 <= n)) (PreH21 : (n <= 50000)) (PreH22 : (0 <= left)) (PreH23 : ((-1) <= right)) (PreH24 : (right < n)) (PreH25 : (((@Zlength PointF) (l)) = n)) (PreH26 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (l)) )) (PreH27 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (l)) )) (PreH28 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa l ) /\ ((@In PointF) pb l )) /\ ((@In PointF) pc l )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))),
  (PointFArray.full pts n out_2 )
  **  ((( &( "p" ) )) # Int  |-> retval)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
|--
  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (out_2)) ) ”
.

Definition quicksort_xy_points_partial_solve_wit_3_pure_split_goal_3 :=
forall (l: (@list PointF)) (pts: Z) (n: Z) (left: Z) (right: Z) (retval: Z) (out: (@list PointF)) (out_2: (@list PointF))  (PreH1 : (right <= INT_MAX)) (PreH2 : (left <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (retval <= INT_MAX)) (PreH5 : (right >= INT_MIN)) (PreH6 : (left >= INT_MIN)) (PreH7 : (n >= INT_MIN)) (PreH8 : (retval >= INT_MIN)) (PreH9 : (retval < right)) (PreH10 : (pointf_permutation out out_2 )) (PreH11 : (pointf_same_outside_range out out_2 left (retval - 1 ) )) (PreH12 : (pointf_xy_sorted_range out_2 left (retval - 1 ) )) (PreH13 : (retval > left)) (PreH14 : (left <= retval)) (PreH15 : (retval <= right)) (PreH16 : (pointf_permutation l out )) (PreH17 : (pointf_same_outside_range l out left right )) (PreH18 : (pointf_xy_partitioned_at out left right retval )) (PreH19 : (left < right)) (PreH20 : (0 <= n)) (PreH21 : (n <= 50000)) (PreH22 : (0 <= left)) (PreH23 : ((-1) <= right)) (PreH24 : (right < n)) (PreH25 : (((@Zlength PointF) (l)) = n)) (PreH26 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (l)) )) (PreH27 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (l)) )) (PreH28 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa l ) /\ ((@In PointF) pb l )) /\ ((@In PointF) pc l )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))),
  (PointFArray.full pts n out_2 )
  **  ((( &( "p" ) )) # Int  |-> retval)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
|--
  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (out_2)) ) ”
.

Definition quicksort_xy_points_partial_solve_wit_3_pure_split_goal_4 :=
forall (l: (@list PointF)) (pts: Z) (n: Z) (left: Z) (right: Z) (retval: Z) (out: (@list PointF)) (out_2: (@list PointF))  (PreH1 : (right <= INT_MAX)) (PreH2 : (left <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (retval <= INT_MAX)) (PreH5 : (right >= INT_MIN)) (PreH6 : (left >= INT_MIN)) (PreH7 : (n >= INT_MIN)) (PreH8 : (retval >= INT_MIN)) (PreH9 : (retval < right)) (PreH10 : (pointf_permutation out out_2 )) (PreH11 : (pointf_same_outside_range out out_2 left (retval - 1 ) )) (PreH12 : (pointf_xy_sorted_range out_2 left (retval - 1 ) )) (PreH13 : (retval > left)) (PreH14 : (left <= retval)) (PreH15 : (retval <= right)) (PreH16 : (pointf_permutation l out )) (PreH17 : (pointf_same_outside_range l out left right )) (PreH18 : (pointf_xy_partitioned_at out left right retval )) (PreH19 : (left < right)) (PreH20 : (0 <= n)) (PreH21 : (n <= 50000)) (PreH22 : (0 <= left)) (PreH23 : ((-1) <= right)) (PreH24 : (right < n)) (PreH25 : (((@Zlength PointF) (l)) = n)) (PreH26 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (l)) )) (PreH27 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (l)) )) (PreH28 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa l ) /\ ((@In PointF) pb l )) /\ ((@In PointF) pc l )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))),
  (PointFArray.full pts n out_2 )
  **  ((( &( "p" ) )) # Int  |-> retval)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
|--
  “ forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa out_2 ) /\ ((@In PointF) pb out_2 )) /\ ((@In PointF) pc out_2 )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) ))) ”
.

Definition quicksort_xy_points_partial_solve_wit_3_aux :=
forall (l: (@list PointF)) (pts: Z) (n: Z) (left: Z) (right: Z) (retval: Z) (out: (@list PointF)) (out_2: (@list PointF))  (PreH1 : (retval < right)) (PreH2 : (pointf_permutation out out_2 )) (PreH3 : (pointf_same_outside_range out out_2 left (retval - 1 ) )) (PreH4 : (pointf_xy_sorted_range out_2 left (retval - 1 ) )) (PreH5 : (retval > left)) (PreH6 : (left <= retval)) (PreH7 : (retval <= right)) (PreH8 : (pointf_permutation l out )) (PreH9 : (pointf_same_outside_range l out left right )) (PreH10 : (pointf_xy_partitioned_at out left right retval )) (PreH11 : (left < right)) (PreH12 : (0 <= n)) (PreH13 : (n <= 50000)) (PreH14 : (0 <= left)) (PreH15 : ((-1) <= right)) (PreH16 : (right < n)) (PreH17 : (((@Zlength PointF) (l)) = n)) (PreH18 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (l)) )) (PreH19 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (l)) )) (PreH20 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa l ) /\ ((@In PointF) pb l )) /\ ((@In PointF) pc l )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))),
  (PointFArray.full pts n out_2 )
|--
  “ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= (retval + 1 )) ”
  &&  “ ((-1) <= right) ”
  &&  “ (right < n) ”
  &&  “ (((@Zlength PointF) (out_2)) = n) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (out_2)) ) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (out_2)) ) ”
  &&  “ forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa out_2 ) /\ ((@In PointF) pb out_2 )) /\ ((@In PointF) pc out_2 )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) ))) ”
  &&  “ (retval < right) ”
  &&  “ (pointf_permutation out out_2 ) ”
  &&  “ (pointf_same_outside_range out out_2 left (retval - 1 ) ) ”
  &&  “ (pointf_xy_sorted_range out_2 left (retval - 1 ) ) ”
  &&  “ (retval > left) ”
  &&  “ (left <= retval) ”
  &&  “ (retval <= right) ”
  &&  “ (pointf_permutation l out ) ”
  &&  “ (pointf_same_outside_range l out left right ) ”
  &&  “ (pointf_xy_partitioned_at out left right retval ) ”
  &&  “ (left < right) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= left) ”
  &&  “ ((-1) <= right) ”
  &&  “ (right < n) ”
  &&  “ (((@Zlength PointF) (l)) = n) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (l)) ) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (l)) ) ”
  &&  “ forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa l ) /\ ((@In PointF) pb l )) /\ ((@In PointF) pc l )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) ))) ”
  &&  (PointFArray.full pts n out_2 )
.

Definition quicksort_xy_points_partial_solve_wit_3 := quicksort_xy_points_partial_solve_wit_3_pure -> quicksort_xy_points_partial_solve_wit_3_aux.

Definition quicksort_xy_points_partial_solve_wit_4_pure :=
(
forall (l: (@list PointF)) (pts: Z) (n: Z) (left: Z) (right: Z) (retval: Z) (out: (@list PointF))  (PreH1 : (retval < right)) (PreH2 : (retval <= left)) (PreH3 : (left <= retval)) (PreH4 : (retval <= right)) (PreH5 : (pointf_permutation l out )) (PreH6 : (pointf_same_outside_range l out left right )) (PreH7 : (pointf_xy_partitioned_at out left right retval )) (PreH8 : (left < right)) (PreH9 : (0 <= n)) (PreH10 : (n <= 50000)) (PreH11 : (0 <= left)) (PreH12 : ((-1) <= right)) (PreH13 : (right < n)) (PreH14 : (((@Zlength PointF) (l)) = n)) (PreH15 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (l)) )) (PreH16 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (l)) )) (PreH17 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa l ) /\ ((@In PointF) pb l )) /\ ((@In PointF) pc l )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))),
  (PointFArray.full pts n out )
  **  ((( &( "p" ) )) # Int  |-> retval)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
|--
  “ forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa out ) /\ ((@In PointF) pb out )) /\ ((@In PointF) pc out )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) ))) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (out)) ) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (out)) ) ”
  &&  “ (((@Zlength PointF) (out)) = n) ”
) \/
(
forall (l: (@list PointF)) (pts: Z) (n: Z) (left: Z) (right: Z) (retval: Z) (out: (@list PointF))  (PreH1 : (right <= INT_MAX)) (PreH2 : (left <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (retval <= INT_MAX)) (PreH5 : (right >= INT_MIN)) (PreH6 : (left >= INT_MIN)) (PreH7 : (n >= INT_MIN)) (PreH8 : (retval >= INT_MIN)) (PreH9 : (retval < right)) (PreH10 : (retval <= left)) (PreH11 : (left <= retval)) (PreH12 : (retval <= right)) (PreH13 : (pointf_permutation l out )) (PreH14 : (pointf_same_outside_range l out left right )) (PreH15 : (pointf_xy_partitioned_at out left right retval )) (PreH16 : (left < right)) (PreH17 : (0 <= n)) (PreH18 : (n <= 50000)) (PreH19 : (0 <= left)) (PreH20 : ((-1) <= right)) (PreH21 : (right < n)) (PreH22 : (((@Zlength PointF) (l)) = n)) (PreH23 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (l)) )) (PreH24 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (l)) )) (PreH25 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa l ) /\ ((@In PointF) pb l )) /\ ((@In PointF) pc l )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))),
  (PointFArray.full pts n out )
  **  ((( &( "p" ) )) # Int  |-> retval)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
|--
  “ (((@Zlength PointF) (out)) = n) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (out)) ) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (out)) ) ”
  &&  “ forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa out ) /\ ((@In PointF) pb out )) /\ ((@In PointF) pc out )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) ))) ”
).

Definition quicksort_xy_points_partial_solve_wit_4_pure_split_goal_1 :=
forall (l: (@list PointF)) (pts: Z) (n: Z) (left: Z) (right: Z) (retval: Z) (out: (@list PointF))  (PreH1 : (right <= INT_MAX)) (PreH2 : (left <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (retval <= INT_MAX)) (PreH5 : (right >= INT_MIN)) (PreH6 : (left >= INT_MIN)) (PreH7 : (n >= INT_MIN)) (PreH8 : (retval >= INT_MIN)) (PreH9 : (retval < right)) (PreH10 : (retval <= left)) (PreH11 : (left <= retval)) (PreH12 : (retval <= right)) (PreH13 : (pointf_permutation l out )) (PreH14 : (pointf_same_outside_range l out left right )) (PreH15 : (pointf_xy_partitioned_at out left right retval )) (PreH16 : (left < right)) (PreH17 : (0 <= n)) (PreH18 : (n <= 50000)) (PreH19 : (0 <= left)) (PreH20 : ((-1) <= right)) (PreH21 : (right < n)) (PreH22 : (((@Zlength PointF) (l)) = n)) (PreH23 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (l)) )) (PreH24 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (l)) )) (PreH25 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa l ) /\ ((@In PointF) pb l )) /\ ((@In PointF) pc l )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))),
  (PointFArray.full pts n out )
  **  ((( &( "p" ) )) # Int  |-> retval)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
|--
  “ (((@Zlength PointF) (out)) = n) ”
.

Definition quicksort_xy_points_partial_solve_wit_4_pure_split_goal_2 :=
forall (l: (@list PointF)) (pts: Z) (n: Z) (left: Z) (right: Z) (retval: Z) (out: (@list PointF))  (PreH1 : (right <= INT_MAX)) (PreH2 : (left <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (retval <= INT_MAX)) (PreH5 : (right >= INT_MIN)) (PreH6 : (left >= INT_MIN)) (PreH7 : (n >= INT_MIN)) (PreH8 : (retval >= INT_MIN)) (PreH9 : (retval < right)) (PreH10 : (retval <= left)) (PreH11 : (left <= retval)) (PreH12 : (retval <= right)) (PreH13 : (pointf_permutation l out )) (PreH14 : (pointf_same_outside_range l out left right )) (PreH15 : (pointf_xy_partitioned_at out left right retval )) (PreH16 : (left < right)) (PreH17 : (0 <= n)) (PreH18 : (n <= 50000)) (PreH19 : (0 <= left)) (PreH20 : ((-1) <= right)) (PreH21 : (right < n)) (PreH22 : (((@Zlength PointF) (l)) = n)) (PreH23 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (l)) )) (PreH24 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (l)) )) (PreH25 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa l ) /\ ((@In PointF) pb l )) /\ ((@In PointF) pc l )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))),
  (PointFArray.full pts n out )
  **  ((( &( "p" ) )) # Int  |-> retval)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
|--
  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (out)) ) ”
.

Definition quicksort_xy_points_partial_solve_wit_4_pure_split_goal_3 :=
forall (l: (@list PointF)) (pts: Z) (n: Z) (left: Z) (right: Z) (retval: Z) (out: (@list PointF))  (PreH1 : (right <= INT_MAX)) (PreH2 : (left <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (retval <= INT_MAX)) (PreH5 : (right >= INT_MIN)) (PreH6 : (left >= INT_MIN)) (PreH7 : (n >= INT_MIN)) (PreH8 : (retval >= INT_MIN)) (PreH9 : (retval < right)) (PreH10 : (retval <= left)) (PreH11 : (left <= retval)) (PreH12 : (retval <= right)) (PreH13 : (pointf_permutation l out )) (PreH14 : (pointf_same_outside_range l out left right )) (PreH15 : (pointf_xy_partitioned_at out left right retval )) (PreH16 : (left < right)) (PreH17 : (0 <= n)) (PreH18 : (n <= 50000)) (PreH19 : (0 <= left)) (PreH20 : ((-1) <= right)) (PreH21 : (right < n)) (PreH22 : (((@Zlength PointF) (l)) = n)) (PreH23 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (l)) )) (PreH24 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (l)) )) (PreH25 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa l ) /\ ((@In PointF) pb l )) /\ ((@In PointF) pc l )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))),
  (PointFArray.full pts n out )
  **  ((( &( "p" ) )) # Int  |-> retval)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
|--
  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (out)) ) ”
.

Definition quicksort_xy_points_partial_solve_wit_4_pure_split_goal_4 :=
forall (l: (@list PointF)) (pts: Z) (n: Z) (left: Z) (right: Z) (retval: Z) (out: (@list PointF))  (PreH1 : (right <= INT_MAX)) (PreH2 : (left <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (retval <= INT_MAX)) (PreH5 : (right >= INT_MIN)) (PreH6 : (left >= INT_MIN)) (PreH7 : (n >= INT_MIN)) (PreH8 : (retval >= INT_MIN)) (PreH9 : (retval < right)) (PreH10 : (retval <= left)) (PreH11 : (left <= retval)) (PreH12 : (retval <= right)) (PreH13 : (pointf_permutation l out )) (PreH14 : (pointf_same_outside_range l out left right )) (PreH15 : (pointf_xy_partitioned_at out left right retval )) (PreH16 : (left < right)) (PreH17 : (0 <= n)) (PreH18 : (n <= 50000)) (PreH19 : (0 <= left)) (PreH20 : ((-1) <= right)) (PreH21 : (right < n)) (PreH22 : (((@Zlength PointF) (l)) = n)) (PreH23 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (l)) )) (PreH24 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (l)) )) (PreH25 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa l ) /\ ((@In PointF) pb l )) /\ ((@In PointF) pc l )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))),
  (PointFArray.full pts n out )
  **  ((( &( "p" ) )) # Int  |-> retval)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
|--
  “ forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa out ) /\ ((@In PointF) pb out )) /\ ((@In PointF) pc out )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) ))) ”
.

Definition quicksort_xy_points_partial_solve_wit_4_aux :=
forall (l: (@list PointF)) (pts: Z) (n: Z) (left: Z) (right: Z) (retval: Z) (out: (@list PointF))  (PreH1 : (retval < right)) (PreH2 : (retval <= left)) (PreH3 : (left <= retval)) (PreH4 : (retval <= right)) (PreH5 : (pointf_permutation l out )) (PreH6 : (pointf_same_outside_range l out left right )) (PreH7 : (pointf_xy_partitioned_at out left right retval )) (PreH8 : (left < right)) (PreH9 : (0 <= n)) (PreH10 : (n <= 50000)) (PreH11 : (0 <= left)) (PreH12 : ((-1) <= right)) (PreH13 : (right < n)) (PreH14 : (((@Zlength PointF) (l)) = n)) (PreH15 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (l)) )) (PreH16 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (l)) )) (PreH17 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa l ) /\ ((@In PointF) pb l )) /\ ((@In PointF) pc l )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))),
  (PointFArray.full pts n out )
|--
  “ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= (retval + 1 )) ”
  &&  “ ((-1) <= right) ”
  &&  “ (right < n) ”
  &&  “ (((@Zlength PointF) (out)) = n) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (out)) ) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (out)) ) ”
  &&  “ forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa out ) /\ ((@In PointF) pb out )) /\ ((@In PointF) pc out )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) ))) ”
  &&  “ (retval < right) ”
  &&  “ (retval <= left) ”
  &&  “ (left <= retval) ”
  &&  “ (retval <= right) ”
  &&  “ (pointf_permutation l out ) ”
  &&  “ (pointf_same_outside_range l out left right ) ”
  &&  “ (pointf_xy_partitioned_at out left right retval ) ”
  &&  “ (left < right) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= left) ”
  &&  “ ((-1) <= right) ”
  &&  “ (right < n) ”
  &&  “ (((@Zlength PointF) (l)) = n) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (l)) ) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (l)) ) ”
  &&  “ forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa l ) /\ ((@In PointF) pb l )) /\ ((@In PointF) pc l )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) ))) ”
  &&  (PointFArray.full pts n out )
.

Definition quicksort_xy_points_partial_solve_wit_4 := quicksort_xy_points_partial_solve_wit_4_pure -> quicksort_xy_points_partial_solve_wit_4_aux.

(*----- Function andrew_build_from_sorted -----*)

Definition andrew_build_from_sorted_safety_wit_1 :=
forall (sorted: (@list PointF)) (hull_init: (@list PointF)) (pts: Z) (n: Z) (hull: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 50000)) (PreH3 : (((@Zlength PointF) (sorted)) = n)) (PreH4 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH5 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH6 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH7 : (pointf_xy_sorted sorted )) (PreH8 : (((@Zlength PointF) (hull_init)) = (2 * n ))) (PreH9 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_init)) )) (PreH10 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_init)) )),
  ((( &( "k" ) )) # Int  |->_)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  (PointFArray.full pts n sorted )
  **  (PointFArray.full hull (2 * n ) hull_init )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition andrew_build_from_sorted_safety_wit_2 :=
forall (sorted: (@list PointF)) (hull_init: (@list PointF)) (pts: Z) (n: Z) (hull: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 50000)) (PreH3 : (((@Zlength PointF) (sorted)) = n)) (PreH4 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH5 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH6 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH7 : (pointf_xy_sorted sorted )) (PreH8 : (((@Zlength PointF) (hull_init)) = (2 * n ))) (PreH9 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_init)) )) (PreH10 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_init)) )),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "k" ) )) # Int  |-> 0)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  (PointFArray.full pts n sorted )
  **  (PointFArray.full hull (2 * n ) hull_init )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition andrew_build_from_sorted_safety_wit_3 :=
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (k: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 50000)) (PreH3 : (0 <= i)) (PreH4 : (i < n)) (PreH5 : (0 <= k)) (PreH6 : (k <= i)) (PreH7 : (((@Zlength PointF) (sorted)) = n)) (PreH8 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH9 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH10 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH11 : (pointf_xy_sorted sorted )) (PreH12 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH13 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH14 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH15 : (pointf_lower_pop_inv sorted before ((@sublist PointF) (0) (k) (hull_all)) i k )),
  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (PointFArray.full pts n sorted )
  **  (PointFArray.full hull (2 * n ) hull_all )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition andrew_build_from_sorted_safety_wit_4 :=
(
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (k: Z)  `(Inhabited PointF) (PreH1 : (k >= 2)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (0 <= k)) (PreH7 : (k <= i)) (PreH8 : (((@Zlength PointF) (sorted)) = n)) (PreH9 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH10 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH11 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH12 : (pointf_xy_sorted sorted )) (PreH13 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH14 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH15 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH16 : (pointf_lower_pop_inv sorted before ((@sublist PointF) (0) (k) (hull_all)) i k )),
  (PointFArray.full hull (2 * n ) hull_all )
  **  (PointFArray.full pts n sorted )
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ (fp32_isFinite (fp32_sub ((fp32_mul ((fp32_sub ((pointf_get_x ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant)))))) ((fp32_sub ((pointf_get_y ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant)))))))) ((fp32_mul ((fp32_sub ((pointf_get_y ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant)))))) ((fp32_sub ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant))))))))) ) ”
  &&  “ (fp32_isFinite (fp32_of_real ((0.0)%R)) ) ”
) \/
(
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (k: Z)  `(Inhabited PointF) (PreH1 : (k >= 2)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (0 <= k)) (PreH7 : (k <= i)) (PreH8 : (((@Zlength PointF) (sorted)) = n)) (PreH9 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH10 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH11 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH12 : (pointf_xy_sorted sorted )) (PreH13 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH14 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH15 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH16 : (pointf_lower_pop_inv sorted before ((@sublist PointF) (0) (k) (hull_all)) i k )),
  (PointFArray.full hull (2 * n ) hull_all )
  **  (PointFArray.full pts n sorted )
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ (fp32_isFinite (fp32_sub ((fp32_mul ((fp32_sub ((pointf_get_x ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant)))))) ((fp32_sub ((pointf_get_y ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant)))))))) ((fp32_mul ((fp32_sub ((pointf_get_y ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant)))))) ((fp32_sub ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant))))))))) ) ”
  &&  “ (fp32_isFinite (fp32_of_real ((0.0)%R)) ) ”
).

Definition andrew_build_from_sorted_safety_wit_4_split_goal_1 :=
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (k: Z)  `(Inhabited PointF) (PreH1 : (k >= 2)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (0 <= k)) (PreH7 : (k <= i)) (PreH8 : (((@Zlength PointF) (sorted)) = n)) (PreH9 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH10 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH11 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH12 : (pointf_xy_sorted sorted )) (PreH13 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH14 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH15 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH16 : (pointf_lower_pop_inv sorted before ((@sublist PointF) (0) (k) (hull_all)) i k )),
  (PointFArray.full hull (2 * n ) hull_all )
  **  (PointFArray.full pts n sorted )
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ (fp32_isFinite (fp32_sub ((fp32_mul ((fp32_sub ((pointf_get_x ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant)))))) ((fp32_sub ((pointf_get_y ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant)))))))) ((fp32_mul ((fp32_sub ((pointf_get_y ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant)))))) ((fp32_sub ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant))))))))) ) ”
.

Definition andrew_build_from_sorted_safety_wit_4_split_goal_2 :=
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (k: Z)  (PreH1 : (k >= 2)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (0 <= k)) (PreH7 : (k <= i)) (PreH8 : (((@Zlength PointF) (sorted)) = n)) (PreH9 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH10 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH11 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH12 : (pointf_xy_sorted sorted )) (PreH13 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH14 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH15 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH16 : (pointf_lower_pop_inv sorted before ((@sublist PointF) (0) (k) (hull_all)) i k )),
  (PointFArray.full hull (2 * n ) hull_all )
  **  (PointFArray.full pts n sorted )
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ (fp32_isFinite (fp32_of_real ((0.0)%R)) ) ”
.

Definition andrew_build_from_sorted_safety_wit_5 :=
(
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (k: Z)  `(Inhabited PointF) (PreH1 : (k >= 2)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (0 <= k)) (PreH7 : (k <= i)) (PreH8 : (((@Zlength PointF) (sorted)) = n)) (PreH9 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH10 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH11 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH12 : (pointf_xy_sorted sorted )) (PreH13 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH14 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH15 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH16 : (pointf_lower_pop_inv sorted before ((@sublist PointF) (0) (k) (hull_all)) i k )),
  (PointFArray.full hull (2 * n ) hull_all )
  **  (PointFArray.full pts n sorted )
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ (fp32_isFinite (fp32_sub ((fp32_mul ((fp32_sub ((pointf_get_x ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant)))))) ((fp32_sub ((pointf_get_y ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant)))))))) ((fp32_mul ((fp32_sub ((pointf_get_y ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant)))))) ((fp32_sub ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant))))))))) ) ”
) \/
(
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (k: Z)  `(Inhabited PointF) (PreH1 : (k >= 2)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (0 <= k)) (PreH7 : (k <= i)) (PreH8 : (((@Zlength PointF) (sorted)) = n)) (PreH9 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH10 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH11 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH12 : (pointf_xy_sorted sorted )) (PreH13 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH14 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH15 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH16 : (pointf_lower_pop_inv sorted before ((@sublist PointF) (0) (k) (hull_all)) i k )),
  (PointFArray.full hull (2 * n ) hull_all )
  **  (PointFArray.full pts n sorted )
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ (fp32_isFinite (fp32_sub ((fp32_mul ((fp32_sub ((pointf_get_x ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant)))))) ((fp32_sub ((pointf_get_y ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant)))))))) ((fp32_mul ((fp32_sub ((pointf_get_y ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant)))))) ((fp32_sub ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant))))))))) ) ”
).

Definition andrew_build_from_sorted_safety_wit_5_split_goal_1 :=
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (k: Z)  `(Inhabited PointF) (PreH1 : (k >= 2)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (0 <= k)) (PreH7 : (k <= i)) (PreH8 : (((@Zlength PointF) (sorted)) = n)) (PreH9 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH10 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH11 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH12 : (pointf_xy_sorted sorted )) (PreH13 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH14 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH15 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH16 : (pointf_lower_pop_inv sorted before ((@sublist PointF) (0) (k) (hull_all)) i k )),
  (PointFArray.full hull (2 * n ) hull_all )
  **  (PointFArray.full pts n sorted )
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ (fp32_isFinite (fp32_sub ((fp32_mul ((fp32_sub ((pointf_get_x ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant)))))) ((fp32_sub ((pointf_get_y ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant)))))))) ((fp32_mul ((fp32_sub ((pointf_get_y ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant)))))) ((fp32_sub ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant))))))))) ) ”
.

Definition andrew_build_from_sorted_safety_wit_6 :=
(
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (k: Z)  `(Inhabited PointF) (PreH1 : (k >= 2)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (0 <= k)) (PreH7 : (k <= i)) (PreH8 : (((@Zlength PointF) (sorted)) = n)) (PreH9 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH10 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH11 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH12 : (pointf_xy_sorted sorted )) (PreH13 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH14 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH15 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH16 : (pointf_lower_pop_inv sorted before ((@sublist PointF) (0) (k) (hull_all)) i k )),
  (PointFArray.full hull (2 * n ) hull_all )
  **  (PointFArray.full pts n sorted )
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant)))))) ((fp32_sub ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant))))))) ) ”
) \/
(
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (k: Z)  `(Inhabited PointF) (PreH1 : (k >= 2)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (0 <= k)) (PreH7 : (k <= i)) (PreH8 : (((@Zlength PointF) (sorted)) = n)) (PreH9 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH10 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH11 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH12 : (pointf_xy_sorted sorted )) (PreH13 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH14 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH15 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH16 : (pointf_lower_pop_inv sorted before ((@sublist PointF) (0) (k) (hull_all)) i k )),
  (PointFArray.full hull (2 * n ) hull_all )
  **  (PointFArray.full pts n sorted )
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant)))))) ((fp32_sub ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant))))))) ) ”
).

Definition andrew_build_from_sorted_safety_wit_6_split_goal_1 :=
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (k: Z)  `(Inhabited PointF) (PreH1 : (k >= 2)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (0 <= k)) (PreH7 : (k <= i)) (PreH8 : (((@Zlength PointF) (sorted)) = n)) (PreH9 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH10 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH11 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH12 : (pointf_xy_sorted sorted )) (PreH13 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH14 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH15 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH16 : (pointf_lower_pop_inv sorted before ((@sublist PointF) (0) (k) (hull_all)) i k )),
  (PointFArray.full hull (2 * n ) hull_all )
  **  (PointFArray.full pts n sorted )
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant)))))) ((fp32_sub ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant))))))) ) ”
.

Definition andrew_build_from_sorted_safety_wit_7 :=
(
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (k: Z)  `(Inhabited PointF) (PreH1 : (k >= 2)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (0 <= k)) (PreH7 : (k <= i)) (PreH8 : (((@Zlength PointF) (sorted)) = n)) (PreH9 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH10 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH11 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH12 : (pointf_xy_sorted sorted )) (PreH13 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH14 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH15 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH16 : (pointf_lower_pop_inv sorted before ((@sublist PointF) (0) (k) (hull_all)) i k )),
  (PointFArray.full hull (2 * n ) hull_all )
  **  (PointFArray.full pts n sorted )
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ (fp32_isFinite (fp32_sub ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant))))) ) ”
) \/
(
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (k: Z)  `(Inhabited PointF) (PreH1 : (k >= 2)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (0 <= k)) (PreH7 : (k <= i)) (PreH8 : (((@Zlength PointF) (sorted)) = n)) (PreH9 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH10 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH11 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH12 : (pointf_xy_sorted sorted )) (PreH13 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH14 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH15 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH16 : (pointf_lower_pop_inv sorted before ((@sublist PointF) (0) (k) (hull_all)) i k )),
  (PointFArray.full hull (2 * n ) hull_all )
  **  (PointFArray.full pts n sorted )
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ (fp32_isFinite (fp32_sub ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant))))) ) ”
).

Definition andrew_build_from_sorted_safety_wit_7_split_goal_1 :=
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (k: Z)  `(Inhabited PointF) (PreH1 : (k >= 2)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (0 <= k)) (PreH7 : (k <= i)) (PreH8 : (((@Zlength PointF) (sorted)) = n)) (PreH9 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH10 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH11 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH12 : (pointf_xy_sorted sorted )) (PreH13 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH14 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH15 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH16 : (pointf_lower_pop_inv sorted before ((@sublist PointF) (0) (k) (hull_all)) i k )),
  (PointFArray.full hull (2 * n ) hull_all )
  **  (PointFArray.full pts n sorted )
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ (fp32_isFinite (fp32_sub ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant))))) ) ”
.

Definition andrew_build_from_sorted_safety_wit_8 :=
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (k: Z)  (PreH1 : (k >= 2)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (0 <= k)) (PreH7 : (k <= i)) (PreH8 : (((@Zlength PointF) (sorted)) = n)) (PreH9 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH10 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH11 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH12 : (pointf_xy_sorted sorted )) (PreH13 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH14 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH15 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH16 : (pointf_lower_pop_inv sorted before ((@sublist PointF) (0) (k) (hull_all)) i k )),
  (PointFArray.full pts n sorted )
  **  (PointFArray.full hull (2 * n ) hull_all )
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ ((k - 2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k - 2 )) ”
.

Definition andrew_build_from_sorted_safety_wit_9 :=
(
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (k: Z)  `(Inhabited PointF) (PreH1 : (k >= 2)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (0 <= k)) (PreH7 : (k <= i)) (PreH8 : (((@Zlength PointF) (sorted)) = n)) (PreH9 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH10 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH11 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH12 : (pointf_xy_sorted sorted )) (PreH13 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH14 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH15 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH16 : (pointf_lower_pop_inv sorted before ((@sublist PointF) (0) (k) (hull_all)) i k )),
  (PointFArray.full hull (2 * n ) hull_all )
  **  (PointFArray.full pts n sorted )
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ (fp32_isFinite (fp32_sub ((pointf_get_y ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant))))) ) ”
) \/
(
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (k: Z)  `(Inhabited PointF) (PreH1 : (k >= 2)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (0 <= k)) (PreH7 : (k <= i)) (PreH8 : (((@Zlength PointF) (sorted)) = n)) (PreH9 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH10 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH11 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH12 : (pointf_xy_sorted sorted )) (PreH13 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH14 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH15 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH16 : (pointf_lower_pop_inv sorted before ((@sublist PointF) (0) (k) (hull_all)) i k )),
  (PointFArray.full hull (2 * n ) hull_all )
  **  (PointFArray.full pts n sorted )
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ (fp32_isFinite (fp32_sub ((pointf_get_y ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant))))) ) ”
).

Definition andrew_build_from_sorted_safety_wit_9_split_goal_1 :=
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (k: Z)  `(Inhabited PointF) (PreH1 : (k >= 2)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (0 <= k)) (PreH7 : (k <= i)) (PreH8 : (((@Zlength PointF) (sorted)) = n)) (PreH9 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH10 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH11 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH12 : (pointf_xy_sorted sorted )) (PreH13 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH14 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH15 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH16 : (pointf_lower_pop_inv sorted before ((@sublist PointF) (0) (k) (hull_all)) i k )),
  (PointFArray.full hull (2 * n ) hull_all )
  **  (PointFArray.full pts n sorted )
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ (fp32_isFinite (fp32_sub ((pointf_get_y ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant))))) ) ”
.

Definition andrew_build_from_sorted_safety_wit_10 :=
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (k: Z)  (PreH1 : (k >= 2)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (0 <= k)) (PreH7 : (k <= i)) (PreH8 : (((@Zlength PointF) (sorted)) = n)) (PreH9 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH10 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH11 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH12 : (pointf_xy_sorted sorted )) (PreH13 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH14 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH15 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH16 : (pointf_lower_pop_inv sorted before ((@sublist PointF) (0) (k) (hull_all)) i k )),
  (PointFArray.full hull (2 * n ) hull_all )
  **  (PointFArray.full pts n sorted )
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ ((k - 2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k - 2 )) ”
.

Definition andrew_build_from_sorted_safety_wit_11 :=
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (k: Z)  (PreH1 : (k >= 2)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (0 <= k)) (PreH7 : (k <= i)) (PreH8 : (((@Zlength PointF) (sorted)) = n)) (PreH9 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH10 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH11 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH12 : (pointf_xy_sorted sorted )) (PreH13 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH14 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH15 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH16 : (pointf_lower_pop_inv sorted before ((@sublist PointF) (0) (k) (hull_all)) i k )),
  (PointFArray.full hull (2 * n ) hull_all )
  **  (PointFArray.full pts n sorted )
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ ((k - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k - 1 )) ”
.

Definition andrew_build_from_sorted_safety_wit_12 :=
(
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (k: Z)  `(Inhabited PointF) (PreH1 : (k >= 2)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (0 <= k)) (PreH7 : (k <= i)) (PreH8 : (((@Zlength PointF) (sorted)) = n)) (PreH9 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH10 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH11 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH12 : (pointf_xy_sorted sorted )) (PreH13 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH14 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH15 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH16 : (pointf_lower_pop_inv sorted before ((@sublist PointF) (0) (k) (hull_all)) i k )),
  (PointFArray.full hull (2 * n ) hull_all )
  **  (PointFArray.full pts n sorted )
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant)))))) ((fp32_sub ((pointf_get_y ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant))))))) ) ”
) \/
(
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (k: Z)  `(Inhabited PointF) (PreH1 : (k >= 2)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (0 <= k)) (PreH7 : (k <= i)) (PreH8 : (((@Zlength PointF) (sorted)) = n)) (PreH9 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH10 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH11 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH12 : (pointf_xy_sorted sorted )) (PreH13 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH14 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH15 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH16 : (pointf_lower_pop_inv sorted before ((@sublist PointF) (0) (k) (hull_all)) i k )),
  (PointFArray.full hull (2 * n ) hull_all )
  **  (PointFArray.full pts n sorted )
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant)))))) ((fp32_sub ((pointf_get_y ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant))))))) ) ”
).

Definition andrew_build_from_sorted_safety_wit_12_split_goal_1 :=
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (k: Z)  `(Inhabited PointF) (PreH1 : (k >= 2)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (0 <= k)) (PreH7 : (k <= i)) (PreH8 : (((@Zlength PointF) (sorted)) = n)) (PreH9 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH10 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH11 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH12 : (pointf_xy_sorted sorted )) (PreH13 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH14 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH15 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH16 : (pointf_lower_pop_inv sorted before ((@sublist PointF) (0) (k) (hull_all)) i k )),
  (PointFArray.full hull (2 * n ) hull_all )
  **  (PointFArray.full pts n sorted )
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant)))))) ((fp32_sub ((pointf_get_y ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant))))))) ) ”
.

Definition andrew_build_from_sorted_safety_wit_13 :=
(
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (k: Z)  `(Inhabited PointF) (PreH1 : (k >= 2)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (0 <= k)) (PreH7 : (k <= i)) (PreH8 : (((@Zlength PointF) (sorted)) = n)) (PreH9 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH10 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH11 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH12 : (pointf_xy_sorted sorted )) (PreH13 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH14 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH15 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH16 : (pointf_lower_pop_inv sorted before ((@sublist PointF) (0) (k) (hull_all)) i k )),
  (PointFArray.full hull (2 * n ) hull_all )
  **  (PointFArray.full pts n sorted )
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ (fp32_isFinite (fp32_sub ((pointf_get_y ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant))))) ) ”
) \/
(
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (k: Z)  `(Inhabited PointF) (PreH1 : (k >= 2)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (0 <= k)) (PreH7 : (k <= i)) (PreH8 : (((@Zlength PointF) (sorted)) = n)) (PreH9 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH10 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH11 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH12 : (pointf_xy_sorted sorted )) (PreH13 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH14 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH15 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH16 : (pointf_lower_pop_inv sorted before ((@sublist PointF) (0) (k) (hull_all)) i k )),
  (PointFArray.full hull (2 * n ) hull_all )
  **  (PointFArray.full pts n sorted )
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ (fp32_isFinite (fp32_sub ((pointf_get_y ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant))))) ) ”
).

Definition andrew_build_from_sorted_safety_wit_13_split_goal_1 :=
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (k: Z)  `(Inhabited PointF) (PreH1 : (k >= 2)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (0 <= k)) (PreH7 : (k <= i)) (PreH8 : (((@Zlength PointF) (sorted)) = n)) (PreH9 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH10 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH11 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH12 : (pointf_xy_sorted sorted )) (PreH13 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH14 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH15 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH16 : (pointf_lower_pop_inv sorted before ((@sublist PointF) (0) (k) (hull_all)) i k )),
  (PointFArray.full hull (2 * n ) hull_all )
  **  (PointFArray.full pts n sorted )
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ (fp32_isFinite (fp32_sub ((pointf_get_y ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant))))) ) ”
.

Definition andrew_build_from_sorted_safety_wit_14 :=
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (k: Z)  (PreH1 : (k >= 2)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (0 <= k)) (PreH7 : (k <= i)) (PreH8 : (((@Zlength PointF) (sorted)) = n)) (PreH9 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH10 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH11 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH12 : (pointf_xy_sorted sorted )) (PreH13 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH14 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH15 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH16 : (pointf_lower_pop_inv sorted before ((@sublist PointF) (0) (k) (hull_all)) i k )),
  (PointFArray.full pts n sorted )
  **  (PointFArray.full hull (2 * n ) hull_all )
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ ((k - 2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k - 2 )) ”
.

Definition andrew_build_from_sorted_safety_wit_15 :=
(
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (k: Z)  `(Inhabited PointF) (PreH1 : (k >= 2)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (0 <= k)) (PreH7 : (k <= i)) (PreH8 : (((@Zlength PointF) (sorted)) = n)) (PreH9 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH10 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH11 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH12 : (pointf_xy_sorted sorted )) (PreH13 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH14 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH15 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH16 : (pointf_lower_pop_inv sorted before ((@sublist PointF) (0) (k) (hull_all)) i k )),
  (PointFArray.full hull (2 * n ) hull_all )
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (PointFArray.full pts n sorted )
|--
  “ (fp32_isFinite (fp32_sub ((pointf_get_x ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant))))) ) ”
) \/
(
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (k: Z)  `(Inhabited PointF) (PreH1 : (k >= 2)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (0 <= k)) (PreH7 : (k <= i)) (PreH8 : (((@Zlength PointF) (sorted)) = n)) (PreH9 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH10 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH11 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH12 : (pointf_xy_sorted sorted )) (PreH13 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH14 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH15 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH16 : (pointf_lower_pop_inv sorted before ((@sublist PointF) (0) (k) (hull_all)) i k )),
  (PointFArray.full hull (2 * n ) hull_all )
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (PointFArray.full pts n sorted )
|--
  “ (fp32_isFinite (fp32_sub ((pointf_get_x ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant))))) ) ”
).

Definition andrew_build_from_sorted_safety_wit_15_split_goal_1 :=
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (k: Z)  `(Inhabited PointF) (PreH1 : (k >= 2)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (0 <= k)) (PreH7 : (k <= i)) (PreH8 : (((@Zlength PointF) (sorted)) = n)) (PreH9 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH10 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH11 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH12 : (pointf_xy_sorted sorted )) (PreH13 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH14 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH15 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH16 : (pointf_lower_pop_inv sorted before ((@sublist PointF) (0) (k) (hull_all)) i k )),
  (PointFArray.full hull (2 * n ) hull_all )
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (PointFArray.full pts n sorted )
|--
  “ (fp32_isFinite (fp32_sub ((pointf_get_x ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant))))) ) ”
.

Definition andrew_build_from_sorted_safety_wit_16 :=
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (k: Z)  (PreH1 : (k >= 2)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (0 <= k)) (PreH7 : (k <= i)) (PreH8 : (((@Zlength PointF) (sorted)) = n)) (PreH9 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH10 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH11 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH12 : (pointf_xy_sorted sorted )) (PreH13 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH14 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH15 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH16 : (pointf_lower_pop_inv sorted before ((@sublist PointF) (0) (k) (hull_all)) i k )),
  (PointFArray.full hull (2 * n ) hull_all )
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (PointFArray.full pts n sorted )
|--
  “ ((k - 2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k - 2 )) ”
.

Definition andrew_build_from_sorted_safety_wit_17 :=
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (k: Z)  (PreH1 : (k >= 2)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (0 <= k)) (PreH7 : (k <= i)) (PreH8 : (((@Zlength PointF) (sorted)) = n)) (PreH9 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH10 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH11 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH12 : (pointf_xy_sorted sorted )) (PreH13 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH14 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH15 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH16 : (pointf_lower_pop_inv sorted before ((@sublist PointF) (0) (k) (hull_all)) i k )),
  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (PointFArray.full pts n sorted )
  **  (PointFArray.full hull (2 * n ) hull_all )
|--
  “ ((k - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k - 1 )) ”
.

Definition andrew_build_from_sorted_safety_wit_18 :=
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (k: Z)  (PreH1 : (k >= 2)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (0 <= k)) (PreH7 : (k <= i)) (PreH8 : (((@Zlength PointF) (sorted)) = n)) (PreH9 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH10 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH11 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH12 : (pointf_xy_sorted sorted )) (PreH13 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH14 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH15 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH16 : (pointf_lower_pop_inv sorted before ((@sublist PointF) (0) (k) (hull_all)) i k )),
  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (PointFArray.full pts n sorted )
  **  (PointFArray.full hull (2 * n ) hull_all )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition andrew_build_from_sorted_safety_wit_19 :=
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (k: Z)  (PreH1 : (k >= 2)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (0 <= k)) (PreH7 : (k <= i)) (PreH8 : (((@Zlength PointF) (sorted)) = n)) (PreH9 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH10 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH11 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH12 : (pointf_xy_sorted sorted )) (PreH13 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH14 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH15 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH16 : (pointf_lower_pop_inv sorted before ((@sublist PointF) (0) (k) (hull_all)) i k )),
  (PointFArray.full hull (2 * n ) hull_all )
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (PointFArray.full pts n sorted )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition andrew_build_from_sorted_safety_wit_20 :=
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (k: Z)  (PreH1 : (k >= 2)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (0 <= k)) (PreH7 : (k <= i)) (PreH8 : (((@Zlength PointF) (sorted)) = n)) (PreH9 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH10 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH11 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH12 : (pointf_xy_sorted sorted )) (PreH13 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH14 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH15 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH16 : (pointf_lower_pop_inv sorted before ((@sublist PointF) (0) (k) (hull_all)) i k )),
  (PointFArray.full pts n sorted )
  **  (PointFArray.full hull (2 * n ) hull_all )
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition andrew_build_from_sorted_safety_wit_21 :=
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (k: Z)  (PreH1 : (k >= 2)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (0 <= k)) (PreH7 : (k <= i)) (PreH8 : (((@Zlength PointF) (sorted)) = n)) (PreH9 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH10 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH11 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH12 : (pointf_xy_sorted sorted )) (PreH13 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH14 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH15 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH16 : (pointf_lower_pop_inv sorted before ((@sublist PointF) (0) (k) (hull_all)) i k )),
  (PointFArray.full hull (2 * n ) hull_all )
  **  (PointFArray.full pts n sorted )
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition andrew_build_from_sorted_safety_wit_22 :=
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (k: Z)  (PreH1 : (k >= 2)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (0 <= k)) (PreH7 : (k <= i)) (PreH8 : (((@Zlength PointF) (sorted)) = n)) (PreH9 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH10 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH11 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH12 : (pointf_xy_sorted sorted )) (PreH13 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH14 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH15 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH16 : (pointf_lower_pop_inv sorted before ((@sublist PointF) (0) (k) (hull_all)) i k )),
  (PointFArray.full hull (2 * n ) hull_all )
  **  (PointFArray.full pts n sorted )
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition andrew_build_from_sorted_safety_wit_23 :=
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (k: Z)  (PreH1 : (k >= 2)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (0 <= k)) (PreH7 : (k <= i)) (PreH8 : (((@Zlength PointF) (sorted)) = n)) (PreH9 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH10 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH11 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH12 : (pointf_xy_sorted sorted )) (PreH13 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH14 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH15 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH16 : (pointf_lower_pop_inv sorted before ((@sublist PointF) (0) (k) (hull_all)) i k )),
  (PointFArray.full pts n sorted )
  **  (PointFArray.full hull (2 * n ) hull_all )
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition andrew_build_from_sorted_safety_wit_24 :=
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (k: Z)  `(Inhabited PointF) (PreH1 : (fp32_le (fp32_sub ((fp32_mul ((fp32_sub ((pointf_get_x ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant)))))) ((fp32_sub ((pointf_get_y ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant)))))))) ((fp32_mul ((fp32_sub ((pointf_get_y ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant)))))) ((fp32_sub ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant))))))))) (fp32_of_real ((0.0)%R)) )) (PreH2 : (k >= 2)) (PreH3 : (2 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (0 <= k)) (PreH8 : (k <= i)) (PreH9 : (((@Zlength PointF) (sorted)) = n)) (PreH10 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH11 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH12 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH13 : (pointf_xy_sorted sorted )) (PreH14 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH15 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH16 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH17 : (pointf_lower_pop_inv sorted before ((@sublist PointF) (0) (k) (hull_all)) i k )),
  (PointFArray.full hull (2 * n ) hull_all )
  **  (PointFArray.full pts n sorted )
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ ((k - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k - 1 )) ”
.

Definition andrew_build_from_sorted_safety_wit_25 :=
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (k: Z)  `(Inhabited PointF) (PreH1 : (fp32_le (fp32_sub ((fp32_mul ((fp32_sub ((pointf_get_x ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant)))))) ((fp32_sub ((pointf_get_y ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant)))))))) ((fp32_mul ((fp32_sub ((pointf_get_y ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant)))))) ((fp32_sub ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant))))))))) (fp32_of_real ((0.0)%R)) )) (PreH2 : (k >= 2)) (PreH3 : (2 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (0 <= k)) (PreH8 : (k <= i)) (PreH9 : (((@Zlength PointF) (sorted)) = n)) (PreH10 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH11 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH12 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH13 : (pointf_xy_sorted sorted )) (PreH14 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH15 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH16 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH17 : (pointf_lower_pop_inv sorted before ((@sublist PointF) (0) (k) (hull_all)) i k )),
  (PointFArray.full hull (2 * n ) hull_all )
  **  (PointFArray.full pts n sorted )
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition andrew_build_from_sorted_safety_wit_26 :=
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (k: Z)  `(Inhabited PointF) (PreH1 : (k < 2)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (0 <= k)) (PreH7 : (k <= i)) (PreH8 : (((@Zlength PointF) (sorted)) = n)) (PreH9 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH10 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH11 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH12 : (pointf_xy_sorted sorted )) (PreH13 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH14 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH15 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH16 : (pointf_lower_pop_inv sorted before ((@sublist PointF) (0) (k) (hull_all)) i k )),
  (PointFArray.full hull (2 * n ) ((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth k ((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all)) inhabitant)))) ((pointf_get_y ((Znth i sorted inhabitant)))))) (((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all)))) )
  **  (PointFArray.full pts n sorted )
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ ((k + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition andrew_build_from_sorted_safety_wit_27 :=
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (k: Z)  `(Inhabited PointF) (PreH1 : (k < 2)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (0 <= k)) (PreH7 : (k <= i)) (PreH8 : (((@Zlength PointF) (sorted)) = n)) (PreH9 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH10 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH11 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH12 : (pointf_xy_sorted sorted )) (PreH13 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH14 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH15 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH16 : (pointf_lower_pop_inv sorted before ((@sublist PointF) (0) (k) (hull_all)) i k )),
  (PointFArray.full hull (2 * n ) ((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth k ((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all)) inhabitant)))) ((pointf_get_y ((Znth i sorted inhabitant)))))) (((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all)))) )
  **  (PointFArray.full pts n sorted )
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition andrew_build_from_sorted_safety_wit_28 :=
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (k: Z)  `(Inhabited PointF) (PreH1 : (fp32_gt (fp32_sub ((fp32_mul ((fp32_sub ((pointf_get_x ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant)))))) ((fp32_sub ((pointf_get_y ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant)))))))) ((fp32_mul ((fp32_sub ((pointf_get_y ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant)))))) ((fp32_sub ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant))))))))) (fp32_of_real ((0.0)%R)) )) (PreH2 : (k >= 2)) (PreH3 : (2 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (0 <= k)) (PreH8 : (k <= i)) (PreH9 : (((@Zlength PointF) (sorted)) = n)) (PreH10 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH11 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH12 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH13 : (pointf_xy_sorted sorted )) (PreH14 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH15 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH16 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH17 : (pointf_lower_pop_inv sorted before ((@sublist PointF) (0) (k) (hull_all)) i k )),
  (PointFArray.full hull (2 * n ) ((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth k ((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all)) inhabitant)))) ((pointf_get_y ((Znth i sorted inhabitant)))))) (((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all)))) )
  **  (PointFArray.full pts n sorted )
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ ((k + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition andrew_build_from_sorted_safety_wit_29 :=
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (k: Z)  `(Inhabited PointF) (PreH1 : (fp32_gt (fp32_sub ((fp32_mul ((fp32_sub ((pointf_get_x ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant)))))) ((fp32_sub ((pointf_get_y ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant)))))))) ((fp32_mul ((fp32_sub ((pointf_get_y ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant)))))) ((fp32_sub ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant))))))))) (fp32_of_real ((0.0)%R)) )) (PreH2 : (k >= 2)) (PreH3 : (2 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (0 <= k)) (PreH8 : (k <= i)) (PreH9 : (((@Zlength PointF) (sorted)) = n)) (PreH10 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH11 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH12 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH13 : (pointf_xy_sorted sorted )) (PreH14 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH15 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH16 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH17 : (pointf_lower_pop_inv sorted before ((@sublist PointF) (0) (k) (hull_all)) i k )),
  (PointFArray.full hull (2 * n ) ((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth k ((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all)) inhabitant)))) ((pointf_get_y ((Znth i sorted inhabitant)))))) (((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all)))) )
  **  (PointFArray.full pts n sorted )
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition andrew_build_from_sorted_safety_wit_30 :=
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (k: Z)  `(Inhabited PointF) (PreH1 : (k < 2)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (0 <= k)) (PreH7 : (k <= i)) (PreH8 : (((@Zlength PointF) (sorted)) = n)) (PreH9 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH10 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH11 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH12 : (pointf_xy_sorted sorted )) (PreH13 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH14 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH15 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH16 : (pointf_lower_pop_inv sorted before ((@sublist PointF) (0) (k) (hull_all)) i k )),
  (PointFArray.full hull (2 * n ) ((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth k ((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all)) inhabitant)))) ((pointf_get_y ((Znth i sorted inhabitant)))))) (((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all)))) )
  **  (PointFArray.full pts n sorted )
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> (k + 1 ))
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition andrew_build_from_sorted_safety_wit_31 :=
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (k: Z)  `(Inhabited PointF) (PreH1 : (k < 2)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (0 <= k)) (PreH7 : (k <= i)) (PreH8 : (((@Zlength PointF) (sorted)) = n)) (PreH9 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH10 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH11 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH12 : (pointf_xy_sorted sorted )) (PreH13 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH14 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH15 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH16 : (pointf_lower_pop_inv sorted before ((@sublist PointF) (0) (k) (hull_all)) i k )),
  (PointFArray.full hull (2 * n ) ((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth k ((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all)) inhabitant)))) ((pointf_get_y ((Znth i sorted inhabitant)))))) (((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all)))) )
  **  (PointFArray.full pts n sorted )
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> (k + 1 ))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition andrew_build_from_sorted_safety_wit_32 :=
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (k: Z)  `(Inhabited PointF) (PreH1 : (fp32_gt (fp32_sub ((fp32_mul ((fp32_sub ((pointf_get_x ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant)))))) ((fp32_sub ((pointf_get_y ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant)))))))) ((fp32_mul ((fp32_sub ((pointf_get_y ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant)))))) ((fp32_sub ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant))))))))) (fp32_of_real ((0.0)%R)) )) (PreH2 : (k >= 2)) (PreH3 : (2 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (0 <= k)) (PreH8 : (k <= i)) (PreH9 : (((@Zlength PointF) (sorted)) = n)) (PreH10 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH11 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH12 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH13 : (pointf_xy_sorted sorted )) (PreH14 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH15 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH16 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH17 : (pointf_lower_pop_inv sorted before ((@sublist PointF) (0) (k) (hull_all)) i k )),
  (PointFArray.full hull (2 * n ) ((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth k ((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all)) inhabitant)))) ((pointf_get_y ((Znth i sorted inhabitant)))))) (((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all)))) )
  **  (PointFArray.full pts n sorted )
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> (k + 1 ))
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition andrew_build_from_sorted_safety_wit_33 :=
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (k: Z)  `(Inhabited PointF) (PreH1 : (fp32_gt (fp32_sub ((fp32_mul ((fp32_sub ((pointf_get_x ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant)))))) ((fp32_sub ((pointf_get_y ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant)))))))) ((fp32_mul ((fp32_sub ((pointf_get_y ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant)))))) ((fp32_sub ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant))))))))) (fp32_of_real ((0.0)%R)) )) (PreH2 : (k >= 2)) (PreH3 : (2 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (0 <= k)) (PreH8 : (k <= i)) (PreH9 : (((@Zlength PointF) (sorted)) = n)) (PreH10 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH11 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH12 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH13 : (pointf_xy_sorted sorted )) (PreH14 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH15 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH16 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH17 : (pointf_lower_pop_inv sorted before ((@sublist PointF) (0) (k) (hull_all)) i k )),
  (PointFArray.full hull (2 * n ) ((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth k ((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all)) inhabitant)))) ((pointf_get_y ((Znth i sorted inhabitant)))))) (((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all)))) )
  **  (PointFArray.full pts n sorted )
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> (k + 1 ))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition andrew_build_from_sorted_safety_wit_34 :=
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (hull_all: (@list PointF)) (i: Z) (k: Z)  (PreH1 : (i >= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= k)) (PreH7 : (k <= i)) (PreH8 : (((@Zlength PointF) (sorted)) = n)) (PreH9 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH10 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH11 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH12 : (pointf_xy_sorted sorted )) (PreH13 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH14 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH15 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH16 : (pointf_lower_scan_inv sorted ((@sublist PointF) (0) (k) (hull_all)) i k )) (PreH17 : ((n <= i) -> (2 <= k))),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "lower_n" ) )) # Int  |-> k)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (PointFArray.full pts n sorted )
  **  (PointFArray.full hull (2 * n ) hull_all )
|--
  “ ((n - 2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n - 2 )) ”
.

Definition andrew_build_from_sorted_safety_wit_35 :=
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (hull_all: (@list PointF)) (i: Z) (k: Z)  (PreH1 : (i >= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= k)) (PreH7 : (k <= i)) (PreH8 : (((@Zlength PointF) (sorted)) = n)) (PreH9 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH10 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH11 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH12 : (pointf_xy_sorted sorted )) (PreH13 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH14 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH15 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH16 : (pointf_lower_scan_inv sorted ((@sublist PointF) (0) (k) (hull_all)) i k )) (PreH17 : ((n <= i) -> (2 <= k))),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "lower_n" ) )) # Int  |-> k)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (PointFArray.full pts n sorted )
  **  (PointFArray.full hull (2 * n ) hull_all )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition andrew_build_from_sorted_safety_wit_36 :=
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (lower: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (lower_n: Z) (k: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 50000)) (PreH3 : (0 <= (i + 1 ))) (PreH4 : ((i + 1 ) <= (n - 1 ))) (PreH5 : (2 <= lower_n)) (PreH6 : (lower_n <= k)) (PreH7 : (k <= (2 * n ))) (PreH8 : (lower_n = ((@Zlength PointF) (lower)))) (PreH9 : (lower = ((@sublist PointF) (0) (lower_n) (((@sublist PointF) (0) (k) (hull_all)))))) (PreH10 : (((@Zlength PointF) (sorted)) = n)) (PreH11 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH12 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH13 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH14 : (pointf_xy_sorted sorted )) (PreH15 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH16 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH17 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH18 : (pointf_upper_scan_inv sorted lower ((@sublist PointF) (0) (k) (hull_all)) (i + 1 ) k lower_n )) (PreH19 : (lower_n <= n)) (PreH20 : (k <= (lower_n + (n - (i + 1 ) ) ))) (PreH21 : ((1 <= (i + 1 )) -> (k < (2 * n )))) (PreH22 : (((i + 1 ) <= 0) -> (lower_n < k))),
  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lower_n" ) )) # Int  |-> lower_n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (PointFArray.full pts n sorted )
  **  (PointFArray.full hull (2 * n ) hull_all )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition andrew_build_from_sorted_safety_wit_37 :=
(
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (lower: (@list PointF)) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (lower_n: Z) (k: Z)  `(Inhabited PointF) (PreH1 : (k > lower_n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i <= (n - 2 ))) (PreH6 : (2 <= lower_n)) (PreH7 : (lower_n <= k)) (PreH8 : (k < (2 * n ))) (PreH9 : (lower_n = ((@Zlength PointF) (lower)))) (PreH10 : (lower = ((@sublist PointF) (0) (lower_n) (((@sublist PointF) (0) (k) (hull_all)))))) (PreH11 : (((@Zlength PointF) (sorted)) = n)) (PreH12 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH13 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH14 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH15 : (pointf_xy_sorted sorted )) (PreH16 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH17 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH18 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH19 : (pointf_upper_pop_inv sorted lower before ((@sublist PointF) (0) (k) (hull_all)) i k lower_n )) (PreH20 : (lower_n <= ((@Zlength PointF) (before)))) (PreH21 : (lower_n <= n)) (PreH22 : (((@Zlength PointF) (before)) <= (lower_n + (n - (i + 1 ) ) ))) (PreH23 : ((1 <= (i + 1 )) -> (((@Zlength PointF) (before)) < (2 * n )))) (PreH24 : (((i + 1 ) <= 0) -> (lower_n < ((@Zlength PointF) (before))))),
  (PointFArray.full hull (2 * n ) hull_all )
  **  (PointFArray.full pts n sorted )
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lower_n" ) )) # Int  |-> lower_n)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ (fp32_isFinite (fp32_sub ((fp32_mul ((fp32_sub ((pointf_get_x ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant)))))) ((fp32_sub ((pointf_get_y ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant)))))))) ((fp32_mul ((fp32_sub ((pointf_get_y ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant)))))) ((fp32_sub ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant))))))))) ) ”
  &&  “ (fp32_isFinite (fp32_of_real ((0.0)%R)) ) ”
) \/
(
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (lower: (@list PointF)) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (lower_n: Z) (k: Z)  `(Inhabited PointF) (PreH1 : (k > lower_n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i <= (n - 2 ))) (PreH6 : (2 <= lower_n)) (PreH7 : (lower_n <= k)) (PreH8 : (k < (2 * n ))) (PreH9 : (lower_n = ((@Zlength PointF) (lower)))) (PreH10 : (lower = ((@sublist PointF) (0) (lower_n) (((@sublist PointF) (0) (k) (hull_all)))))) (PreH11 : (((@Zlength PointF) (sorted)) = n)) (PreH12 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH13 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH14 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH15 : (pointf_xy_sorted sorted )) (PreH16 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH17 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH18 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH19 : (pointf_upper_pop_inv sorted lower before ((@sublist PointF) (0) (k) (hull_all)) i k lower_n )) (PreH20 : (lower_n <= ((@Zlength PointF) (before)))) (PreH21 : (lower_n <= n)) (PreH22 : (((@Zlength PointF) (before)) <= (lower_n + (n - (i + 1 ) ) ))) (PreH23 : ((1 <= (i + 1 )) -> (((@Zlength PointF) (before)) < (2 * n )))) (PreH24 : (((i + 1 ) <= 0) -> (lower_n < ((@Zlength PointF) (before))))),
  (PointFArray.full hull (2 * n ) hull_all )
  **  (PointFArray.full pts n sorted )
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lower_n" ) )) # Int  |-> lower_n)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ (fp32_isFinite (fp32_sub ((fp32_mul ((fp32_sub ((pointf_get_x ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant)))))) ((fp32_sub ((pointf_get_y ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant)))))))) ((fp32_mul ((fp32_sub ((pointf_get_y ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant)))))) ((fp32_sub ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant))))))))) ) ”
  &&  “ (fp32_isFinite (fp32_of_real ((0.0)%R)) ) ”
).

Definition andrew_build_from_sorted_safety_wit_37_split_goal_1 :=
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (lower: (@list PointF)) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (lower_n: Z) (k: Z)  `(Inhabited PointF) (PreH1 : (k > lower_n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i <= (n - 2 ))) (PreH6 : (2 <= lower_n)) (PreH7 : (lower_n <= k)) (PreH8 : (k < (2 * n ))) (PreH9 : (lower_n = ((@Zlength PointF) (lower)))) (PreH10 : (lower = ((@sublist PointF) (0) (lower_n) (((@sublist PointF) (0) (k) (hull_all)))))) (PreH11 : (((@Zlength PointF) (sorted)) = n)) (PreH12 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH13 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH14 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH15 : (pointf_xy_sorted sorted )) (PreH16 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH17 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH18 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH19 : (pointf_upper_pop_inv sorted lower before ((@sublist PointF) (0) (k) (hull_all)) i k lower_n )) (PreH20 : (lower_n <= ((@Zlength PointF) (before)))) (PreH21 : (lower_n <= n)) (PreH22 : (((@Zlength PointF) (before)) <= (lower_n + (n - (i + 1 ) ) ))) (PreH23 : ((1 <= (i + 1 )) -> (((@Zlength PointF) (before)) < (2 * n )))) (PreH24 : (((i + 1 ) <= 0) -> (lower_n < ((@Zlength PointF) (before))))),
  (PointFArray.full hull (2 * n ) hull_all )
  **  (PointFArray.full pts n sorted )
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lower_n" ) )) # Int  |-> lower_n)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ (fp32_isFinite (fp32_sub ((fp32_mul ((fp32_sub ((pointf_get_x ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant)))))) ((fp32_sub ((pointf_get_y ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant)))))))) ((fp32_mul ((fp32_sub ((pointf_get_y ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant)))))) ((fp32_sub ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant))))))))) ) ”
.

Definition andrew_build_from_sorted_safety_wit_37_split_goal_2 :=
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (lower: (@list PointF)) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (lower_n: Z) (k: Z)  (PreH1 : (k > lower_n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i <= (n - 2 ))) (PreH6 : (2 <= lower_n)) (PreH7 : (lower_n <= k)) (PreH8 : (k < (2 * n ))) (PreH9 : (lower_n = ((@Zlength PointF) (lower)))) (PreH10 : (lower = ((@sublist PointF) (0) (lower_n) (((@sublist PointF) (0) (k) (hull_all)))))) (PreH11 : (((@Zlength PointF) (sorted)) = n)) (PreH12 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH13 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH14 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH15 : (pointf_xy_sorted sorted )) (PreH16 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH17 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH18 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH19 : (pointf_upper_pop_inv sorted lower before ((@sublist PointF) (0) (k) (hull_all)) i k lower_n )) (PreH20 : (lower_n <= ((@Zlength PointF) (before)))) (PreH21 : (lower_n <= n)) (PreH22 : (((@Zlength PointF) (before)) <= (lower_n + (n - (i + 1 ) ) ))) (PreH23 : ((1 <= (i + 1 )) -> (((@Zlength PointF) (before)) < (2 * n )))) (PreH24 : (((i + 1 ) <= 0) -> (lower_n < ((@Zlength PointF) (before))))),
  (PointFArray.full hull (2 * n ) hull_all )
  **  (PointFArray.full pts n sorted )
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lower_n" ) )) # Int  |-> lower_n)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ (fp32_isFinite (fp32_of_real ((0.0)%R)) ) ”
.

Definition andrew_build_from_sorted_safety_wit_38 :=
(
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (lower: (@list PointF)) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (lower_n: Z) (k: Z)  `(Inhabited PointF) (PreH1 : (k > lower_n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i <= (n - 2 ))) (PreH6 : (2 <= lower_n)) (PreH7 : (lower_n <= k)) (PreH8 : (k < (2 * n ))) (PreH9 : (lower_n = ((@Zlength PointF) (lower)))) (PreH10 : (lower = ((@sublist PointF) (0) (lower_n) (((@sublist PointF) (0) (k) (hull_all)))))) (PreH11 : (((@Zlength PointF) (sorted)) = n)) (PreH12 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH13 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH14 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH15 : (pointf_xy_sorted sorted )) (PreH16 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH17 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH18 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH19 : (pointf_upper_pop_inv sorted lower before ((@sublist PointF) (0) (k) (hull_all)) i k lower_n )) (PreH20 : (lower_n <= ((@Zlength PointF) (before)))) (PreH21 : (lower_n <= n)) (PreH22 : (((@Zlength PointF) (before)) <= (lower_n + (n - (i + 1 ) ) ))) (PreH23 : ((1 <= (i + 1 )) -> (((@Zlength PointF) (before)) < (2 * n )))) (PreH24 : (((i + 1 ) <= 0) -> (lower_n < ((@Zlength PointF) (before))))),
  (PointFArray.full hull (2 * n ) hull_all )
  **  (PointFArray.full pts n sorted )
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lower_n" ) )) # Int  |-> lower_n)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ (fp32_isFinite (fp32_sub ((fp32_mul ((fp32_sub ((pointf_get_x ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant)))))) ((fp32_sub ((pointf_get_y ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant)))))))) ((fp32_mul ((fp32_sub ((pointf_get_y ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant)))))) ((fp32_sub ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant))))))))) ) ”
) \/
(
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (lower: (@list PointF)) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (lower_n: Z) (k: Z)  `(Inhabited PointF) (PreH1 : (k > lower_n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i <= (n - 2 ))) (PreH6 : (2 <= lower_n)) (PreH7 : (lower_n <= k)) (PreH8 : (k < (2 * n ))) (PreH9 : (lower_n = ((@Zlength PointF) (lower)))) (PreH10 : (lower = ((@sublist PointF) (0) (lower_n) (((@sublist PointF) (0) (k) (hull_all)))))) (PreH11 : (((@Zlength PointF) (sorted)) = n)) (PreH12 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH13 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH14 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH15 : (pointf_xy_sorted sorted )) (PreH16 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH17 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH18 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH19 : (pointf_upper_pop_inv sorted lower before ((@sublist PointF) (0) (k) (hull_all)) i k lower_n )) (PreH20 : (lower_n <= ((@Zlength PointF) (before)))) (PreH21 : (lower_n <= n)) (PreH22 : (((@Zlength PointF) (before)) <= (lower_n + (n - (i + 1 ) ) ))) (PreH23 : ((1 <= (i + 1 )) -> (((@Zlength PointF) (before)) < (2 * n )))) (PreH24 : (((i + 1 ) <= 0) -> (lower_n < ((@Zlength PointF) (before))))),
  (PointFArray.full hull (2 * n ) hull_all )
  **  (PointFArray.full pts n sorted )
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lower_n" ) )) # Int  |-> lower_n)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ (fp32_isFinite (fp32_sub ((fp32_mul ((fp32_sub ((pointf_get_x ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant)))))) ((fp32_sub ((pointf_get_y ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant)))))))) ((fp32_mul ((fp32_sub ((pointf_get_y ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant)))))) ((fp32_sub ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant))))))))) ) ”
).

Definition andrew_build_from_sorted_safety_wit_38_split_goal_1 :=
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (lower: (@list PointF)) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (lower_n: Z) (k: Z)  `(Inhabited PointF) (PreH1 : (k > lower_n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i <= (n - 2 ))) (PreH6 : (2 <= lower_n)) (PreH7 : (lower_n <= k)) (PreH8 : (k < (2 * n ))) (PreH9 : (lower_n = ((@Zlength PointF) (lower)))) (PreH10 : (lower = ((@sublist PointF) (0) (lower_n) (((@sublist PointF) (0) (k) (hull_all)))))) (PreH11 : (((@Zlength PointF) (sorted)) = n)) (PreH12 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH13 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH14 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH15 : (pointf_xy_sorted sorted )) (PreH16 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH17 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH18 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH19 : (pointf_upper_pop_inv sorted lower before ((@sublist PointF) (0) (k) (hull_all)) i k lower_n )) (PreH20 : (lower_n <= ((@Zlength PointF) (before)))) (PreH21 : (lower_n <= n)) (PreH22 : (((@Zlength PointF) (before)) <= (lower_n + (n - (i + 1 ) ) ))) (PreH23 : ((1 <= (i + 1 )) -> (((@Zlength PointF) (before)) < (2 * n )))) (PreH24 : (((i + 1 ) <= 0) -> (lower_n < ((@Zlength PointF) (before))))),
  (PointFArray.full hull (2 * n ) hull_all )
  **  (PointFArray.full pts n sorted )
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lower_n" ) )) # Int  |-> lower_n)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ (fp32_isFinite (fp32_sub ((fp32_mul ((fp32_sub ((pointf_get_x ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant)))))) ((fp32_sub ((pointf_get_y ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant)))))))) ((fp32_mul ((fp32_sub ((pointf_get_y ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant)))))) ((fp32_sub ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant))))))))) ) ”
.

Definition andrew_build_from_sorted_safety_wit_39 :=
(
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (lower: (@list PointF)) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (lower_n: Z) (k: Z)  `(Inhabited PointF) (PreH1 : (k > lower_n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i <= (n - 2 ))) (PreH6 : (2 <= lower_n)) (PreH7 : (lower_n <= k)) (PreH8 : (k < (2 * n ))) (PreH9 : (lower_n = ((@Zlength PointF) (lower)))) (PreH10 : (lower = ((@sublist PointF) (0) (lower_n) (((@sublist PointF) (0) (k) (hull_all)))))) (PreH11 : (((@Zlength PointF) (sorted)) = n)) (PreH12 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH13 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH14 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH15 : (pointf_xy_sorted sorted )) (PreH16 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH17 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH18 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH19 : (pointf_upper_pop_inv sorted lower before ((@sublist PointF) (0) (k) (hull_all)) i k lower_n )) (PreH20 : (lower_n <= ((@Zlength PointF) (before)))) (PreH21 : (lower_n <= n)) (PreH22 : (((@Zlength PointF) (before)) <= (lower_n + (n - (i + 1 ) ) ))) (PreH23 : ((1 <= (i + 1 )) -> (((@Zlength PointF) (before)) < (2 * n )))) (PreH24 : (((i + 1 ) <= 0) -> (lower_n < ((@Zlength PointF) (before))))),
  (PointFArray.full hull (2 * n ) hull_all )
  **  (PointFArray.full pts n sorted )
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lower_n" ) )) # Int  |-> lower_n)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant)))))) ((fp32_sub ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant))))))) ) ”
) \/
(
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (lower: (@list PointF)) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (lower_n: Z) (k: Z)  `(Inhabited PointF) (PreH1 : (k > lower_n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i <= (n - 2 ))) (PreH6 : (2 <= lower_n)) (PreH7 : (lower_n <= k)) (PreH8 : (k < (2 * n ))) (PreH9 : (lower_n = ((@Zlength PointF) (lower)))) (PreH10 : (lower = ((@sublist PointF) (0) (lower_n) (((@sublist PointF) (0) (k) (hull_all)))))) (PreH11 : (((@Zlength PointF) (sorted)) = n)) (PreH12 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH13 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH14 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH15 : (pointf_xy_sorted sorted )) (PreH16 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH17 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH18 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH19 : (pointf_upper_pop_inv sorted lower before ((@sublist PointF) (0) (k) (hull_all)) i k lower_n )) (PreH20 : (lower_n <= ((@Zlength PointF) (before)))) (PreH21 : (lower_n <= n)) (PreH22 : (((@Zlength PointF) (before)) <= (lower_n + (n - (i + 1 ) ) ))) (PreH23 : ((1 <= (i + 1 )) -> (((@Zlength PointF) (before)) < (2 * n )))) (PreH24 : (((i + 1 ) <= 0) -> (lower_n < ((@Zlength PointF) (before))))),
  (PointFArray.full hull (2 * n ) hull_all )
  **  (PointFArray.full pts n sorted )
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lower_n" ) )) # Int  |-> lower_n)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant)))))) ((fp32_sub ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant))))))) ) ”
).

Definition andrew_build_from_sorted_safety_wit_39_split_goal_1 :=
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (lower: (@list PointF)) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (lower_n: Z) (k: Z)  `(Inhabited PointF) (PreH1 : (k > lower_n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i <= (n - 2 ))) (PreH6 : (2 <= lower_n)) (PreH7 : (lower_n <= k)) (PreH8 : (k < (2 * n ))) (PreH9 : (lower_n = ((@Zlength PointF) (lower)))) (PreH10 : (lower = ((@sublist PointF) (0) (lower_n) (((@sublist PointF) (0) (k) (hull_all)))))) (PreH11 : (((@Zlength PointF) (sorted)) = n)) (PreH12 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH13 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH14 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH15 : (pointf_xy_sorted sorted )) (PreH16 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH17 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH18 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH19 : (pointf_upper_pop_inv sorted lower before ((@sublist PointF) (0) (k) (hull_all)) i k lower_n )) (PreH20 : (lower_n <= ((@Zlength PointF) (before)))) (PreH21 : (lower_n <= n)) (PreH22 : (((@Zlength PointF) (before)) <= (lower_n + (n - (i + 1 ) ) ))) (PreH23 : ((1 <= (i + 1 )) -> (((@Zlength PointF) (before)) < (2 * n )))) (PreH24 : (((i + 1 ) <= 0) -> (lower_n < ((@Zlength PointF) (before))))),
  (PointFArray.full hull (2 * n ) hull_all )
  **  (PointFArray.full pts n sorted )
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lower_n" ) )) # Int  |-> lower_n)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant)))))) ((fp32_sub ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant))))))) ) ”
.

Definition andrew_build_from_sorted_safety_wit_40 :=
(
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (lower: (@list PointF)) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (lower_n: Z) (k: Z)  `(Inhabited PointF) (PreH1 : (k > lower_n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i <= (n - 2 ))) (PreH6 : (2 <= lower_n)) (PreH7 : (lower_n <= k)) (PreH8 : (k < (2 * n ))) (PreH9 : (lower_n = ((@Zlength PointF) (lower)))) (PreH10 : (lower = ((@sublist PointF) (0) (lower_n) (((@sublist PointF) (0) (k) (hull_all)))))) (PreH11 : (((@Zlength PointF) (sorted)) = n)) (PreH12 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH13 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH14 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH15 : (pointf_xy_sorted sorted )) (PreH16 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH17 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH18 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH19 : (pointf_upper_pop_inv sorted lower before ((@sublist PointF) (0) (k) (hull_all)) i k lower_n )) (PreH20 : (lower_n <= ((@Zlength PointF) (before)))) (PreH21 : (lower_n <= n)) (PreH22 : (((@Zlength PointF) (before)) <= (lower_n + (n - (i + 1 ) ) ))) (PreH23 : ((1 <= (i + 1 )) -> (((@Zlength PointF) (before)) < (2 * n )))) (PreH24 : (((i + 1 ) <= 0) -> (lower_n < ((@Zlength PointF) (before))))),
  (PointFArray.full hull (2 * n ) hull_all )
  **  (PointFArray.full pts n sorted )
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lower_n" ) )) # Int  |-> lower_n)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ (fp32_isFinite (fp32_sub ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant))))) ) ”
) \/
(
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (lower: (@list PointF)) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (lower_n: Z) (k: Z)  `(Inhabited PointF) (PreH1 : (k > lower_n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i <= (n - 2 ))) (PreH6 : (2 <= lower_n)) (PreH7 : (lower_n <= k)) (PreH8 : (k < (2 * n ))) (PreH9 : (lower_n = ((@Zlength PointF) (lower)))) (PreH10 : (lower = ((@sublist PointF) (0) (lower_n) (((@sublist PointF) (0) (k) (hull_all)))))) (PreH11 : (((@Zlength PointF) (sorted)) = n)) (PreH12 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH13 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH14 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH15 : (pointf_xy_sorted sorted )) (PreH16 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH17 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH18 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH19 : (pointf_upper_pop_inv sorted lower before ((@sublist PointF) (0) (k) (hull_all)) i k lower_n )) (PreH20 : (lower_n <= ((@Zlength PointF) (before)))) (PreH21 : (lower_n <= n)) (PreH22 : (((@Zlength PointF) (before)) <= (lower_n + (n - (i + 1 ) ) ))) (PreH23 : ((1 <= (i + 1 )) -> (((@Zlength PointF) (before)) < (2 * n )))) (PreH24 : (((i + 1 ) <= 0) -> (lower_n < ((@Zlength PointF) (before))))),
  (PointFArray.full hull (2 * n ) hull_all )
  **  (PointFArray.full pts n sorted )
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lower_n" ) )) # Int  |-> lower_n)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ (fp32_isFinite (fp32_sub ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant))))) ) ”
).

Definition andrew_build_from_sorted_safety_wit_40_split_goal_1 :=
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (lower: (@list PointF)) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (lower_n: Z) (k: Z)  `(Inhabited PointF) (PreH1 : (k > lower_n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i <= (n - 2 ))) (PreH6 : (2 <= lower_n)) (PreH7 : (lower_n <= k)) (PreH8 : (k < (2 * n ))) (PreH9 : (lower_n = ((@Zlength PointF) (lower)))) (PreH10 : (lower = ((@sublist PointF) (0) (lower_n) (((@sublist PointF) (0) (k) (hull_all)))))) (PreH11 : (((@Zlength PointF) (sorted)) = n)) (PreH12 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH13 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH14 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH15 : (pointf_xy_sorted sorted )) (PreH16 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH17 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH18 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH19 : (pointf_upper_pop_inv sorted lower before ((@sublist PointF) (0) (k) (hull_all)) i k lower_n )) (PreH20 : (lower_n <= ((@Zlength PointF) (before)))) (PreH21 : (lower_n <= n)) (PreH22 : (((@Zlength PointF) (before)) <= (lower_n + (n - (i + 1 ) ) ))) (PreH23 : ((1 <= (i + 1 )) -> (((@Zlength PointF) (before)) < (2 * n )))) (PreH24 : (((i + 1 ) <= 0) -> (lower_n < ((@Zlength PointF) (before))))),
  (PointFArray.full hull (2 * n ) hull_all )
  **  (PointFArray.full pts n sorted )
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lower_n" ) )) # Int  |-> lower_n)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ (fp32_isFinite (fp32_sub ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant))))) ) ”
.

Definition andrew_build_from_sorted_safety_wit_41 :=
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (lower: (@list PointF)) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (lower_n: Z) (k: Z)  (PreH1 : (k > lower_n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i <= (n - 2 ))) (PreH6 : (2 <= lower_n)) (PreH7 : (lower_n <= k)) (PreH8 : (k < (2 * n ))) (PreH9 : (lower_n = ((@Zlength PointF) (lower)))) (PreH10 : (lower = ((@sublist PointF) (0) (lower_n) (((@sublist PointF) (0) (k) (hull_all)))))) (PreH11 : (((@Zlength PointF) (sorted)) = n)) (PreH12 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH13 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH14 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH15 : (pointf_xy_sorted sorted )) (PreH16 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH17 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH18 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH19 : (pointf_upper_pop_inv sorted lower before ((@sublist PointF) (0) (k) (hull_all)) i k lower_n )) (PreH20 : (lower_n <= ((@Zlength PointF) (before)))) (PreH21 : (lower_n <= n)) (PreH22 : (((@Zlength PointF) (before)) <= (lower_n + (n - (i + 1 ) ) ))) (PreH23 : ((1 <= (i + 1 )) -> (((@Zlength PointF) (before)) < (2 * n )))) (PreH24 : (((i + 1 ) <= 0) -> (lower_n < ((@Zlength PointF) (before))))),
  (PointFArray.full pts n sorted )
  **  (PointFArray.full hull (2 * n ) hull_all )
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lower_n" ) )) # Int  |-> lower_n)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ ((k - 2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k - 2 )) ”
.

Definition andrew_build_from_sorted_safety_wit_42 :=
(
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (lower: (@list PointF)) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (lower_n: Z) (k: Z)  `(Inhabited PointF) (PreH1 : (k > lower_n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i <= (n - 2 ))) (PreH6 : (2 <= lower_n)) (PreH7 : (lower_n <= k)) (PreH8 : (k < (2 * n ))) (PreH9 : (lower_n = ((@Zlength PointF) (lower)))) (PreH10 : (lower = ((@sublist PointF) (0) (lower_n) (((@sublist PointF) (0) (k) (hull_all)))))) (PreH11 : (((@Zlength PointF) (sorted)) = n)) (PreH12 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH13 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH14 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH15 : (pointf_xy_sorted sorted )) (PreH16 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH17 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH18 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH19 : (pointf_upper_pop_inv sorted lower before ((@sublist PointF) (0) (k) (hull_all)) i k lower_n )) (PreH20 : (lower_n <= ((@Zlength PointF) (before)))) (PreH21 : (lower_n <= n)) (PreH22 : (((@Zlength PointF) (before)) <= (lower_n + (n - (i + 1 ) ) ))) (PreH23 : ((1 <= (i + 1 )) -> (((@Zlength PointF) (before)) < (2 * n )))) (PreH24 : (((i + 1 ) <= 0) -> (lower_n < ((@Zlength PointF) (before))))),
  (PointFArray.full hull (2 * n ) hull_all )
  **  (PointFArray.full pts n sorted )
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lower_n" ) )) # Int  |-> lower_n)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ (fp32_isFinite (fp32_sub ((pointf_get_y ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant))))) ) ”
) \/
(
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (lower: (@list PointF)) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (lower_n: Z) (k: Z)  `(Inhabited PointF) (PreH1 : (k > lower_n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i <= (n - 2 ))) (PreH6 : (2 <= lower_n)) (PreH7 : (lower_n <= k)) (PreH8 : (k < (2 * n ))) (PreH9 : (lower_n = ((@Zlength PointF) (lower)))) (PreH10 : (lower = ((@sublist PointF) (0) (lower_n) (((@sublist PointF) (0) (k) (hull_all)))))) (PreH11 : (((@Zlength PointF) (sorted)) = n)) (PreH12 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH13 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH14 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH15 : (pointf_xy_sorted sorted )) (PreH16 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH17 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH18 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH19 : (pointf_upper_pop_inv sorted lower before ((@sublist PointF) (0) (k) (hull_all)) i k lower_n )) (PreH20 : (lower_n <= ((@Zlength PointF) (before)))) (PreH21 : (lower_n <= n)) (PreH22 : (((@Zlength PointF) (before)) <= (lower_n + (n - (i + 1 ) ) ))) (PreH23 : ((1 <= (i + 1 )) -> (((@Zlength PointF) (before)) < (2 * n )))) (PreH24 : (((i + 1 ) <= 0) -> (lower_n < ((@Zlength PointF) (before))))),
  (PointFArray.full hull (2 * n ) hull_all )
  **  (PointFArray.full pts n sorted )
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lower_n" ) )) # Int  |-> lower_n)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ (fp32_isFinite (fp32_sub ((pointf_get_y ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant))))) ) ”
).

Definition andrew_build_from_sorted_safety_wit_42_split_goal_1 :=
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (lower: (@list PointF)) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (lower_n: Z) (k: Z)  `(Inhabited PointF) (PreH1 : (k > lower_n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i <= (n - 2 ))) (PreH6 : (2 <= lower_n)) (PreH7 : (lower_n <= k)) (PreH8 : (k < (2 * n ))) (PreH9 : (lower_n = ((@Zlength PointF) (lower)))) (PreH10 : (lower = ((@sublist PointF) (0) (lower_n) (((@sublist PointF) (0) (k) (hull_all)))))) (PreH11 : (((@Zlength PointF) (sorted)) = n)) (PreH12 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH13 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH14 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH15 : (pointf_xy_sorted sorted )) (PreH16 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH17 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH18 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH19 : (pointf_upper_pop_inv sorted lower before ((@sublist PointF) (0) (k) (hull_all)) i k lower_n )) (PreH20 : (lower_n <= ((@Zlength PointF) (before)))) (PreH21 : (lower_n <= n)) (PreH22 : (((@Zlength PointF) (before)) <= (lower_n + (n - (i + 1 ) ) ))) (PreH23 : ((1 <= (i + 1 )) -> (((@Zlength PointF) (before)) < (2 * n )))) (PreH24 : (((i + 1 ) <= 0) -> (lower_n < ((@Zlength PointF) (before))))),
  (PointFArray.full hull (2 * n ) hull_all )
  **  (PointFArray.full pts n sorted )
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lower_n" ) )) # Int  |-> lower_n)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ (fp32_isFinite (fp32_sub ((pointf_get_y ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant))))) ) ”
.

Definition andrew_build_from_sorted_safety_wit_43 :=
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (lower: (@list PointF)) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (lower_n: Z) (k: Z)  (PreH1 : (k > lower_n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i <= (n - 2 ))) (PreH6 : (2 <= lower_n)) (PreH7 : (lower_n <= k)) (PreH8 : (k < (2 * n ))) (PreH9 : (lower_n = ((@Zlength PointF) (lower)))) (PreH10 : (lower = ((@sublist PointF) (0) (lower_n) (((@sublist PointF) (0) (k) (hull_all)))))) (PreH11 : (((@Zlength PointF) (sorted)) = n)) (PreH12 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH13 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH14 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH15 : (pointf_xy_sorted sorted )) (PreH16 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH17 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH18 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH19 : (pointf_upper_pop_inv sorted lower before ((@sublist PointF) (0) (k) (hull_all)) i k lower_n )) (PreH20 : (lower_n <= ((@Zlength PointF) (before)))) (PreH21 : (lower_n <= n)) (PreH22 : (((@Zlength PointF) (before)) <= (lower_n + (n - (i + 1 ) ) ))) (PreH23 : ((1 <= (i + 1 )) -> (((@Zlength PointF) (before)) < (2 * n )))) (PreH24 : (((i + 1 ) <= 0) -> (lower_n < ((@Zlength PointF) (before))))),
  (PointFArray.full hull (2 * n ) hull_all )
  **  (PointFArray.full pts n sorted )
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lower_n" ) )) # Int  |-> lower_n)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ ((k - 2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k - 2 )) ”
.

Definition andrew_build_from_sorted_safety_wit_44 :=
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (lower: (@list PointF)) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (lower_n: Z) (k: Z)  (PreH1 : (k > lower_n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i <= (n - 2 ))) (PreH6 : (2 <= lower_n)) (PreH7 : (lower_n <= k)) (PreH8 : (k < (2 * n ))) (PreH9 : (lower_n = ((@Zlength PointF) (lower)))) (PreH10 : (lower = ((@sublist PointF) (0) (lower_n) (((@sublist PointF) (0) (k) (hull_all)))))) (PreH11 : (((@Zlength PointF) (sorted)) = n)) (PreH12 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH13 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH14 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH15 : (pointf_xy_sorted sorted )) (PreH16 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH17 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH18 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH19 : (pointf_upper_pop_inv sorted lower before ((@sublist PointF) (0) (k) (hull_all)) i k lower_n )) (PreH20 : (lower_n <= ((@Zlength PointF) (before)))) (PreH21 : (lower_n <= n)) (PreH22 : (((@Zlength PointF) (before)) <= (lower_n + (n - (i + 1 ) ) ))) (PreH23 : ((1 <= (i + 1 )) -> (((@Zlength PointF) (before)) < (2 * n )))) (PreH24 : (((i + 1 ) <= 0) -> (lower_n < ((@Zlength PointF) (before))))),
  (PointFArray.full hull (2 * n ) hull_all )
  **  (PointFArray.full pts n sorted )
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lower_n" ) )) # Int  |-> lower_n)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ ((k - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k - 1 )) ”
.

Definition andrew_build_from_sorted_safety_wit_45 :=
(
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (lower: (@list PointF)) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (lower_n: Z) (k: Z)  `(Inhabited PointF) (PreH1 : (k > lower_n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i <= (n - 2 ))) (PreH6 : (2 <= lower_n)) (PreH7 : (lower_n <= k)) (PreH8 : (k < (2 * n ))) (PreH9 : (lower_n = ((@Zlength PointF) (lower)))) (PreH10 : (lower = ((@sublist PointF) (0) (lower_n) (((@sublist PointF) (0) (k) (hull_all)))))) (PreH11 : (((@Zlength PointF) (sorted)) = n)) (PreH12 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH13 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH14 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH15 : (pointf_xy_sorted sorted )) (PreH16 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH17 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH18 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH19 : (pointf_upper_pop_inv sorted lower before ((@sublist PointF) (0) (k) (hull_all)) i k lower_n )) (PreH20 : (lower_n <= ((@Zlength PointF) (before)))) (PreH21 : (lower_n <= n)) (PreH22 : (((@Zlength PointF) (before)) <= (lower_n + (n - (i + 1 ) ) ))) (PreH23 : ((1 <= (i + 1 )) -> (((@Zlength PointF) (before)) < (2 * n )))) (PreH24 : (((i + 1 ) <= 0) -> (lower_n < ((@Zlength PointF) (before))))),
  (PointFArray.full hull (2 * n ) hull_all )
  **  (PointFArray.full pts n sorted )
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lower_n" ) )) # Int  |-> lower_n)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant)))))) ((fp32_sub ((pointf_get_y ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant))))))) ) ”
) \/
(
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (lower: (@list PointF)) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (lower_n: Z) (k: Z)  `(Inhabited PointF) (PreH1 : (k > lower_n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i <= (n - 2 ))) (PreH6 : (2 <= lower_n)) (PreH7 : (lower_n <= k)) (PreH8 : (k < (2 * n ))) (PreH9 : (lower_n = ((@Zlength PointF) (lower)))) (PreH10 : (lower = ((@sublist PointF) (0) (lower_n) (((@sublist PointF) (0) (k) (hull_all)))))) (PreH11 : (((@Zlength PointF) (sorted)) = n)) (PreH12 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH13 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH14 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH15 : (pointf_xy_sorted sorted )) (PreH16 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH17 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH18 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH19 : (pointf_upper_pop_inv sorted lower before ((@sublist PointF) (0) (k) (hull_all)) i k lower_n )) (PreH20 : (lower_n <= ((@Zlength PointF) (before)))) (PreH21 : (lower_n <= n)) (PreH22 : (((@Zlength PointF) (before)) <= (lower_n + (n - (i + 1 ) ) ))) (PreH23 : ((1 <= (i + 1 )) -> (((@Zlength PointF) (before)) < (2 * n )))) (PreH24 : (((i + 1 ) <= 0) -> (lower_n < ((@Zlength PointF) (before))))),
  (PointFArray.full hull (2 * n ) hull_all )
  **  (PointFArray.full pts n sorted )
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lower_n" ) )) # Int  |-> lower_n)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant)))))) ((fp32_sub ((pointf_get_y ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant))))))) ) ”
).

Definition andrew_build_from_sorted_safety_wit_45_split_goal_1 :=
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (lower: (@list PointF)) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (lower_n: Z) (k: Z)  `(Inhabited PointF) (PreH1 : (k > lower_n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i <= (n - 2 ))) (PreH6 : (2 <= lower_n)) (PreH7 : (lower_n <= k)) (PreH8 : (k < (2 * n ))) (PreH9 : (lower_n = ((@Zlength PointF) (lower)))) (PreH10 : (lower = ((@sublist PointF) (0) (lower_n) (((@sublist PointF) (0) (k) (hull_all)))))) (PreH11 : (((@Zlength PointF) (sorted)) = n)) (PreH12 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH13 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH14 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH15 : (pointf_xy_sorted sorted )) (PreH16 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH17 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH18 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH19 : (pointf_upper_pop_inv sorted lower before ((@sublist PointF) (0) (k) (hull_all)) i k lower_n )) (PreH20 : (lower_n <= ((@Zlength PointF) (before)))) (PreH21 : (lower_n <= n)) (PreH22 : (((@Zlength PointF) (before)) <= (lower_n + (n - (i + 1 ) ) ))) (PreH23 : ((1 <= (i + 1 )) -> (((@Zlength PointF) (before)) < (2 * n )))) (PreH24 : (((i + 1 ) <= 0) -> (lower_n < ((@Zlength PointF) (before))))),
  (PointFArray.full hull (2 * n ) hull_all )
  **  (PointFArray.full pts n sorted )
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lower_n" ) )) # Int  |-> lower_n)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant)))))) ((fp32_sub ((pointf_get_y ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant))))))) ) ”
.

Definition andrew_build_from_sorted_safety_wit_46 :=
(
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (lower: (@list PointF)) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (lower_n: Z) (k: Z)  `(Inhabited PointF) (PreH1 : (k > lower_n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i <= (n - 2 ))) (PreH6 : (2 <= lower_n)) (PreH7 : (lower_n <= k)) (PreH8 : (k < (2 * n ))) (PreH9 : (lower_n = ((@Zlength PointF) (lower)))) (PreH10 : (lower = ((@sublist PointF) (0) (lower_n) (((@sublist PointF) (0) (k) (hull_all)))))) (PreH11 : (((@Zlength PointF) (sorted)) = n)) (PreH12 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH13 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH14 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH15 : (pointf_xy_sorted sorted )) (PreH16 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH17 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH18 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH19 : (pointf_upper_pop_inv sorted lower before ((@sublist PointF) (0) (k) (hull_all)) i k lower_n )) (PreH20 : (lower_n <= ((@Zlength PointF) (before)))) (PreH21 : (lower_n <= n)) (PreH22 : (((@Zlength PointF) (before)) <= (lower_n + (n - (i + 1 ) ) ))) (PreH23 : ((1 <= (i + 1 )) -> (((@Zlength PointF) (before)) < (2 * n )))) (PreH24 : (((i + 1 ) <= 0) -> (lower_n < ((@Zlength PointF) (before))))),
  (PointFArray.full hull (2 * n ) hull_all )
  **  (PointFArray.full pts n sorted )
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lower_n" ) )) # Int  |-> lower_n)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ (fp32_isFinite (fp32_sub ((pointf_get_y ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant))))) ) ”
) \/
(
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (lower: (@list PointF)) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (lower_n: Z) (k: Z)  `(Inhabited PointF) (PreH1 : (k > lower_n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i <= (n - 2 ))) (PreH6 : (2 <= lower_n)) (PreH7 : (lower_n <= k)) (PreH8 : (k < (2 * n ))) (PreH9 : (lower_n = ((@Zlength PointF) (lower)))) (PreH10 : (lower = ((@sublist PointF) (0) (lower_n) (((@sublist PointF) (0) (k) (hull_all)))))) (PreH11 : (((@Zlength PointF) (sorted)) = n)) (PreH12 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH13 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH14 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH15 : (pointf_xy_sorted sorted )) (PreH16 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH17 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH18 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH19 : (pointf_upper_pop_inv sorted lower before ((@sublist PointF) (0) (k) (hull_all)) i k lower_n )) (PreH20 : (lower_n <= ((@Zlength PointF) (before)))) (PreH21 : (lower_n <= n)) (PreH22 : (((@Zlength PointF) (before)) <= (lower_n + (n - (i + 1 ) ) ))) (PreH23 : ((1 <= (i + 1 )) -> (((@Zlength PointF) (before)) < (2 * n )))) (PreH24 : (((i + 1 ) <= 0) -> (lower_n < ((@Zlength PointF) (before))))),
  (PointFArray.full hull (2 * n ) hull_all )
  **  (PointFArray.full pts n sorted )
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lower_n" ) )) # Int  |-> lower_n)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ (fp32_isFinite (fp32_sub ((pointf_get_y ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant))))) ) ”
).

Definition andrew_build_from_sorted_safety_wit_46_split_goal_1 :=
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (lower: (@list PointF)) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (lower_n: Z) (k: Z)  `(Inhabited PointF) (PreH1 : (k > lower_n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i <= (n - 2 ))) (PreH6 : (2 <= lower_n)) (PreH7 : (lower_n <= k)) (PreH8 : (k < (2 * n ))) (PreH9 : (lower_n = ((@Zlength PointF) (lower)))) (PreH10 : (lower = ((@sublist PointF) (0) (lower_n) (((@sublist PointF) (0) (k) (hull_all)))))) (PreH11 : (((@Zlength PointF) (sorted)) = n)) (PreH12 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH13 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH14 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH15 : (pointf_xy_sorted sorted )) (PreH16 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH17 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH18 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH19 : (pointf_upper_pop_inv sorted lower before ((@sublist PointF) (0) (k) (hull_all)) i k lower_n )) (PreH20 : (lower_n <= ((@Zlength PointF) (before)))) (PreH21 : (lower_n <= n)) (PreH22 : (((@Zlength PointF) (before)) <= (lower_n + (n - (i + 1 ) ) ))) (PreH23 : ((1 <= (i + 1 )) -> (((@Zlength PointF) (before)) < (2 * n )))) (PreH24 : (((i + 1 ) <= 0) -> (lower_n < ((@Zlength PointF) (before))))),
  (PointFArray.full hull (2 * n ) hull_all )
  **  (PointFArray.full pts n sorted )
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lower_n" ) )) # Int  |-> lower_n)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ (fp32_isFinite (fp32_sub ((pointf_get_y ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant))))) ) ”
.

Definition andrew_build_from_sorted_safety_wit_47 :=
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (lower: (@list PointF)) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (lower_n: Z) (k: Z)  (PreH1 : (k > lower_n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i <= (n - 2 ))) (PreH6 : (2 <= lower_n)) (PreH7 : (lower_n <= k)) (PreH8 : (k < (2 * n ))) (PreH9 : (lower_n = ((@Zlength PointF) (lower)))) (PreH10 : (lower = ((@sublist PointF) (0) (lower_n) (((@sublist PointF) (0) (k) (hull_all)))))) (PreH11 : (((@Zlength PointF) (sorted)) = n)) (PreH12 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH13 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH14 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH15 : (pointf_xy_sorted sorted )) (PreH16 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH17 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH18 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH19 : (pointf_upper_pop_inv sorted lower before ((@sublist PointF) (0) (k) (hull_all)) i k lower_n )) (PreH20 : (lower_n <= ((@Zlength PointF) (before)))) (PreH21 : (lower_n <= n)) (PreH22 : (((@Zlength PointF) (before)) <= (lower_n + (n - (i + 1 ) ) ))) (PreH23 : ((1 <= (i + 1 )) -> (((@Zlength PointF) (before)) < (2 * n )))) (PreH24 : (((i + 1 ) <= 0) -> (lower_n < ((@Zlength PointF) (before))))),
  (PointFArray.full pts n sorted )
  **  (PointFArray.full hull (2 * n ) hull_all )
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lower_n" ) )) # Int  |-> lower_n)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ ((k - 2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k - 2 )) ”
.

Definition andrew_build_from_sorted_safety_wit_48 :=
(
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (lower: (@list PointF)) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (lower_n: Z) (k: Z)  `(Inhabited PointF) (PreH1 : (k > lower_n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i <= (n - 2 ))) (PreH6 : (2 <= lower_n)) (PreH7 : (lower_n <= k)) (PreH8 : (k < (2 * n ))) (PreH9 : (lower_n = ((@Zlength PointF) (lower)))) (PreH10 : (lower = ((@sublist PointF) (0) (lower_n) (((@sublist PointF) (0) (k) (hull_all)))))) (PreH11 : (((@Zlength PointF) (sorted)) = n)) (PreH12 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH13 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH14 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH15 : (pointf_xy_sorted sorted )) (PreH16 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH17 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH18 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH19 : (pointf_upper_pop_inv sorted lower before ((@sublist PointF) (0) (k) (hull_all)) i k lower_n )) (PreH20 : (lower_n <= ((@Zlength PointF) (before)))) (PreH21 : (lower_n <= n)) (PreH22 : (((@Zlength PointF) (before)) <= (lower_n + (n - (i + 1 ) ) ))) (PreH23 : ((1 <= (i + 1 )) -> (((@Zlength PointF) (before)) < (2 * n )))) (PreH24 : (((i + 1 ) <= 0) -> (lower_n < ((@Zlength PointF) (before))))),
  (PointFArray.full hull (2 * n ) hull_all )
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lower_n" ) )) # Int  |-> lower_n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (PointFArray.full pts n sorted )
|--
  “ (fp32_isFinite (fp32_sub ((pointf_get_x ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant))))) ) ”
) \/
(
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (lower: (@list PointF)) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (lower_n: Z) (k: Z)  `(Inhabited PointF) (PreH1 : (k > lower_n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i <= (n - 2 ))) (PreH6 : (2 <= lower_n)) (PreH7 : (lower_n <= k)) (PreH8 : (k < (2 * n ))) (PreH9 : (lower_n = ((@Zlength PointF) (lower)))) (PreH10 : (lower = ((@sublist PointF) (0) (lower_n) (((@sublist PointF) (0) (k) (hull_all)))))) (PreH11 : (((@Zlength PointF) (sorted)) = n)) (PreH12 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH13 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH14 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH15 : (pointf_xy_sorted sorted )) (PreH16 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH17 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH18 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH19 : (pointf_upper_pop_inv sorted lower before ((@sublist PointF) (0) (k) (hull_all)) i k lower_n )) (PreH20 : (lower_n <= ((@Zlength PointF) (before)))) (PreH21 : (lower_n <= n)) (PreH22 : (((@Zlength PointF) (before)) <= (lower_n + (n - (i + 1 ) ) ))) (PreH23 : ((1 <= (i + 1 )) -> (((@Zlength PointF) (before)) < (2 * n )))) (PreH24 : (((i + 1 ) <= 0) -> (lower_n < ((@Zlength PointF) (before))))),
  (PointFArray.full hull (2 * n ) hull_all )
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lower_n" ) )) # Int  |-> lower_n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (PointFArray.full pts n sorted )
|--
  “ (fp32_isFinite (fp32_sub ((pointf_get_x ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant))))) ) ”
).

Definition andrew_build_from_sorted_safety_wit_48_split_goal_1 :=
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (lower: (@list PointF)) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (lower_n: Z) (k: Z)  `(Inhabited PointF) (PreH1 : (k > lower_n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i <= (n - 2 ))) (PreH6 : (2 <= lower_n)) (PreH7 : (lower_n <= k)) (PreH8 : (k < (2 * n ))) (PreH9 : (lower_n = ((@Zlength PointF) (lower)))) (PreH10 : (lower = ((@sublist PointF) (0) (lower_n) (((@sublist PointF) (0) (k) (hull_all)))))) (PreH11 : (((@Zlength PointF) (sorted)) = n)) (PreH12 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH13 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH14 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH15 : (pointf_xy_sorted sorted )) (PreH16 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH17 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH18 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH19 : (pointf_upper_pop_inv sorted lower before ((@sublist PointF) (0) (k) (hull_all)) i k lower_n )) (PreH20 : (lower_n <= ((@Zlength PointF) (before)))) (PreH21 : (lower_n <= n)) (PreH22 : (((@Zlength PointF) (before)) <= (lower_n + (n - (i + 1 ) ) ))) (PreH23 : ((1 <= (i + 1 )) -> (((@Zlength PointF) (before)) < (2 * n )))) (PreH24 : (((i + 1 ) <= 0) -> (lower_n < ((@Zlength PointF) (before))))),
  (PointFArray.full hull (2 * n ) hull_all )
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lower_n" ) )) # Int  |-> lower_n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (PointFArray.full pts n sorted )
|--
  “ (fp32_isFinite (fp32_sub ((pointf_get_x ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant))))) ) ”
.

Definition andrew_build_from_sorted_safety_wit_49 :=
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (lower: (@list PointF)) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (lower_n: Z) (k: Z)  (PreH1 : (k > lower_n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i <= (n - 2 ))) (PreH6 : (2 <= lower_n)) (PreH7 : (lower_n <= k)) (PreH8 : (k < (2 * n ))) (PreH9 : (lower_n = ((@Zlength PointF) (lower)))) (PreH10 : (lower = ((@sublist PointF) (0) (lower_n) (((@sublist PointF) (0) (k) (hull_all)))))) (PreH11 : (((@Zlength PointF) (sorted)) = n)) (PreH12 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH13 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH14 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH15 : (pointf_xy_sorted sorted )) (PreH16 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH17 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH18 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH19 : (pointf_upper_pop_inv sorted lower before ((@sublist PointF) (0) (k) (hull_all)) i k lower_n )) (PreH20 : (lower_n <= ((@Zlength PointF) (before)))) (PreH21 : (lower_n <= n)) (PreH22 : (((@Zlength PointF) (before)) <= (lower_n + (n - (i + 1 ) ) ))) (PreH23 : ((1 <= (i + 1 )) -> (((@Zlength PointF) (before)) < (2 * n )))) (PreH24 : (((i + 1 ) <= 0) -> (lower_n < ((@Zlength PointF) (before))))),
  (PointFArray.full hull (2 * n ) hull_all )
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lower_n" ) )) # Int  |-> lower_n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (PointFArray.full pts n sorted )
|--
  “ ((k - 2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k - 2 )) ”
.

Definition andrew_build_from_sorted_safety_wit_50 :=
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (lower: (@list PointF)) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (lower_n: Z) (k: Z)  (PreH1 : (k > lower_n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i <= (n - 2 ))) (PreH6 : (2 <= lower_n)) (PreH7 : (lower_n <= k)) (PreH8 : (k < (2 * n ))) (PreH9 : (lower_n = ((@Zlength PointF) (lower)))) (PreH10 : (lower = ((@sublist PointF) (0) (lower_n) (((@sublist PointF) (0) (k) (hull_all)))))) (PreH11 : (((@Zlength PointF) (sorted)) = n)) (PreH12 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH13 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH14 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH15 : (pointf_xy_sorted sorted )) (PreH16 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH17 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH18 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH19 : (pointf_upper_pop_inv sorted lower before ((@sublist PointF) (0) (k) (hull_all)) i k lower_n )) (PreH20 : (lower_n <= ((@Zlength PointF) (before)))) (PreH21 : (lower_n <= n)) (PreH22 : (((@Zlength PointF) (before)) <= (lower_n + (n - (i + 1 ) ) ))) (PreH23 : ((1 <= (i + 1 )) -> (((@Zlength PointF) (before)) < (2 * n )))) (PreH24 : (((i + 1 ) <= 0) -> (lower_n < ((@Zlength PointF) (before))))),
  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lower_n" ) )) # Int  |-> lower_n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (PointFArray.full pts n sorted )
  **  (PointFArray.full hull (2 * n ) hull_all )
|--
  “ ((k - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k - 1 )) ”
.

Definition andrew_build_from_sorted_safety_wit_51 :=
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (lower: (@list PointF)) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (lower_n: Z) (k: Z)  (PreH1 : (k > lower_n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i <= (n - 2 ))) (PreH6 : (2 <= lower_n)) (PreH7 : (lower_n <= k)) (PreH8 : (k < (2 * n ))) (PreH9 : (lower_n = ((@Zlength PointF) (lower)))) (PreH10 : (lower = ((@sublist PointF) (0) (lower_n) (((@sublist PointF) (0) (k) (hull_all)))))) (PreH11 : (((@Zlength PointF) (sorted)) = n)) (PreH12 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH13 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH14 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH15 : (pointf_xy_sorted sorted )) (PreH16 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH17 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH18 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH19 : (pointf_upper_pop_inv sorted lower before ((@sublist PointF) (0) (k) (hull_all)) i k lower_n )) (PreH20 : (lower_n <= ((@Zlength PointF) (before)))) (PreH21 : (lower_n <= n)) (PreH22 : (((@Zlength PointF) (before)) <= (lower_n + (n - (i + 1 ) ) ))) (PreH23 : ((1 <= (i + 1 )) -> (((@Zlength PointF) (before)) < (2 * n )))) (PreH24 : (((i + 1 ) <= 0) -> (lower_n < ((@Zlength PointF) (before))))),
  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lower_n" ) )) # Int  |-> lower_n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (PointFArray.full pts n sorted )
  **  (PointFArray.full hull (2 * n ) hull_all )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition andrew_build_from_sorted_safety_wit_52 :=
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (lower: (@list PointF)) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (lower_n: Z) (k: Z)  (PreH1 : (k > lower_n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i <= (n - 2 ))) (PreH6 : (2 <= lower_n)) (PreH7 : (lower_n <= k)) (PreH8 : (k < (2 * n ))) (PreH9 : (lower_n = ((@Zlength PointF) (lower)))) (PreH10 : (lower = ((@sublist PointF) (0) (lower_n) (((@sublist PointF) (0) (k) (hull_all)))))) (PreH11 : (((@Zlength PointF) (sorted)) = n)) (PreH12 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH13 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH14 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH15 : (pointf_xy_sorted sorted )) (PreH16 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH17 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH18 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH19 : (pointf_upper_pop_inv sorted lower before ((@sublist PointF) (0) (k) (hull_all)) i k lower_n )) (PreH20 : (lower_n <= ((@Zlength PointF) (before)))) (PreH21 : (lower_n <= n)) (PreH22 : (((@Zlength PointF) (before)) <= (lower_n + (n - (i + 1 ) ) ))) (PreH23 : ((1 <= (i + 1 )) -> (((@Zlength PointF) (before)) < (2 * n )))) (PreH24 : (((i + 1 ) <= 0) -> (lower_n < ((@Zlength PointF) (before))))),
  (PointFArray.full hull (2 * n ) hull_all )
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lower_n" ) )) # Int  |-> lower_n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (PointFArray.full pts n sorted )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition andrew_build_from_sorted_safety_wit_53 :=
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (lower: (@list PointF)) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (lower_n: Z) (k: Z)  (PreH1 : (k > lower_n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i <= (n - 2 ))) (PreH6 : (2 <= lower_n)) (PreH7 : (lower_n <= k)) (PreH8 : (k < (2 * n ))) (PreH9 : (lower_n = ((@Zlength PointF) (lower)))) (PreH10 : (lower = ((@sublist PointF) (0) (lower_n) (((@sublist PointF) (0) (k) (hull_all)))))) (PreH11 : (((@Zlength PointF) (sorted)) = n)) (PreH12 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH13 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH14 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH15 : (pointf_xy_sorted sorted )) (PreH16 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH17 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH18 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH19 : (pointf_upper_pop_inv sorted lower before ((@sublist PointF) (0) (k) (hull_all)) i k lower_n )) (PreH20 : (lower_n <= ((@Zlength PointF) (before)))) (PreH21 : (lower_n <= n)) (PreH22 : (((@Zlength PointF) (before)) <= (lower_n + (n - (i + 1 ) ) ))) (PreH23 : ((1 <= (i + 1 )) -> (((@Zlength PointF) (before)) < (2 * n )))) (PreH24 : (((i + 1 ) <= 0) -> (lower_n < ((@Zlength PointF) (before))))),
  (PointFArray.full pts n sorted )
  **  (PointFArray.full hull (2 * n ) hull_all )
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lower_n" ) )) # Int  |-> lower_n)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition andrew_build_from_sorted_safety_wit_54 :=
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (lower: (@list PointF)) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (lower_n: Z) (k: Z)  (PreH1 : (k > lower_n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i <= (n - 2 ))) (PreH6 : (2 <= lower_n)) (PreH7 : (lower_n <= k)) (PreH8 : (k < (2 * n ))) (PreH9 : (lower_n = ((@Zlength PointF) (lower)))) (PreH10 : (lower = ((@sublist PointF) (0) (lower_n) (((@sublist PointF) (0) (k) (hull_all)))))) (PreH11 : (((@Zlength PointF) (sorted)) = n)) (PreH12 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH13 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH14 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH15 : (pointf_xy_sorted sorted )) (PreH16 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH17 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH18 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH19 : (pointf_upper_pop_inv sorted lower before ((@sublist PointF) (0) (k) (hull_all)) i k lower_n )) (PreH20 : (lower_n <= ((@Zlength PointF) (before)))) (PreH21 : (lower_n <= n)) (PreH22 : (((@Zlength PointF) (before)) <= (lower_n + (n - (i + 1 ) ) ))) (PreH23 : ((1 <= (i + 1 )) -> (((@Zlength PointF) (before)) < (2 * n )))) (PreH24 : (((i + 1 ) <= 0) -> (lower_n < ((@Zlength PointF) (before))))),
  (PointFArray.full hull (2 * n ) hull_all )
  **  (PointFArray.full pts n sorted )
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lower_n" ) )) # Int  |-> lower_n)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition andrew_build_from_sorted_safety_wit_55 :=
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (lower: (@list PointF)) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (lower_n: Z) (k: Z)  (PreH1 : (k > lower_n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i <= (n - 2 ))) (PreH6 : (2 <= lower_n)) (PreH7 : (lower_n <= k)) (PreH8 : (k < (2 * n ))) (PreH9 : (lower_n = ((@Zlength PointF) (lower)))) (PreH10 : (lower = ((@sublist PointF) (0) (lower_n) (((@sublist PointF) (0) (k) (hull_all)))))) (PreH11 : (((@Zlength PointF) (sorted)) = n)) (PreH12 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH13 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH14 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH15 : (pointf_xy_sorted sorted )) (PreH16 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH17 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH18 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH19 : (pointf_upper_pop_inv sorted lower before ((@sublist PointF) (0) (k) (hull_all)) i k lower_n )) (PreH20 : (lower_n <= ((@Zlength PointF) (before)))) (PreH21 : (lower_n <= n)) (PreH22 : (((@Zlength PointF) (before)) <= (lower_n + (n - (i + 1 ) ) ))) (PreH23 : ((1 <= (i + 1 )) -> (((@Zlength PointF) (before)) < (2 * n )))) (PreH24 : (((i + 1 ) <= 0) -> (lower_n < ((@Zlength PointF) (before))))),
  (PointFArray.full hull (2 * n ) hull_all )
  **  (PointFArray.full pts n sorted )
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lower_n" ) )) # Int  |-> lower_n)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition andrew_build_from_sorted_safety_wit_56 :=
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (lower: (@list PointF)) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (lower_n: Z) (k: Z)  (PreH1 : (k > lower_n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i <= (n - 2 ))) (PreH6 : (2 <= lower_n)) (PreH7 : (lower_n <= k)) (PreH8 : (k < (2 * n ))) (PreH9 : (lower_n = ((@Zlength PointF) (lower)))) (PreH10 : (lower = ((@sublist PointF) (0) (lower_n) (((@sublist PointF) (0) (k) (hull_all)))))) (PreH11 : (((@Zlength PointF) (sorted)) = n)) (PreH12 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH13 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH14 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH15 : (pointf_xy_sorted sorted )) (PreH16 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH17 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH18 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH19 : (pointf_upper_pop_inv sorted lower before ((@sublist PointF) (0) (k) (hull_all)) i k lower_n )) (PreH20 : (lower_n <= ((@Zlength PointF) (before)))) (PreH21 : (lower_n <= n)) (PreH22 : (((@Zlength PointF) (before)) <= (lower_n + (n - (i + 1 ) ) ))) (PreH23 : ((1 <= (i + 1 )) -> (((@Zlength PointF) (before)) < (2 * n )))) (PreH24 : (((i + 1 ) <= 0) -> (lower_n < ((@Zlength PointF) (before))))),
  (PointFArray.full pts n sorted )
  **  (PointFArray.full hull (2 * n ) hull_all )
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lower_n" ) )) # Int  |-> lower_n)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition andrew_build_from_sorted_safety_wit_57 :=
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (lower: (@list PointF)) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (lower_n: Z) (k: Z)  `(Inhabited PointF) (PreH1 : (fp32_le (fp32_sub ((fp32_mul ((fp32_sub ((pointf_get_x ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant)))))) ((fp32_sub ((pointf_get_y ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant)))))))) ((fp32_mul ((fp32_sub ((pointf_get_y ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant)))))) ((fp32_sub ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant))))))))) (fp32_of_real ((0.0)%R)) )) (PreH2 : (k > lower_n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (0 <= i)) (PreH6 : (i <= (n - 2 ))) (PreH7 : (2 <= lower_n)) (PreH8 : (lower_n <= k)) (PreH9 : (k < (2 * n ))) (PreH10 : (lower_n = ((@Zlength PointF) (lower)))) (PreH11 : (lower = ((@sublist PointF) (0) (lower_n) (((@sublist PointF) (0) (k) (hull_all)))))) (PreH12 : (((@Zlength PointF) (sorted)) = n)) (PreH13 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH14 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH15 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH16 : (pointf_xy_sorted sorted )) (PreH17 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH18 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH19 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH20 : (pointf_upper_pop_inv sorted lower before ((@sublist PointF) (0) (k) (hull_all)) i k lower_n )) (PreH21 : (lower_n <= ((@Zlength PointF) (before)))) (PreH22 : (lower_n <= n)) (PreH23 : (((@Zlength PointF) (before)) <= (lower_n + (n - (i + 1 ) ) ))) (PreH24 : ((1 <= (i + 1 )) -> (((@Zlength PointF) (before)) < (2 * n )))) (PreH25 : (((i + 1 ) <= 0) -> (lower_n < ((@Zlength PointF) (before))))),
  (PointFArray.full hull (2 * n ) hull_all )
  **  (PointFArray.full pts n sorted )
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lower_n" ) )) # Int  |-> lower_n)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ ((k - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k - 1 )) ”
.

Definition andrew_build_from_sorted_safety_wit_58 :=
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (lower: (@list PointF)) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (lower_n: Z) (k: Z)  `(Inhabited PointF) (PreH1 : (fp32_le (fp32_sub ((fp32_mul ((fp32_sub ((pointf_get_x ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant)))))) ((fp32_sub ((pointf_get_y ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant)))))))) ((fp32_mul ((fp32_sub ((pointf_get_y ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant)))))) ((fp32_sub ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant))))))))) (fp32_of_real ((0.0)%R)) )) (PreH2 : (k > lower_n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (0 <= i)) (PreH6 : (i <= (n - 2 ))) (PreH7 : (2 <= lower_n)) (PreH8 : (lower_n <= k)) (PreH9 : (k < (2 * n ))) (PreH10 : (lower_n = ((@Zlength PointF) (lower)))) (PreH11 : (lower = ((@sublist PointF) (0) (lower_n) (((@sublist PointF) (0) (k) (hull_all)))))) (PreH12 : (((@Zlength PointF) (sorted)) = n)) (PreH13 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH14 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH15 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH16 : (pointf_xy_sorted sorted )) (PreH17 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH18 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH19 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH20 : (pointf_upper_pop_inv sorted lower before ((@sublist PointF) (0) (k) (hull_all)) i k lower_n )) (PreH21 : (lower_n <= ((@Zlength PointF) (before)))) (PreH22 : (lower_n <= n)) (PreH23 : (((@Zlength PointF) (before)) <= (lower_n + (n - (i + 1 ) ) ))) (PreH24 : ((1 <= (i + 1 )) -> (((@Zlength PointF) (before)) < (2 * n )))) (PreH25 : (((i + 1 ) <= 0) -> (lower_n < ((@Zlength PointF) (before))))),
  (PointFArray.full hull (2 * n ) hull_all )
  **  (PointFArray.full pts n sorted )
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lower_n" ) )) # Int  |-> lower_n)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition andrew_build_from_sorted_safety_wit_59 :=
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (lower: (@list PointF)) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (lower_n: Z) (k: Z)  `(Inhabited PointF) (PreH1 : (k <= lower_n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i <= (n - 2 ))) (PreH6 : (2 <= lower_n)) (PreH7 : (lower_n <= k)) (PreH8 : (k < (2 * n ))) (PreH9 : (lower_n = ((@Zlength PointF) (lower)))) (PreH10 : (lower = ((@sublist PointF) (0) (lower_n) (((@sublist PointF) (0) (k) (hull_all)))))) (PreH11 : (((@Zlength PointF) (sorted)) = n)) (PreH12 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH13 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH14 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH15 : (pointf_xy_sorted sorted )) (PreH16 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH17 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH18 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH19 : (pointf_upper_pop_inv sorted lower before ((@sublist PointF) (0) (k) (hull_all)) i k lower_n )) (PreH20 : (lower_n <= ((@Zlength PointF) (before)))) (PreH21 : (lower_n <= n)) (PreH22 : (((@Zlength PointF) (before)) <= (lower_n + (n - (i + 1 ) ) ))) (PreH23 : ((1 <= (i + 1 )) -> (((@Zlength PointF) (before)) < (2 * n )))) (PreH24 : (((i + 1 ) <= 0) -> (lower_n < ((@Zlength PointF) (before))))),
  (PointFArray.full hull (2 * n ) ((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth k ((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all)) inhabitant)))) ((pointf_get_y ((Znth i sorted inhabitant)))))) (((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all)))) )
  **  (PointFArray.full pts n sorted )
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lower_n" ) )) # Int  |-> lower_n)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ ((k + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition andrew_build_from_sorted_safety_wit_60 :=
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (lower: (@list PointF)) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (lower_n: Z) (k: Z)  `(Inhabited PointF) (PreH1 : (k <= lower_n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i <= (n - 2 ))) (PreH6 : (2 <= lower_n)) (PreH7 : (lower_n <= k)) (PreH8 : (k < (2 * n ))) (PreH9 : (lower_n = ((@Zlength PointF) (lower)))) (PreH10 : (lower = ((@sublist PointF) (0) (lower_n) (((@sublist PointF) (0) (k) (hull_all)))))) (PreH11 : (((@Zlength PointF) (sorted)) = n)) (PreH12 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH13 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH14 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH15 : (pointf_xy_sorted sorted )) (PreH16 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH17 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH18 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH19 : (pointf_upper_pop_inv sorted lower before ((@sublist PointF) (0) (k) (hull_all)) i k lower_n )) (PreH20 : (lower_n <= ((@Zlength PointF) (before)))) (PreH21 : (lower_n <= n)) (PreH22 : (((@Zlength PointF) (before)) <= (lower_n + (n - (i + 1 ) ) ))) (PreH23 : ((1 <= (i + 1 )) -> (((@Zlength PointF) (before)) < (2 * n )))) (PreH24 : (((i + 1 ) <= 0) -> (lower_n < ((@Zlength PointF) (before))))),
  (PointFArray.full hull (2 * n ) ((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth k ((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all)) inhabitant)))) ((pointf_get_y ((Znth i sorted inhabitant)))))) (((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all)))) )
  **  (PointFArray.full pts n sorted )
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lower_n" ) )) # Int  |-> lower_n)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition andrew_build_from_sorted_safety_wit_61 :=
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (lower: (@list PointF)) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (lower_n: Z) (k: Z)  `(Inhabited PointF) (PreH1 : (fp32_gt (fp32_sub ((fp32_mul ((fp32_sub ((pointf_get_x ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant)))))) ((fp32_sub ((pointf_get_y ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant)))))))) ((fp32_mul ((fp32_sub ((pointf_get_y ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant)))))) ((fp32_sub ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant))))))))) (fp32_of_real ((0.0)%R)) )) (PreH2 : (k > lower_n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (0 <= i)) (PreH6 : (i <= (n - 2 ))) (PreH7 : (2 <= lower_n)) (PreH8 : (lower_n <= k)) (PreH9 : (k < (2 * n ))) (PreH10 : (lower_n = ((@Zlength PointF) (lower)))) (PreH11 : (lower = ((@sublist PointF) (0) (lower_n) (((@sublist PointF) (0) (k) (hull_all)))))) (PreH12 : (((@Zlength PointF) (sorted)) = n)) (PreH13 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH14 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH15 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH16 : (pointf_xy_sorted sorted )) (PreH17 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH18 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH19 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH20 : (pointf_upper_pop_inv sorted lower before ((@sublist PointF) (0) (k) (hull_all)) i k lower_n )) (PreH21 : (lower_n <= ((@Zlength PointF) (before)))) (PreH22 : (lower_n <= n)) (PreH23 : (((@Zlength PointF) (before)) <= (lower_n + (n - (i + 1 ) ) ))) (PreH24 : ((1 <= (i + 1 )) -> (((@Zlength PointF) (before)) < (2 * n )))) (PreH25 : (((i + 1 ) <= 0) -> (lower_n < ((@Zlength PointF) (before))))),
  (PointFArray.full hull (2 * n ) ((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth k ((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all)) inhabitant)))) ((pointf_get_y ((Znth i sorted inhabitant)))))) (((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all)))) )
  **  (PointFArray.full pts n sorted )
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lower_n" ) )) # Int  |-> lower_n)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ ((k + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition andrew_build_from_sorted_safety_wit_62 :=
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (lower: (@list PointF)) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (lower_n: Z) (k: Z)  `(Inhabited PointF) (PreH1 : (fp32_gt (fp32_sub ((fp32_mul ((fp32_sub ((pointf_get_x ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant)))))) ((fp32_sub ((pointf_get_y ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant)))))))) ((fp32_mul ((fp32_sub ((pointf_get_y ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant)))))) ((fp32_sub ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant))))))))) (fp32_of_real ((0.0)%R)) )) (PreH2 : (k > lower_n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (0 <= i)) (PreH6 : (i <= (n - 2 ))) (PreH7 : (2 <= lower_n)) (PreH8 : (lower_n <= k)) (PreH9 : (k < (2 * n ))) (PreH10 : (lower_n = ((@Zlength PointF) (lower)))) (PreH11 : (lower = ((@sublist PointF) (0) (lower_n) (((@sublist PointF) (0) (k) (hull_all)))))) (PreH12 : (((@Zlength PointF) (sorted)) = n)) (PreH13 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH14 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH15 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH16 : (pointf_xy_sorted sorted )) (PreH17 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH18 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH19 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH20 : (pointf_upper_pop_inv sorted lower before ((@sublist PointF) (0) (k) (hull_all)) i k lower_n )) (PreH21 : (lower_n <= ((@Zlength PointF) (before)))) (PreH22 : (lower_n <= n)) (PreH23 : (((@Zlength PointF) (before)) <= (lower_n + (n - (i + 1 ) ) ))) (PreH24 : ((1 <= (i + 1 )) -> (((@Zlength PointF) (before)) < (2 * n )))) (PreH25 : (((i + 1 ) <= 0) -> (lower_n < ((@Zlength PointF) (before))))),
  (PointFArray.full hull (2 * n ) ((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth k ((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all)) inhabitant)))) ((pointf_get_y ((Znth i sorted inhabitant)))))) (((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all)))) )
  **  (PointFArray.full pts n sorted )
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lower_n" ) )) # Int  |-> lower_n)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition andrew_build_from_sorted_safety_wit_63 :=
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (lower: (@list PointF)) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (lower_n: Z) (k: Z)  `(Inhabited PointF) (PreH1 : (k <= lower_n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i <= (n - 2 ))) (PreH6 : (2 <= lower_n)) (PreH7 : (lower_n <= k)) (PreH8 : (k < (2 * n ))) (PreH9 : (lower_n = ((@Zlength PointF) (lower)))) (PreH10 : (lower = ((@sublist PointF) (0) (lower_n) (((@sublist PointF) (0) (k) (hull_all)))))) (PreH11 : (((@Zlength PointF) (sorted)) = n)) (PreH12 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH13 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH14 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH15 : (pointf_xy_sorted sorted )) (PreH16 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH17 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH18 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH19 : (pointf_upper_pop_inv sorted lower before ((@sublist PointF) (0) (k) (hull_all)) i k lower_n )) (PreH20 : (lower_n <= ((@Zlength PointF) (before)))) (PreH21 : (lower_n <= n)) (PreH22 : (((@Zlength PointF) (before)) <= (lower_n + (n - (i + 1 ) ) ))) (PreH23 : ((1 <= (i + 1 )) -> (((@Zlength PointF) (before)) < (2 * n )))) (PreH24 : (((i + 1 ) <= 0) -> (lower_n < ((@Zlength PointF) (before))))),
  (PointFArray.full hull (2 * n ) ((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth k ((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all)) inhabitant)))) ((pointf_get_y ((Znth i sorted inhabitant)))))) (((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all)))) )
  **  (PointFArray.full pts n sorted )
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lower_n" ) )) # Int  |-> lower_n)
  **  ((( &( "k" ) )) # Int  |-> (k + 1 ))
|--
  “ ((i - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i - 1 )) ”
.

Definition andrew_build_from_sorted_safety_wit_64 :=
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (lower: (@list PointF)) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (lower_n: Z) (k: Z)  `(Inhabited PointF) (PreH1 : (k <= lower_n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i <= (n - 2 ))) (PreH6 : (2 <= lower_n)) (PreH7 : (lower_n <= k)) (PreH8 : (k < (2 * n ))) (PreH9 : (lower_n = ((@Zlength PointF) (lower)))) (PreH10 : (lower = ((@sublist PointF) (0) (lower_n) (((@sublist PointF) (0) (k) (hull_all)))))) (PreH11 : (((@Zlength PointF) (sorted)) = n)) (PreH12 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH13 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH14 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH15 : (pointf_xy_sorted sorted )) (PreH16 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH17 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH18 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH19 : (pointf_upper_pop_inv sorted lower before ((@sublist PointF) (0) (k) (hull_all)) i k lower_n )) (PreH20 : (lower_n <= ((@Zlength PointF) (before)))) (PreH21 : (lower_n <= n)) (PreH22 : (((@Zlength PointF) (before)) <= (lower_n + (n - (i + 1 ) ) ))) (PreH23 : ((1 <= (i + 1 )) -> (((@Zlength PointF) (before)) < (2 * n )))) (PreH24 : (((i + 1 ) <= 0) -> (lower_n < ((@Zlength PointF) (before))))),
  (PointFArray.full hull (2 * n ) ((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth k ((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all)) inhabitant)))) ((pointf_get_y ((Znth i sorted inhabitant)))))) (((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all)))) )
  **  (PointFArray.full pts n sorted )
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lower_n" ) )) # Int  |-> lower_n)
  **  ((( &( "k" ) )) # Int  |-> (k + 1 ))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition andrew_build_from_sorted_safety_wit_65 :=
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (lower: (@list PointF)) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (lower_n: Z) (k: Z)  `(Inhabited PointF) (PreH1 : (fp32_gt (fp32_sub ((fp32_mul ((fp32_sub ((pointf_get_x ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant)))))) ((fp32_sub ((pointf_get_y ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant)))))))) ((fp32_mul ((fp32_sub ((pointf_get_y ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant)))))) ((fp32_sub ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant))))))))) (fp32_of_real ((0.0)%R)) )) (PreH2 : (k > lower_n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (0 <= i)) (PreH6 : (i <= (n - 2 ))) (PreH7 : (2 <= lower_n)) (PreH8 : (lower_n <= k)) (PreH9 : (k < (2 * n ))) (PreH10 : (lower_n = ((@Zlength PointF) (lower)))) (PreH11 : (lower = ((@sublist PointF) (0) (lower_n) (((@sublist PointF) (0) (k) (hull_all)))))) (PreH12 : (((@Zlength PointF) (sorted)) = n)) (PreH13 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH14 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH15 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH16 : (pointf_xy_sorted sorted )) (PreH17 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH18 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH19 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH20 : (pointf_upper_pop_inv sorted lower before ((@sublist PointF) (0) (k) (hull_all)) i k lower_n )) (PreH21 : (lower_n <= ((@Zlength PointF) (before)))) (PreH22 : (lower_n <= n)) (PreH23 : (((@Zlength PointF) (before)) <= (lower_n + (n - (i + 1 ) ) ))) (PreH24 : ((1 <= (i + 1 )) -> (((@Zlength PointF) (before)) < (2 * n )))) (PreH25 : (((i + 1 ) <= 0) -> (lower_n < ((@Zlength PointF) (before))))),
  (PointFArray.full hull (2 * n ) ((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth k ((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all)) inhabitant)))) ((pointf_get_y ((Znth i sorted inhabitant)))))) (((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all)))) )
  **  (PointFArray.full pts n sorted )
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lower_n" ) )) # Int  |-> lower_n)
  **  ((( &( "k" ) )) # Int  |-> (k + 1 ))
|--
  “ ((i - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i - 1 )) ”
.

Definition andrew_build_from_sorted_safety_wit_66 :=
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (lower: (@list PointF)) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (lower_n: Z) (k: Z)  `(Inhabited PointF) (PreH1 : (fp32_gt (fp32_sub ((fp32_mul ((fp32_sub ((pointf_get_x ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant)))))) ((fp32_sub ((pointf_get_y ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant)))))))) ((fp32_mul ((fp32_sub ((pointf_get_y ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant)))))) ((fp32_sub ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant))))))))) (fp32_of_real ((0.0)%R)) )) (PreH2 : (k > lower_n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (0 <= i)) (PreH6 : (i <= (n - 2 ))) (PreH7 : (2 <= lower_n)) (PreH8 : (lower_n <= k)) (PreH9 : (k < (2 * n ))) (PreH10 : (lower_n = ((@Zlength PointF) (lower)))) (PreH11 : (lower = ((@sublist PointF) (0) (lower_n) (((@sublist PointF) (0) (k) (hull_all)))))) (PreH12 : (((@Zlength PointF) (sorted)) = n)) (PreH13 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH14 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH15 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH16 : (pointf_xy_sorted sorted )) (PreH17 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH18 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH19 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH20 : (pointf_upper_pop_inv sorted lower before ((@sublist PointF) (0) (k) (hull_all)) i k lower_n )) (PreH21 : (lower_n <= ((@Zlength PointF) (before)))) (PreH22 : (lower_n <= n)) (PreH23 : (((@Zlength PointF) (before)) <= (lower_n + (n - (i + 1 ) ) ))) (PreH24 : ((1 <= (i + 1 )) -> (((@Zlength PointF) (before)) < (2 * n )))) (PreH25 : (((i + 1 ) <= 0) -> (lower_n < ((@Zlength PointF) (before))))),
  (PointFArray.full hull (2 * n ) ((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth k ((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all)) inhabitant)))) ((pointf_get_y ((Znth i sorted inhabitant)))))) (((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all)))) )
  **  (PointFArray.full pts n sorted )
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lower_n" ) )) # Int  |-> lower_n)
  **  ((( &( "k" ) )) # Int  |-> (k + 1 ))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition andrew_build_from_sorted_safety_wit_67 :=
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (lower: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (lower_n: Z) (k: Z)  (PreH1 : (i < 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= (i + 1 ))) (PreH5 : ((i + 1 ) <= (n - 1 ))) (PreH6 : (2 <= lower_n)) (PreH7 : (lower_n <= k)) (PreH8 : (k <= (2 * n ))) (PreH9 : (lower_n = ((@Zlength PointF) (lower)))) (PreH10 : (lower = ((@sublist PointF) (0) (lower_n) (((@sublist PointF) (0) (k) (hull_all)))))) (PreH11 : (((@Zlength PointF) (sorted)) = n)) (PreH12 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH13 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH14 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH15 : (pointf_xy_sorted sorted )) (PreH16 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH17 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH18 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH19 : (pointf_upper_scan_inv sorted lower ((@sublist PointF) (0) (k) (hull_all)) (i + 1 ) k lower_n )) (PreH20 : (lower_n <= n)) (PreH21 : (k <= (lower_n + (n - (i + 1 ) ) ))) (PreH22 : ((1 <= (i + 1 )) -> (k < (2 * n )))) (PreH23 : (((i + 1 ) <= 0) -> (lower_n < k))),
  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "lower_n" ) )) # Int  |-> lower_n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (PointFArray.full pts n sorted )
  **  (PointFArray.full hull (2 * n ) hull_all )
|--
  “ ((k - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k - 1 )) ”
.

Definition andrew_build_from_sorted_safety_wit_68 :=
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (lower: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (lower_n: Z) (k: Z)  (PreH1 : (i < 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= (i + 1 ))) (PreH5 : ((i + 1 ) <= (n - 1 ))) (PreH6 : (2 <= lower_n)) (PreH7 : (lower_n <= k)) (PreH8 : (k <= (2 * n ))) (PreH9 : (lower_n = ((@Zlength PointF) (lower)))) (PreH10 : (lower = ((@sublist PointF) (0) (lower_n) (((@sublist PointF) (0) (k) (hull_all)))))) (PreH11 : (((@Zlength PointF) (sorted)) = n)) (PreH12 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH13 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH14 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH15 : (pointf_xy_sorted sorted )) (PreH16 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH17 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH18 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH19 : (pointf_upper_scan_inv sorted lower ((@sublist PointF) (0) (k) (hull_all)) (i + 1 ) k lower_n )) (PreH20 : (lower_n <= n)) (PreH21 : (k <= (lower_n + (n - (i + 1 ) ) ))) (PreH22 : ((1 <= (i + 1 )) -> (k < (2 * n )))) (PreH23 : (((i + 1 ) <= 0) -> (lower_n < k))),
  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "lower_n" ) )) # Int  |-> lower_n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (PointFArray.full pts n sorted )
  **  (PointFArray.full hull (2 * n ) hull_all )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition andrew_build_from_sorted_entail_wit_1 :=
(
forall (sorted: (@list PointF)) (hull_init: (@list PointF)) (pts: Z) (n: Z) (hull: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 50000)) (PreH3 : (((@Zlength PointF) (sorted)) = n)) (PreH4 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH5 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH6 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH7 : (pointf_xy_sorted sorted )) (PreH8 : (((@Zlength PointF) (hull_init)) = (2 * n ))) (PreH9 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_init)) )) (PreH10 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_init)) )),
  (PointFArray.full pts n sorted )
  **  (PointFArray.full hull (2 * n ) hull_init )
|--
  EX (hull_all: (@list PointF)) ,
  “ (2 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 0) ”
  &&  “ (((@Zlength PointF) (sorted)) = n) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) ) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) ) ”
  &&  “ forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) ))) ”
  &&  “ (pointf_xy_sorted sorted ) ”
  &&  “ (((@Zlength PointF) (hull_all)) = (2 * n )) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) ) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) ) ”
  &&  “ (pointf_lower_scan_inv sorted ((@sublist PointF) (0) (0) (hull_all)) 0 0 ) ”
  &&  “ ((n <= 0) -> (2 <= 0)) ”
  &&  (PointFArray.full pts n sorted )
  **  (PointFArray.full hull (2 * n ) hull_all )
) \/
(
forall (sorted: (@list PointF)) (hull_init: (@list PointF)) (n: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 50000)) (PreH3 : (((@Zlength PointF) (sorted)) = n)) (PreH4 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH5 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH6 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH7 : (pointf_xy_sorted sorted )) (PreH8 : (((@Zlength PointF) (hull_init)) = (2 * n ))) (PreH9 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_init)) )) (PreH10 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_init)) )),
  TT && emp 
|--
  “ (pointf_lower_scan_inv sorted ((@sublist PointF) (0) (0) (hull_init)) 0 0 ) ”
  &&  emp
).

Definition andrew_build_from_sorted_entail_wit_1_split_goal_1 :=
forall (sorted: (@list PointF)) (hull_init: (@list PointF)) (n: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 50000)) (PreH3 : (((@Zlength PointF) (sorted)) = n)) (PreH4 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH5 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH6 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH7 : (pointf_xy_sorted sorted )) (PreH8 : (((@Zlength PointF) (hull_init)) = (2 * n ))) (PreH9 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_init)) )) (PreH10 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_init)) )),
  (pointf_lower_scan_inv sorted ((@sublist PointF) (0) (0) (hull_init)) 0 0 )
.

Definition andrew_build_from_sorted_entail_wit_2 :=
(
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (hull_all: (@list PointF)) (i: Z) (k: Z)  (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= k)) (PreH7 : (k <= i)) (PreH8 : (((@Zlength PointF) (sorted)) = n)) (PreH9 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH10 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH11 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH12 : (pointf_xy_sorted sorted )) (PreH13 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH14 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH15 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH16 : (pointf_lower_scan_inv sorted ((@sublist PointF) (0) (k) (hull_all)) i k )) (PreH17 : ((n <= i) -> (2 <= k))),
  (PointFArray.full pts n sorted )
  **  (PointFArray.full hull (2 * n ) hull_all )
|--
  EX (before: (@list PointF))  (hull_all_2: (@list PointF)) ,
  “ (2 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= i) ”
  &&  “ (((@Zlength PointF) (sorted)) = n) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) ) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) ) ”
  &&  “ forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) ))) ”
  &&  “ (pointf_xy_sorted sorted ) ”
  &&  “ (((@Zlength PointF) (hull_all_2)) = (2 * n )) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all_2)) ) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all_2)) ) ”
  &&  “ (pointf_lower_pop_inv sorted before ((@sublist PointF) (0) (k) (hull_all_2)) i k ) ”
  &&  (PointFArray.full pts n sorted )
  **  (PointFArray.full hull (2 * n ) hull_all_2 )
) \/
(
forall (sorted: (@list PointF)) (n: Z) (hull_all: (@list PointF)) (i: Z) (k: Z)  (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= k)) (PreH7 : (k <= i)) (PreH8 : (((@Zlength PointF) (sorted)) = n)) (PreH9 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH10 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH11 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH12 : (pointf_xy_sorted sorted )) (PreH13 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH14 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH15 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH16 : (pointf_lower_scan_inv sorted ((@sublist PointF) (0) (k) (hull_all)) i k )) (PreH17 : ((n <= i) -> (2 <= k))),
  TT && emp 
|--
  EX (before: (@list PointF)) ,
  “ (pointf_lower_pop_inv sorted before ((@sublist PointF) (0) (k) (hull_all)) i k ) ”
  &&  emp
).

Definition andrew_build_from_sorted_entail_wit_3 :=
(
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (k: Z)  `(Inhabited PointF) (PreH1 : (fp32_le (fp32_sub ((fp32_mul ((fp32_sub ((pointf_get_x ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant)))))) ((fp32_sub ((pointf_get_y ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant)))))))) ((fp32_mul ((fp32_sub ((pointf_get_y ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant)))))) ((fp32_sub ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant))))))))) (fp32_of_real ((0.0)%R)) )) (PreH2 : (k >= 2)) (PreH3 : (2 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (0 <= k)) (PreH8 : (k <= i)) (PreH9 : (((@Zlength PointF) (sorted)) = n)) (PreH10 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH11 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH12 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH13 : (pointf_xy_sorted sorted )) (PreH14 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH15 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH16 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH17 : (pointf_lower_pop_inv sorted before ((@sublist PointF) (0) (k) (hull_all)) i k )),
  (PointFArray.full hull (2 * n ) hull_all )
  **  (PointFArray.full pts n sorted )
|--
  EX (before_2: (@list PointF))  (hull_all_2: (@list PointF)) ,
  “ (2 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= (k - 1 )) ”
  &&  “ ((k - 1 ) <= i) ”
  &&  “ (((@Zlength PointF) (sorted)) = n) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) ) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) ) ”
  &&  “ forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) ))) ”
  &&  “ (pointf_xy_sorted sorted ) ”
  &&  “ (((@Zlength PointF) (hull_all_2)) = (2 * n )) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all_2)) ) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all_2)) ) ”
  &&  “ (pointf_lower_pop_inv sorted before_2 ((@sublist PointF) (0) ((k - 1 )) (hull_all_2)) i (k - 1 ) ) ”
  &&  (PointFArray.full pts n sorted )
  **  (PointFArray.full hull (2 * n ) hull_all_2 )
) \/
(
forall (sorted: (@list PointF)) (n: Z) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (k: Z)  `(Inhabited PointF) (PreH1 : (fp32_le (fp32_sub ((fp32_mul ((fp32_sub ((pointf_get_x ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant)))))) ((fp32_sub ((pointf_get_y ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant)))))))) ((fp32_mul ((fp32_sub ((pointf_get_y ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant)))))) ((fp32_sub ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant))))))))) (fp32_of_real ((0.0)%R)) )) (PreH2 : (k >= 2)) (PreH3 : (2 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (0 <= k)) (PreH8 : (k <= i)) (PreH9 : (((@Zlength PointF) (sorted)) = n)) (PreH10 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH11 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH12 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH13 : (pointf_xy_sorted sorted )) (PreH14 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH15 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH16 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH17 : (pointf_lower_pop_inv sorted before ((@sublist PointF) (0) (k) (hull_all)) i k )),
  TT && emp 
|--
  EX (before_2: (@list PointF)) ,
  “ (0 <= (k - 1 )) ”
  &&  “ ((k - 1 ) <= i) ”
  &&  “ (pointf_lower_pop_inv sorted before_2 ((@sublist PointF) (0) ((k - 1 )) (hull_all)) i (k - 1 ) ) ”
  &&  emp
).

Definition andrew_build_from_sorted_entail_wit_4_1 :=
(
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (k: Z)  `(Inhabited PointF) (PreH1 : (k < 2)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (0 <= k)) (PreH7 : (k <= i)) (PreH8 : (((@Zlength PointF) (sorted)) = n)) (PreH9 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH10 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH11 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH12 : (pointf_xy_sorted sorted )) (PreH13 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH14 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH15 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH16 : (pointf_lower_pop_inv sorted before ((@sublist PointF) (0) (k) (hull_all)) i k )),
  (PointFArray.full hull (2 * n ) ((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth k ((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all)) inhabitant)))) ((pointf_get_y ((Znth i sorted inhabitant)))))) (((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all)))) )
  **  (PointFArray.full pts n sorted )
|--
  EX (hull_all_2: (@list PointF)) ,
  “ (2 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= (k + 1 )) ”
  &&  “ ((k + 1 ) <= (i + 1 )) ”
  &&  “ (((@Zlength PointF) (sorted)) = n) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) ) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) ) ”
  &&  “ forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) ))) ”
  &&  “ (pointf_xy_sorted sorted ) ”
  &&  “ (((@Zlength PointF) (hull_all_2)) = (2 * n )) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all_2)) ) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all_2)) ) ”
  &&  “ (pointf_lower_scan_inv sorted ((@sublist PointF) (0) ((k + 1 )) (hull_all_2)) (i + 1 ) (k + 1 ) ) ”
  &&  “ ((n <= (i + 1 )) -> (2 <= (k + 1 ))) ”
  &&  (PointFArray.full pts n sorted )
  **  (PointFArray.full hull (2 * n ) hull_all_2 )
) \/
(
forall (sorted: (@list PointF)) (n: Z) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (k: Z)  `(Inhabited PointF) (PreH1 : (k < 2)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (0 <= k)) (PreH7 : (k <= i)) (PreH8 : (((@Zlength PointF) (sorted)) = n)) (PreH9 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH10 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH11 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH12 : (pointf_xy_sorted sorted )) (PreH13 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH14 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH15 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH16 : (pointf_lower_pop_inv sorted before ((@sublist PointF) (0) (k) (hull_all)) i k )),
  TT && emp 
|--
  “ ((n <= (i + 1 )) -> (2 <= (k + 1 ))) ”
  &&  “ (pointf_lower_scan_inv sorted ((@sublist PointF) (0) ((k + 1 )) (((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth k ((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all)) inhabitant)))) ((pointf_get_y ((Znth i sorted inhabitant)))))) (((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all)))))) (i + 1 ) (k + 1 ) ) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth k ((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all)) inhabitant)))) ((pointf_get_y ((Znth i sorted inhabitant)))))) (((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all)))))) ) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth k ((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all)) inhabitant)))) ((pointf_get_y ((Znth i sorted inhabitant)))))) (((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all)))))) ) ”
  &&  “ (((@Zlength PointF) (((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth k ((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all)) inhabitant)))) ((pointf_get_y ((Znth i sorted inhabitant)))))) (((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all)))))) = (2 * n )) ”
  &&  emp
).

Definition andrew_build_from_sorted_entail_wit_4_1_split_goal_1 :=
forall (sorted: (@list PointF)) (n: Z) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (k: Z)  (PreH1 : (k < 2)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (0 <= k)) (PreH7 : (k <= i)) (PreH8 : (((@Zlength PointF) (sorted)) = n)) (PreH9 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH10 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH11 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH12 : (pointf_xy_sorted sorted )) (PreH13 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH14 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH15 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH16 : (pointf_lower_pop_inv sorted before ((@sublist PointF) (0) (k) (hull_all)) i k )),
  ((n <= (i + 1 )) -> (2 <= (k + 1 )))
.

Definition andrew_build_from_sorted_entail_wit_4_1_split_goal_2 :=
forall (sorted: (@list PointF)) (n: Z) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (k: Z)  `(Inhabited PointF) (PreH1 : (k < 2)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (0 <= k)) (PreH7 : (k <= i)) (PreH8 : (((@Zlength PointF) (sorted)) = n)) (PreH9 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH10 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH11 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH12 : (pointf_xy_sorted sorted )) (PreH13 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH14 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH15 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH16 : (pointf_lower_pop_inv sorted before ((@sublist PointF) (0) (k) (hull_all)) i k )),
  (pointf_lower_scan_inv sorted ((@sublist PointF) (0) ((k + 1 )) (((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth k ((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all)) inhabitant)))) ((pointf_get_y ((Znth i sorted inhabitant)))))) (((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all)))))) (i + 1 ) (k + 1 ) )
.

Definition andrew_build_from_sorted_entail_wit_4_1_split_goal_3 :=
forall (sorted: (@list PointF)) (n: Z) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (k: Z)  `(Inhabited PointF) (PreH1 : (k < 2)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (0 <= k)) (PreH7 : (k <= i)) (PreH8 : (((@Zlength PointF) (sorted)) = n)) (PreH9 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH10 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH11 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH12 : (pointf_xy_sorted sorted )) (PreH13 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH14 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH15 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH16 : (pointf_lower_pop_inv sorted before ((@sublist PointF) (0) (k) (hull_all)) i k )),
  ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth k ((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all)) inhabitant)))) ((pointf_get_y ((Znth i sorted inhabitant)))))) (((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all)))))) )
.

Definition andrew_build_from_sorted_entail_wit_4_1_split_goal_4 :=
forall (sorted: (@list PointF)) (n: Z) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (k: Z)  `(Inhabited PointF) (PreH1 : (k < 2)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (0 <= k)) (PreH7 : (k <= i)) (PreH8 : (((@Zlength PointF) (sorted)) = n)) (PreH9 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH10 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH11 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH12 : (pointf_xy_sorted sorted )) (PreH13 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH14 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH15 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH16 : (pointf_lower_pop_inv sorted before ((@sublist PointF) (0) (k) (hull_all)) i k )),
  ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth k ((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all)) inhabitant)))) ((pointf_get_y ((Znth i sorted inhabitant)))))) (((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all)))))) )
.

Definition andrew_build_from_sorted_entail_wit_4_1_split_goal_5 :=
forall (sorted: (@list PointF)) (n: Z) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (k: Z)  `(Inhabited PointF) (PreH1 : (k < 2)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (0 <= k)) (PreH7 : (k <= i)) (PreH8 : (((@Zlength PointF) (sorted)) = n)) (PreH9 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH10 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH11 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH12 : (pointf_xy_sorted sorted )) (PreH13 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH14 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH15 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH16 : (pointf_lower_pop_inv sorted before ((@sublist PointF) (0) (k) (hull_all)) i k )),
  (((@Zlength PointF) (((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth k ((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all)) inhabitant)))) ((pointf_get_y ((Znth i sorted inhabitant)))))) (((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all)))))) = (2 * n ))
.

Definition andrew_build_from_sorted_entail_wit_4_2 :=
(
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (k: Z)  `(Inhabited PointF) (PreH1 : (fp32_gt (fp32_sub ((fp32_mul ((fp32_sub ((pointf_get_x ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant)))))) ((fp32_sub ((pointf_get_y ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant)))))))) ((fp32_mul ((fp32_sub ((pointf_get_y ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant)))))) ((fp32_sub ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant))))))))) (fp32_of_real ((0.0)%R)) )) (PreH2 : (k >= 2)) (PreH3 : (2 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (0 <= k)) (PreH8 : (k <= i)) (PreH9 : (((@Zlength PointF) (sorted)) = n)) (PreH10 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH11 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH12 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH13 : (pointf_xy_sorted sorted )) (PreH14 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH15 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH16 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH17 : (pointf_lower_pop_inv sorted before ((@sublist PointF) (0) (k) (hull_all)) i k )),
  (PointFArray.full hull (2 * n ) ((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth k ((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all)) inhabitant)))) ((pointf_get_y ((Znth i sorted inhabitant)))))) (((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all)))) )
  **  (PointFArray.full pts n sorted )
|--
  EX (hull_all_2: (@list PointF)) ,
  “ (2 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= (k + 1 )) ”
  &&  “ ((k + 1 ) <= (i + 1 )) ”
  &&  “ (((@Zlength PointF) (sorted)) = n) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) ) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) ) ”
  &&  “ forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) ))) ”
  &&  “ (pointf_xy_sorted sorted ) ”
  &&  “ (((@Zlength PointF) (hull_all_2)) = (2 * n )) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all_2)) ) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all_2)) ) ”
  &&  “ (pointf_lower_scan_inv sorted ((@sublist PointF) (0) ((k + 1 )) (hull_all_2)) (i + 1 ) (k + 1 ) ) ”
  &&  “ ((n <= (i + 1 )) -> (2 <= (k + 1 ))) ”
  &&  (PointFArray.full pts n sorted )
  **  (PointFArray.full hull (2 * n ) hull_all_2 )
) \/
(
forall (sorted: (@list PointF)) (n: Z) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (k: Z)  `(Inhabited PointF) (PreH1 : (fp32_gt (fp32_sub ((fp32_mul ((fp32_sub ((pointf_get_x ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant)))))) ((fp32_sub ((pointf_get_y ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant)))))))) ((fp32_mul ((fp32_sub ((pointf_get_y ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant)))))) ((fp32_sub ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant))))))))) (fp32_of_real ((0.0)%R)) )) (PreH2 : (k >= 2)) (PreH3 : (2 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (0 <= k)) (PreH8 : (k <= i)) (PreH9 : (((@Zlength PointF) (sorted)) = n)) (PreH10 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH11 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH12 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH13 : (pointf_xy_sorted sorted )) (PreH14 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH15 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH16 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH17 : (pointf_lower_pop_inv sorted before ((@sublist PointF) (0) (k) (hull_all)) i k )),
  TT && emp 
|--
  “ (pointf_lower_scan_inv sorted ((@sublist PointF) (0) ((k + 1 )) (((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth k ((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all)) inhabitant)))) ((pointf_get_y ((Znth i sorted inhabitant)))))) (((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all)))))) (i + 1 ) (k + 1 ) ) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth k ((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all)) inhabitant)))) ((pointf_get_y ((Znth i sorted inhabitant)))))) (((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all)))))) ) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth k ((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all)) inhabitant)))) ((pointf_get_y ((Znth i sorted inhabitant)))))) (((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all)))))) ) ”
  &&  “ (((@Zlength PointF) (((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth k ((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all)) inhabitant)))) ((pointf_get_y ((Znth i sorted inhabitant)))))) (((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all)))))) = (2 * n )) ”
  &&  emp
).

Definition andrew_build_from_sorted_entail_wit_4_2_split_goal_1 :=
forall (sorted: (@list PointF)) (n: Z) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (k: Z)  `(Inhabited PointF) (PreH1 : (fp32_gt (fp32_sub ((fp32_mul ((fp32_sub ((pointf_get_x ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant)))))) ((fp32_sub ((pointf_get_y ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant)))))))) ((fp32_mul ((fp32_sub ((pointf_get_y ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant)))))) ((fp32_sub ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant))))))))) (fp32_of_real ((0.0)%R)) )) (PreH2 : (k >= 2)) (PreH3 : (2 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (0 <= k)) (PreH8 : (k <= i)) (PreH9 : (((@Zlength PointF) (sorted)) = n)) (PreH10 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH11 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH12 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH13 : (pointf_xy_sorted sorted )) (PreH14 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH15 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH16 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH17 : (pointf_lower_pop_inv sorted before ((@sublist PointF) (0) (k) (hull_all)) i k )),
  (pointf_lower_scan_inv sorted ((@sublist PointF) (0) ((k + 1 )) (((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth k ((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all)) inhabitant)))) ((pointf_get_y ((Znth i sorted inhabitant)))))) (((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all)))))) (i + 1 ) (k + 1 ) )
.

Definition andrew_build_from_sorted_entail_wit_4_2_split_goal_2 :=
forall (sorted: (@list PointF)) (n: Z) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (k: Z)  `(Inhabited PointF) (PreH1 : (fp32_gt (fp32_sub ((fp32_mul ((fp32_sub ((pointf_get_x ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant)))))) ((fp32_sub ((pointf_get_y ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant)))))))) ((fp32_mul ((fp32_sub ((pointf_get_y ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant)))))) ((fp32_sub ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant))))))))) (fp32_of_real ((0.0)%R)) )) (PreH2 : (k >= 2)) (PreH3 : (2 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (0 <= k)) (PreH8 : (k <= i)) (PreH9 : (((@Zlength PointF) (sorted)) = n)) (PreH10 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH11 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH12 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH13 : (pointf_xy_sorted sorted )) (PreH14 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH15 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH16 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH17 : (pointf_lower_pop_inv sorted before ((@sublist PointF) (0) (k) (hull_all)) i k )),
  ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth k ((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all)) inhabitant)))) ((pointf_get_y ((Znth i sorted inhabitant)))))) (((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all)))))) )
.

Definition andrew_build_from_sorted_entail_wit_4_2_split_goal_3 :=
forall (sorted: (@list PointF)) (n: Z) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (k: Z)  `(Inhabited PointF) (PreH1 : (fp32_gt (fp32_sub ((fp32_mul ((fp32_sub ((pointf_get_x ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant)))))) ((fp32_sub ((pointf_get_y ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant)))))))) ((fp32_mul ((fp32_sub ((pointf_get_y ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant)))))) ((fp32_sub ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant))))))))) (fp32_of_real ((0.0)%R)) )) (PreH2 : (k >= 2)) (PreH3 : (2 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (0 <= k)) (PreH8 : (k <= i)) (PreH9 : (((@Zlength PointF) (sorted)) = n)) (PreH10 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH11 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH12 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH13 : (pointf_xy_sorted sorted )) (PreH14 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH15 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH16 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH17 : (pointf_lower_pop_inv sorted before ((@sublist PointF) (0) (k) (hull_all)) i k )),
  ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth k ((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all)) inhabitant)))) ((pointf_get_y ((Znth i sorted inhabitant)))))) (((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all)))))) )
.

Definition andrew_build_from_sorted_entail_wit_4_2_split_goal_4 :=
forall (sorted: (@list PointF)) (n: Z) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (k: Z)  `(Inhabited PointF) (PreH1 : (fp32_gt (fp32_sub ((fp32_mul ((fp32_sub ((pointf_get_x ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant)))))) ((fp32_sub ((pointf_get_y ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant)))))))) ((fp32_mul ((fp32_sub ((pointf_get_y ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant)))))) ((fp32_sub ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant))))))))) (fp32_of_real ((0.0)%R)) )) (PreH2 : (k >= 2)) (PreH3 : (2 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (0 <= k)) (PreH8 : (k <= i)) (PreH9 : (((@Zlength PointF) (sorted)) = n)) (PreH10 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH11 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH12 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH13 : (pointf_xy_sorted sorted )) (PreH14 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH15 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH16 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH17 : (pointf_lower_pop_inv sorted before ((@sublist PointF) (0) (k) (hull_all)) i k )),
  (((@Zlength PointF) (((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth k ((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all)) inhabitant)))) ((pointf_get_y ((Znth i sorted inhabitant)))))) (((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all)))))) = (2 * n ))
.

Definition andrew_build_from_sorted_entail_wit_5 :=
(
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (hull_all: (@list PointF)) (i: Z) (k: Z)  (PreH1 : (i >= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= k)) (PreH7 : (k <= i)) (PreH8 : (((@Zlength PointF) (sorted)) = n)) (PreH9 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH10 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH11 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH12 : (pointf_xy_sorted sorted )) (PreH13 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH14 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH15 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH16 : (pointf_lower_scan_inv sorted ((@sublist PointF) (0) (k) (hull_all)) i k )) (PreH17 : ((n <= i) -> (2 <= k))),
  (PointFArray.full pts n sorted )
  **  (PointFArray.full hull (2 * n ) hull_all )
|--
  EX (lower: (@list PointF))  (hull_all_2: (@list PointF)) ,
  “ (2 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= ((n - 2 ) + 1 )) ”
  &&  “ (((n - 2 ) + 1 ) <= (n - 1 )) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= k) ”
  &&  “ (k <= (2 * n )) ”
  &&  “ (k = ((@Zlength PointF) (lower))) ”
  &&  “ (lower = ((@sublist PointF) (0) (k) (((@sublist PointF) (0) (k) (hull_all_2))))) ”
  &&  “ (((@Zlength PointF) (sorted)) = n) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) ) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) ) ”
  &&  “ forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) ))) ”
  &&  “ (pointf_xy_sorted sorted ) ”
  &&  “ (((@Zlength PointF) (hull_all_2)) = (2 * n )) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all_2)) ) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all_2)) ) ”
  &&  “ (pointf_upper_scan_inv sorted lower ((@sublist PointF) (0) (k) (hull_all_2)) ((n - 2 ) + 1 ) k k ) ”
  &&  “ (k <= n) ”
  &&  “ (k <= (k + (n - ((n - 2 ) + 1 ) ) )) ”
  &&  “ ((1 <= ((n - 2 ) + 1 )) -> (k < (2 * n ))) ”
  &&  “ ((((n - 2 ) + 1 ) <= 0) -> (k < k)) ”
  &&  (PointFArray.full pts n sorted )
  **  (PointFArray.full hull (2 * n ) hull_all_2 )
) \/
(
forall (sorted: (@list PointF)) (n: Z) (hull_all: (@list PointF)) (i: Z) (k: Z)  (PreH1 : (i >= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= k)) (PreH7 : (k <= i)) (PreH8 : (((@Zlength PointF) (sorted)) = n)) (PreH9 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH10 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH11 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH12 : (pointf_xy_sorted sorted )) (PreH13 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH14 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH15 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH16 : (pointf_lower_scan_inv sorted ((@sublist PointF) (0) (k) (hull_all)) i k )) (PreH17 : ((n <= i) -> (2 <= k))),
  TT && emp 
|--
  “ (pointf_upper_scan_inv sorted ((@sublist PointF) (0) (k) (((@sublist PointF) (0) (k) (hull_all)))) ((@sublist PointF) (0) (k) (hull_all)) ((n - 2 ) + 1 ) k k ) ”
  &&  “ (k = ((@Zlength PointF) (((@sublist PointF) (0) (k) (((@sublist PointF) (0) (k) (hull_all))))))) ”
  &&  emp
).

Definition andrew_build_from_sorted_entail_wit_5_split_goal_1 :=
forall (sorted: (@list PointF)) (n: Z) (hull_all: (@list PointF)) (i: Z) (k: Z)  (PreH1 : (i >= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= k)) (PreH7 : (k <= i)) (PreH8 : (((@Zlength PointF) (sorted)) = n)) (PreH9 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH10 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH11 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH12 : (pointf_xy_sorted sorted )) (PreH13 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH14 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH15 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH16 : (pointf_lower_scan_inv sorted ((@sublist PointF) (0) (k) (hull_all)) i k )) (PreH17 : ((n <= i) -> (2 <= k))),
  (pointf_upper_scan_inv sorted ((@sublist PointF) (0) (k) (((@sublist PointF) (0) (k) (hull_all)))) ((@sublist PointF) (0) (k) (hull_all)) ((n - 2 ) + 1 ) k k )
.

Definition andrew_build_from_sorted_entail_wit_5_split_goal_2 :=
forall (sorted: (@list PointF)) (n: Z) (hull_all: (@list PointF)) (i: Z) (k: Z)  (PreH1 : (i >= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= k)) (PreH7 : (k <= i)) (PreH8 : (((@Zlength PointF) (sorted)) = n)) (PreH9 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH10 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH11 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH12 : (pointf_xy_sorted sorted )) (PreH13 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH14 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH15 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH16 : (pointf_lower_scan_inv sorted ((@sublist PointF) (0) (k) (hull_all)) i k )) (PreH17 : ((n <= i) -> (2 <= k))),
  (k = ((@Zlength PointF) (((@sublist PointF) (0) (k) (((@sublist PointF) (0) (k) (hull_all)))))))
.

Definition andrew_build_from_sorted_entail_wit_6 :=
(
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (lower: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (lower_n: Z) (k: Z)  (PreH1 : (i >= 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= (i + 1 ))) (PreH5 : ((i + 1 ) <= (n - 1 ))) (PreH6 : (2 <= lower_n)) (PreH7 : (lower_n <= k)) (PreH8 : (k <= (2 * n ))) (PreH9 : (lower_n = ((@Zlength PointF) (lower)))) (PreH10 : (lower = ((@sublist PointF) (0) (lower_n) (((@sublist PointF) (0) (k) (hull_all)))))) (PreH11 : (((@Zlength PointF) (sorted)) = n)) (PreH12 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH13 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH14 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH15 : (pointf_xy_sorted sorted )) (PreH16 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH17 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH18 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH19 : (pointf_upper_scan_inv sorted lower ((@sublist PointF) (0) (k) (hull_all)) (i + 1 ) k lower_n )) (PreH20 : (lower_n <= n)) (PreH21 : (k <= (lower_n + (n - (i + 1 ) ) ))) (PreH22 : ((1 <= (i + 1 )) -> (k < (2 * n )))) (PreH23 : (((i + 1 ) <= 0) -> (lower_n < k))),
  (PointFArray.full pts n sorted )
  **  (PointFArray.full hull (2 * n ) hull_all )
|--
  EX (lower_2: (@list PointF))  (before: (@list PointF))  (hull_all_2: (@list PointF)) ,
  “ (2 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= (n - 2 )) ”
  &&  “ (2 <= lower_n) ”
  &&  “ (lower_n <= k) ”
  &&  “ (k < (2 * n )) ”
  &&  “ (lower_n = ((@Zlength PointF) (lower_2))) ”
  &&  “ (lower_2 = ((@sublist PointF) (0) (lower_n) (((@sublist PointF) (0) (k) (hull_all_2))))) ”
  &&  “ (((@Zlength PointF) (sorted)) = n) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) ) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) ) ”
  &&  “ forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) ))) ”
  &&  “ (pointf_xy_sorted sorted ) ”
  &&  “ (((@Zlength PointF) (hull_all_2)) = (2 * n )) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all_2)) ) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all_2)) ) ”
  &&  “ (pointf_upper_pop_inv sorted lower_2 before ((@sublist PointF) (0) (k) (hull_all_2)) i k lower_n ) ”
  &&  “ (lower_n <= ((@Zlength PointF) (before))) ”
  &&  “ (lower_n <= n) ”
  &&  “ (((@Zlength PointF) (before)) <= (lower_n + (n - (i + 1 ) ) )) ”
  &&  “ ((1 <= (i + 1 )) -> (((@Zlength PointF) (before)) < (2 * n ))) ”
  &&  “ (((i + 1 ) <= 0) -> (lower_n < ((@Zlength PointF) (before)))) ”
  &&  (PointFArray.full pts n sorted )
  **  (PointFArray.full hull (2 * n ) hull_all_2 )
) \/
(
forall (sorted: (@list PointF)) (n: Z) (lower: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (lower_n: Z) (k: Z)  (PreH1 : (i >= 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= (i + 1 ))) (PreH5 : ((i + 1 ) <= (n - 1 ))) (PreH6 : (2 <= lower_n)) (PreH7 : (lower_n <= k)) (PreH8 : (k <= (2 * n ))) (PreH9 : (lower_n = ((@Zlength PointF) (lower)))) (PreH10 : (lower = ((@sublist PointF) (0) (lower_n) (((@sublist PointF) (0) (k) (hull_all)))))) (PreH11 : (((@Zlength PointF) (sorted)) = n)) (PreH12 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH13 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH14 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH15 : (pointf_xy_sorted sorted )) (PreH16 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH17 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH18 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH19 : (pointf_upper_scan_inv sorted lower ((@sublist PointF) (0) (k) (hull_all)) (i + 1 ) k lower_n )) (PreH20 : (lower_n <= n)) (PreH21 : (k <= (lower_n + (n - (i + 1 ) ) ))) (PreH22 : ((1 <= (i + 1 )) -> (k < (2 * n )))) (PreH23 : (((i + 1 ) <= 0) -> (lower_n < k))),
  TT && emp 
|--
  EX (before: (@list PointF)) ,
  “ (0 <= i) ”
  &&  “ (i <= (((@Zlength PointF) (sorted)) - 2 )) ”
  &&  “ (k < (2 * ((@Zlength PointF) (sorted)) )) ”
  &&  “ (((@Zlength PointF) (((@sublist PointF) (0) (lower_n) (((@sublist PointF) (0) (k) (hull_all)))))) = ((@Zlength PointF) (((@sublist PointF) (0) (((@Zlength PointF) (((@sublist PointF) (0) (lower_n) (((@sublist PointF) (0) (k) (hull_all))))))) (((@sublist PointF) (0) (k) (hull_all))))))) ”
  &&  “ (pointf_upper_pop_inv sorted ((@sublist PointF) (0) (((@Zlength PointF) (((@sublist PointF) (0) (lower_n) (((@sublist PointF) (0) (k) (hull_all))))))) (((@sublist PointF) (0) (k) (hull_all)))) before ((@sublist PointF) (0) (k) (hull_all)) i k ((@Zlength PointF) (((@sublist PointF) (0) (lower_n) (((@sublist PointF) (0) (k) (hull_all)))))) ) ”
  &&  “ (((@Zlength PointF) (((@sublist PointF) (0) (lower_n) (((@sublist PointF) (0) (k) (hull_all)))))) <= ((@Zlength PointF) (before))) ”
  &&  “ (((@Zlength PointF) (before)) <= (((@Zlength PointF) (((@sublist PointF) (0) (lower_n) (((@sublist PointF) (0) (k) (hull_all)))))) + (((@Zlength PointF) (sorted)) - (i + 1 ) ) )) ”
  &&  “ ((1 <= (i + 1 )) -> (((@Zlength PointF) (before)) < (2 * ((@Zlength PointF) (sorted)) ))) ”
  &&  “ (((i + 1 ) <= 0) -> (((@Zlength PointF) (((@sublist PointF) (0) (lower_n) (((@sublist PointF) (0) (k) (hull_all)))))) < ((@Zlength PointF) (before)))) ”
  &&  emp
).

Definition andrew_build_from_sorted_entail_wit_7 :=
(
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (lower: (@list PointF)) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (lower_n: Z) (k: Z)  `(Inhabited PointF) (PreH1 : (fp32_le (fp32_sub ((fp32_mul ((fp32_sub ((pointf_get_x ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant)))))) ((fp32_sub ((pointf_get_y ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant)))))))) ((fp32_mul ((fp32_sub ((pointf_get_y ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant)))))) ((fp32_sub ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant))))))))) (fp32_of_real ((0.0)%R)) )) (PreH2 : (k > lower_n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (0 <= i)) (PreH6 : (i <= (n - 2 ))) (PreH7 : (2 <= lower_n)) (PreH8 : (lower_n <= k)) (PreH9 : (k < (2 * n ))) (PreH10 : (lower_n = ((@Zlength PointF) (lower)))) (PreH11 : (lower = ((@sublist PointF) (0) (lower_n) (((@sublist PointF) (0) (k) (hull_all)))))) (PreH12 : (((@Zlength PointF) (sorted)) = n)) (PreH13 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH14 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH15 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH16 : (pointf_xy_sorted sorted )) (PreH17 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH18 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH19 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH20 : (pointf_upper_pop_inv sorted lower before ((@sublist PointF) (0) (k) (hull_all)) i k lower_n )) (PreH21 : (lower_n <= ((@Zlength PointF) (before)))) (PreH22 : (lower_n <= n)) (PreH23 : (((@Zlength PointF) (before)) <= (lower_n + (n - (i + 1 ) ) ))) (PreH24 : ((1 <= (i + 1 )) -> (((@Zlength PointF) (before)) < (2 * n )))) (PreH25 : (((i + 1 ) <= 0) -> (lower_n < ((@Zlength PointF) (before))))),
  (PointFArray.full hull (2 * n ) hull_all )
  **  (PointFArray.full pts n sorted )
|--
  EX (lower_2: (@list PointF))  (before_2: (@list PointF))  (hull_all_2: (@list PointF)) ,
  “ (2 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= (n - 2 )) ”
  &&  “ (2 <= lower_n) ”
  &&  “ (lower_n <= (k - 1 )) ”
  &&  “ ((k - 1 ) < (2 * n )) ”
  &&  “ (lower_n = ((@Zlength PointF) (lower_2))) ”
  &&  “ (lower_2 = ((@sublist PointF) (0) (lower_n) (((@sublist PointF) (0) ((k - 1 )) (hull_all_2))))) ”
  &&  “ (((@Zlength PointF) (sorted)) = n) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) ) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) ) ”
  &&  “ forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) ))) ”
  &&  “ (pointf_xy_sorted sorted ) ”
  &&  “ (((@Zlength PointF) (hull_all_2)) = (2 * n )) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all_2)) ) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all_2)) ) ”
  &&  “ (pointf_upper_pop_inv sorted lower_2 before_2 ((@sublist PointF) (0) ((k - 1 )) (hull_all_2)) i (k - 1 ) lower_n ) ”
  &&  “ (lower_n <= ((@Zlength PointF) (before_2))) ”
  &&  “ (lower_n <= n) ”
  &&  “ (((@Zlength PointF) (before_2)) <= (lower_n + (n - (i + 1 ) ) )) ”
  &&  “ ((1 <= (i + 1 )) -> (((@Zlength PointF) (before_2)) < (2 * n ))) ”
  &&  “ (((i + 1 ) <= 0) -> (lower_n < ((@Zlength PointF) (before_2)))) ”
  &&  (PointFArray.full pts n sorted )
  **  (PointFArray.full hull (2 * n ) hull_all_2 )
) \/
(
forall (sorted: (@list PointF)) (n: Z) (lower: (@list PointF)) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (lower_n: Z) (k: Z)  `(Inhabited PointF) (PreH1 : (fp32_le (fp32_sub ((fp32_mul ((fp32_sub ((pointf_get_x ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant)))))) ((fp32_sub ((pointf_get_y ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant)))))))) ((fp32_mul ((fp32_sub ((pointf_get_y ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant)))))) ((fp32_sub ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant))))))))) (fp32_of_real ((0.0)%R)) )) (PreH2 : (k > lower_n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (0 <= i)) (PreH6 : (i <= (n - 2 ))) (PreH7 : (2 <= lower_n)) (PreH8 : (lower_n <= k)) (PreH9 : (k < (2 * n ))) (PreH10 : (lower_n = ((@Zlength PointF) (lower)))) (PreH11 : (lower = ((@sublist PointF) (0) (lower_n) (((@sublist PointF) (0) (k) (hull_all)))))) (PreH12 : (((@Zlength PointF) (sorted)) = n)) (PreH13 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH14 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH15 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH16 : (pointf_xy_sorted sorted )) (PreH17 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH18 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH19 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH20 : (pointf_upper_pop_inv sorted lower before ((@sublist PointF) (0) (k) (hull_all)) i k lower_n )) (PreH21 : (lower_n <= ((@Zlength PointF) (before)))) (PreH22 : (lower_n <= n)) (PreH23 : (((@Zlength PointF) (before)) <= (lower_n + (n - (i + 1 ) ) ))) (PreH24 : ((1 <= (i + 1 )) -> (((@Zlength PointF) (before)) < (2 * n )))) (PreH25 : (((i + 1 ) <= 0) -> (lower_n < ((@Zlength PointF) (before))))),
  TT && emp 
|--
  EX (before_2: (@list PointF)) ,
  “ (((@Zlength PointF) (((@sublist PointF) (0) (lower_n) (((@sublist PointF) (0) (k) (hull_all)))))) <= (k - 1 )) ”
  &&  “ ((k - 1 ) < (2 * ((@Zlength PointF) (sorted)) )) ”
  &&  “ (((@Zlength PointF) (((@sublist PointF) (0) (lower_n) (((@sublist PointF) (0) (k) (hull_all)))))) = ((@Zlength PointF) (((@sublist PointF) (0) (((@Zlength PointF) (((@sublist PointF) (0) (lower_n) (((@sublist PointF) (0) (k) (hull_all))))))) (((@sublist PointF) (0) ((k - 1 )) (hull_all))))))) ”
  &&  “ (pointf_upper_pop_inv sorted ((@sublist PointF) (0) (((@Zlength PointF) (((@sublist PointF) (0) (lower_n) (((@sublist PointF) (0) (k) (hull_all))))))) (((@sublist PointF) (0) ((k - 1 )) (hull_all)))) before_2 ((@sublist PointF) (0) ((k - 1 )) (hull_all)) i (k - 1 ) ((@Zlength PointF) (((@sublist PointF) (0) (lower_n) (((@sublist PointF) (0) (k) (hull_all)))))) ) ”
  &&  “ (((@Zlength PointF) (((@sublist PointF) (0) (lower_n) (((@sublist PointF) (0) (k) (hull_all)))))) <= ((@Zlength PointF) (before_2))) ”
  &&  “ (((@Zlength PointF) (before_2)) <= (((@Zlength PointF) (((@sublist PointF) (0) (lower_n) (((@sublist PointF) (0) (k) (hull_all)))))) + (((@Zlength PointF) (sorted)) - (i + 1 ) ) )) ”
  &&  “ ((1 <= (i + 1 )) -> (((@Zlength PointF) (before_2)) < (2 * ((@Zlength PointF) (sorted)) ))) ”
  &&  “ (((i + 1 ) <= 0) -> (((@Zlength PointF) (((@sublist PointF) (0) (lower_n) (((@sublist PointF) (0) (k) (hull_all)))))) < ((@Zlength PointF) (before_2)))) ”
  &&  emp
).

Definition andrew_build_from_sorted_entail_wit_8_1 :=
(
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (lower: (@list PointF)) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (lower_n: Z) (k: Z)  `(Inhabited PointF) (PreH1 : (k <= lower_n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i <= (n - 2 ))) (PreH6 : (2 <= lower_n)) (PreH7 : (lower_n <= k)) (PreH8 : (k < (2 * n ))) (PreH9 : (lower_n = ((@Zlength PointF) (lower)))) (PreH10 : (lower = ((@sublist PointF) (0) (lower_n) (((@sublist PointF) (0) (k) (hull_all)))))) (PreH11 : (((@Zlength PointF) (sorted)) = n)) (PreH12 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH13 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH14 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH15 : (pointf_xy_sorted sorted )) (PreH16 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH17 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH18 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH19 : (pointf_upper_pop_inv sorted lower before ((@sublist PointF) (0) (k) (hull_all)) i k lower_n )) (PreH20 : (lower_n <= ((@Zlength PointF) (before)))) (PreH21 : (lower_n <= n)) (PreH22 : (((@Zlength PointF) (before)) <= (lower_n + (n - (i + 1 ) ) ))) (PreH23 : ((1 <= (i + 1 )) -> (((@Zlength PointF) (before)) < (2 * n )))) (PreH24 : (((i + 1 ) <= 0) -> (lower_n < ((@Zlength PointF) (before))))),
  (PointFArray.full hull (2 * n ) ((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth k ((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all)) inhabitant)))) ((pointf_get_y ((Znth i sorted inhabitant)))))) (((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all)))) )
  **  (PointFArray.full pts n sorted )
|--
  EX (lower_2: (@list PointF))  (hull_all_2: (@list PointF)) ,
  “ (2 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= ((i - 1 ) + 1 )) ”
  &&  “ (((i - 1 ) + 1 ) <= (n - 1 )) ”
  &&  “ (2 <= lower_n) ”
  &&  “ (lower_n <= (k + 1 )) ”
  &&  “ ((k + 1 ) <= (2 * n )) ”
  &&  “ (lower_n = ((@Zlength PointF) (lower_2))) ”
  &&  “ (lower_2 = ((@sublist PointF) (0) (lower_n) (((@sublist PointF) (0) ((k + 1 )) (hull_all_2))))) ”
  &&  “ (((@Zlength PointF) (sorted)) = n) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) ) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) ) ”
  &&  “ forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) ))) ”
  &&  “ (pointf_xy_sorted sorted ) ”
  &&  “ (((@Zlength PointF) (hull_all_2)) = (2 * n )) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all_2)) ) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all_2)) ) ”
  &&  “ (pointf_upper_scan_inv sorted lower_2 ((@sublist PointF) (0) ((k + 1 )) (hull_all_2)) ((i - 1 ) + 1 ) (k + 1 ) lower_n ) ”
  &&  “ (lower_n <= n) ”
  &&  “ ((k + 1 ) <= (lower_n + (n - ((i - 1 ) + 1 ) ) )) ”
  &&  “ ((1 <= ((i - 1 ) + 1 )) -> ((k + 1 ) < (2 * n ))) ”
  &&  “ ((((i - 1 ) + 1 ) <= 0) -> (lower_n < (k + 1 ))) ”
  &&  (PointFArray.full pts n sorted )
  **  (PointFArray.full hull (2 * n ) hull_all_2 )
) \/
(
forall (sorted: (@list PointF)) (n: Z) (lower: (@list PointF)) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (lower_n: Z) (k: Z)  `(Inhabited PointF) (PreH1 : (k <= lower_n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i <= (n - 2 ))) (PreH6 : (2 <= lower_n)) (PreH7 : (lower_n <= k)) (PreH8 : (k < (2 * n ))) (PreH9 : (lower_n = ((@Zlength PointF) (lower)))) (PreH10 : (lower = ((@sublist PointF) (0) (lower_n) (((@sublist PointF) (0) (k) (hull_all)))))) (PreH11 : (((@Zlength PointF) (sorted)) = n)) (PreH12 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH13 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH14 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH15 : (pointf_xy_sorted sorted )) (PreH16 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH17 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH18 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH19 : (pointf_upper_pop_inv sorted lower before ((@sublist PointF) (0) (k) (hull_all)) i k lower_n )) (PreH20 : (lower_n <= ((@Zlength PointF) (before)))) (PreH21 : (lower_n <= n)) (PreH22 : (((@Zlength PointF) (before)) <= (lower_n + (n - (i + 1 ) ) ))) (PreH23 : ((1 <= (i + 1 )) -> (((@Zlength PointF) (before)) < (2 * n )))) (PreH24 : (((i + 1 ) <= 0) -> (lower_n < ((@Zlength PointF) (before))))),
  TT && emp 
|--
  “ (pointf_upper_scan_inv sorted ((@sublist PointF) (0) (lower_n) (((@sublist PointF) (0) ((k + 1 )) (((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth k ((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all)) inhabitant)))) ((pointf_get_y ((Znth i sorted inhabitant)))))) (((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all)))))))) ((@sublist PointF) (0) ((k + 1 )) (((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth k ((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all)) inhabitant)))) ((pointf_get_y ((Znth i sorted inhabitant)))))) (((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all)))))) ((i - 1 ) + 1 ) (k + 1 ) lower_n ) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth k ((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all)) inhabitant)))) ((pointf_get_y ((Znth i sorted inhabitant)))))) (((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all)))))) ) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth k ((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all)) inhabitant)))) ((pointf_get_y ((Znth i sorted inhabitant)))))) (((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all)))))) ) ”
  &&  “ (((@Zlength PointF) (((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth k ((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all)) inhabitant)))) ((pointf_get_y ((Znth i sorted inhabitant)))))) (((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all)))))) = (2 * n )) ”
  &&  “ (lower_n = ((@Zlength PointF) (((@sublist PointF) (0) (lower_n) (((@sublist PointF) (0) ((k + 1 )) (((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth k ((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all)) inhabitant)))) ((pointf_get_y ((Znth i sorted inhabitant)))))) (((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all))))))))))) ”
  &&  emp
).

Definition andrew_build_from_sorted_entail_wit_8_1_split_goal_1 :=
forall (sorted: (@list PointF)) (n: Z) (lower: (@list PointF)) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (lower_n: Z) (k: Z)  `(Inhabited PointF) (PreH1 : (k <= lower_n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i <= (n - 2 ))) (PreH6 : (2 <= lower_n)) (PreH7 : (lower_n <= k)) (PreH8 : (k < (2 * n ))) (PreH9 : (lower_n = ((@Zlength PointF) (lower)))) (PreH10 : (lower = ((@sublist PointF) (0) (lower_n) (((@sublist PointF) (0) (k) (hull_all)))))) (PreH11 : (((@Zlength PointF) (sorted)) = n)) (PreH12 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH13 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH14 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH15 : (pointf_xy_sorted sorted )) (PreH16 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH17 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH18 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH19 : (pointf_upper_pop_inv sorted lower before ((@sublist PointF) (0) (k) (hull_all)) i k lower_n )) (PreH20 : (lower_n <= ((@Zlength PointF) (before)))) (PreH21 : (lower_n <= n)) (PreH22 : (((@Zlength PointF) (before)) <= (lower_n + (n - (i + 1 ) ) ))) (PreH23 : ((1 <= (i + 1 )) -> (((@Zlength PointF) (before)) < (2 * n )))) (PreH24 : (((i + 1 ) <= 0) -> (lower_n < ((@Zlength PointF) (before))))),
  (pointf_upper_scan_inv sorted ((@sublist PointF) (0) (lower_n) (((@sublist PointF) (0) ((k + 1 )) (((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth k ((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all)) inhabitant)))) ((pointf_get_y ((Znth i sorted inhabitant)))))) (((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all)))))))) ((@sublist PointF) (0) ((k + 1 )) (((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth k ((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all)) inhabitant)))) ((pointf_get_y ((Znth i sorted inhabitant)))))) (((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all)))))) ((i - 1 ) + 1 ) (k + 1 ) lower_n )
.

Definition andrew_build_from_sorted_entail_wit_8_1_split_goal_2 :=
forall (sorted: (@list PointF)) (n: Z) (lower: (@list PointF)) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (lower_n: Z) (k: Z)  `(Inhabited PointF) (PreH1 : (k <= lower_n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i <= (n - 2 ))) (PreH6 : (2 <= lower_n)) (PreH7 : (lower_n <= k)) (PreH8 : (k < (2 * n ))) (PreH9 : (lower_n = ((@Zlength PointF) (lower)))) (PreH10 : (lower = ((@sublist PointF) (0) (lower_n) (((@sublist PointF) (0) (k) (hull_all)))))) (PreH11 : (((@Zlength PointF) (sorted)) = n)) (PreH12 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH13 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH14 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH15 : (pointf_xy_sorted sorted )) (PreH16 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH17 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH18 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH19 : (pointf_upper_pop_inv sorted lower before ((@sublist PointF) (0) (k) (hull_all)) i k lower_n )) (PreH20 : (lower_n <= ((@Zlength PointF) (before)))) (PreH21 : (lower_n <= n)) (PreH22 : (((@Zlength PointF) (before)) <= (lower_n + (n - (i + 1 ) ) ))) (PreH23 : ((1 <= (i + 1 )) -> (((@Zlength PointF) (before)) < (2 * n )))) (PreH24 : (((i + 1 ) <= 0) -> (lower_n < ((@Zlength PointF) (before))))),
  ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth k ((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all)) inhabitant)))) ((pointf_get_y ((Znth i sorted inhabitant)))))) (((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all)))))) )
.

Definition andrew_build_from_sorted_entail_wit_8_1_split_goal_3 :=
forall (sorted: (@list PointF)) (n: Z) (lower: (@list PointF)) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (lower_n: Z) (k: Z)  `(Inhabited PointF) (PreH1 : (k <= lower_n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i <= (n - 2 ))) (PreH6 : (2 <= lower_n)) (PreH7 : (lower_n <= k)) (PreH8 : (k < (2 * n ))) (PreH9 : (lower_n = ((@Zlength PointF) (lower)))) (PreH10 : (lower = ((@sublist PointF) (0) (lower_n) (((@sublist PointF) (0) (k) (hull_all)))))) (PreH11 : (((@Zlength PointF) (sorted)) = n)) (PreH12 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH13 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH14 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH15 : (pointf_xy_sorted sorted )) (PreH16 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH17 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH18 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH19 : (pointf_upper_pop_inv sorted lower before ((@sublist PointF) (0) (k) (hull_all)) i k lower_n )) (PreH20 : (lower_n <= ((@Zlength PointF) (before)))) (PreH21 : (lower_n <= n)) (PreH22 : (((@Zlength PointF) (before)) <= (lower_n + (n - (i + 1 ) ) ))) (PreH23 : ((1 <= (i + 1 )) -> (((@Zlength PointF) (before)) < (2 * n )))) (PreH24 : (((i + 1 ) <= 0) -> (lower_n < ((@Zlength PointF) (before))))),
  ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth k ((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all)) inhabitant)))) ((pointf_get_y ((Znth i sorted inhabitant)))))) (((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all)))))) )
.

Definition andrew_build_from_sorted_entail_wit_8_1_split_goal_4 :=
forall (sorted: (@list PointF)) (n: Z) (lower: (@list PointF)) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (lower_n: Z) (k: Z)  `(Inhabited PointF) (PreH1 : (k <= lower_n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i <= (n - 2 ))) (PreH6 : (2 <= lower_n)) (PreH7 : (lower_n <= k)) (PreH8 : (k < (2 * n ))) (PreH9 : (lower_n = ((@Zlength PointF) (lower)))) (PreH10 : (lower = ((@sublist PointF) (0) (lower_n) (((@sublist PointF) (0) (k) (hull_all)))))) (PreH11 : (((@Zlength PointF) (sorted)) = n)) (PreH12 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH13 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH14 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH15 : (pointf_xy_sorted sorted )) (PreH16 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH17 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH18 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH19 : (pointf_upper_pop_inv sorted lower before ((@sublist PointF) (0) (k) (hull_all)) i k lower_n )) (PreH20 : (lower_n <= ((@Zlength PointF) (before)))) (PreH21 : (lower_n <= n)) (PreH22 : (((@Zlength PointF) (before)) <= (lower_n + (n - (i + 1 ) ) ))) (PreH23 : ((1 <= (i + 1 )) -> (((@Zlength PointF) (before)) < (2 * n )))) (PreH24 : (((i + 1 ) <= 0) -> (lower_n < ((@Zlength PointF) (before))))),
  (((@Zlength PointF) (((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth k ((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all)) inhabitant)))) ((pointf_get_y ((Znth i sorted inhabitant)))))) (((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all)))))) = (2 * n ))
.

Definition andrew_build_from_sorted_entail_wit_8_1_split_goal_5 :=
forall (sorted: (@list PointF)) (n: Z) (lower: (@list PointF)) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (lower_n: Z) (k: Z)  `(Inhabited PointF) (PreH1 : (k <= lower_n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i <= (n - 2 ))) (PreH6 : (2 <= lower_n)) (PreH7 : (lower_n <= k)) (PreH8 : (k < (2 * n ))) (PreH9 : (lower_n = ((@Zlength PointF) (lower)))) (PreH10 : (lower = ((@sublist PointF) (0) (lower_n) (((@sublist PointF) (0) (k) (hull_all)))))) (PreH11 : (((@Zlength PointF) (sorted)) = n)) (PreH12 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH13 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH14 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH15 : (pointf_xy_sorted sorted )) (PreH16 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH17 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH18 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH19 : (pointf_upper_pop_inv sorted lower before ((@sublist PointF) (0) (k) (hull_all)) i k lower_n )) (PreH20 : (lower_n <= ((@Zlength PointF) (before)))) (PreH21 : (lower_n <= n)) (PreH22 : (((@Zlength PointF) (before)) <= (lower_n + (n - (i + 1 ) ) ))) (PreH23 : ((1 <= (i + 1 )) -> (((@Zlength PointF) (before)) < (2 * n )))) (PreH24 : (((i + 1 ) <= 0) -> (lower_n < ((@Zlength PointF) (before))))),
  (lower_n = ((@Zlength PointF) (((@sublist PointF) (0) (lower_n) (((@sublist PointF) (0) ((k + 1 )) (((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth k ((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all)) inhabitant)))) ((pointf_get_y ((Znth i sorted inhabitant)))))) (((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all)))))))))))
.

Definition andrew_build_from_sorted_entail_wit_8_2 :=
(
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (lower: (@list PointF)) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (lower_n: Z) (k: Z)  `(Inhabited PointF) (PreH1 : (fp32_gt (fp32_sub ((fp32_mul ((fp32_sub ((pointf_get_x ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant)))))) ((fp32_sub ((pointf_get_y ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant)))))))) ((fp32_mul ((fp32_sub ((pointf_get_y ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant)))))) ((fp32_sub ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant))))))))) (fp32_of_real ((0.0)%R)) )) (PreH2 : (k > lower_n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (0 <= i)) (PreH6 : (i <= (n - 2 ))) (PreH7 : (2 <= lower_n)) (PreH8 : (lower_n <= k)) (PreH9 : (k < (2 * n ))) (PreH10 : (lower_n = ((@Zlength PointF) (lower)))) (PreH11 : (lower = ((@sublist PointF) (0) (lower_n) (((@sublist PointF) (0) (k) (hull_all)))))) (PreH12 : (((@Zlength PointF) (sorted)) = n)) (PreH13 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH14 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH15 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH16 : (pointf_xy_sorted sorted )) (PreH17 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH18 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH19 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH20 : (pointf_upper_pop_inv sorted lower before ((@sublist PointF) (0) (k) (hull_all)) i k lower_n )) (PreH21 : (lower_n <= ((@Zlength PointF) (before)))) (PreH22 : (lower_n <= n)) (PreH23 : (((@Zlength PointF) (before)) <= (lower_n + (n - (i + 1 ) ) ))) (PreH24 : ((1 <= (i + 1 )) -> (((@Zlength PointF) (before)) < (2 * n )))) (PreH25 : (((i + 1 ) <= 0) -> (lower_n < ((@Zlength PointF) (before))))),
  (PointFArray.full hull (2 * n ) ((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth k ((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all)) inhabitant)))) ((pointf_get_y ((Znth i sorted inhabitant)))))) (((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all)))) )
  **  (PointFArray.full pts n sorted )
|--
  EX (lower_2: (@list PointF))  (hull_all_2: (@list PointF)) ,
  “ (2 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= ((i - 1 ) + 1 )) ”
  &&  “ (((i - 1 ) + 1 ) <= (n - 1 )) ”
  &&  “ (2 <= lower_n) ”
  &&  “ (lower_n <= (k + 1 )) ”
  &&  “ ((k + 1 ) <= (2 * n )) ”
  &&  “ (lower_n = ((@Zlength PointF) (lower_2))) ”
  &&  “ (lower_2 = ((@sublist PointF) (0) (lower_n) (((@sublist PointF) (0) ((k + 1 )) (hull_all_2))))) ”
  &&  “ (((@Zlength PointF) (sorted)) = n) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) ) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) ) ”
  &&  “ forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) ))) ”
  &&  “ (pointf_xy_sorted sorted ) ”
  &&  “ (((@Zlength PointF) (hull_all_2)) = (2 * n )) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all_2)) ) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all_2)) ) ”
  &&  “ (pointf_upper_scan_inv sorted lower_2 ((@sublist PointF) (0) ((k + 1 )) (hull_all_2)) ((i - 1 ) + 1 ) (k + 1 ) lower_n ) ”
  &&  “ (lower_n <= n) ”
  &&  “ ((k + 1 ) <= (lower_n + (n - ((i - 1 ) + 1 ) ) )) ”
  &&  “ ((1 <= ((i - 1 ) + 1 )) -> ((k + 1 ) < (2 * n ))) ”
  &&  “ ((((i - 1 ) + 1 ) <= 0) -> (lower_n < (k + 1 ))) ”
  &&  (PointFArray.full pts n sorted )
  **  (PointFArray.full hull (2 * n ) hull_all_2 )
) \/
(
forall (sorted: (@list PointF)) (n: Z) (lower: (@list PointF)) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (lower_n: Z) (k: Z)  `(Inhabited PointF) (PreH1 : (fp32_gt (fp32_sub ((fp32_mul ((fp32_sub ((pointf_get_x ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant)))))) ((fp32_sub ((pointf_get_y ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant)))))))) ((fp32_mul ((fp32_sub ((pointf_get_y ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant)))))) ((fp32_sub ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant))))))))) (fp32_of_real ((0.0)%R)) )) (PreH2 : (k > lower_n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (0 <= i)) (PreH6 : (i <= (n - 2 ))) (PreH7 : (2 <= lower_n)) (PreH8 : (lower_n <= k)) (PreH9 : (k < (2 * n ))) (PreH10 : (lower_n = ((@Zlength PointF) (lower)))) (PreH11 : (lower = ((@sublist PointF) (0) (lower_n) (((@sublist PointF) (0) (k) (hull_all)))))) (PreH12 : (((@Zlength PointF) (sorted)) = n)) (PreH13 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH14 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH15 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH16 : (pointf_xy_sorted sorted )) (PreH17 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH18 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH19 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH20 : (pointf_upper_pop_inv sorted lower before ((@sublist PointF) (0) (k) (hull_all)) i k lower_n )) (PreH21 : (lower_n <= ((@Zlength PointF) (before)))) (PreH22 : (lower_n <= n)) (PreH23 : (((@Zlength PointF) (before)) <= (lower_n + (n - (i + 1 ) ) ))) (PreH24 : ((1 <= (i + 1 )) -> (((@Zlength PointF) (before)) < (2 * n )))) (PreH25 : (((i + 1 ) <= 0) -> (lower_n < ((@Zlength PointF) (before))))),
  TT && emp 
|--
  “ ((1 <= ((i - 1 ) + 1 )) -> ((k + 1 ) < (2 * n ))) ”
  &&  “ ((k + 1 ) <= (lower_n + (n - ((i - 1 ) + 1 ) ) )) ”
  &&  “ (pointf_upper_scan_inv sorted ((@sublist PointF) (0) (lower_n) (((@sublist PointF) (0) ((k + 1 )) (((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth k ((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all)) inhabitant)))) ((pointf_get_y ((Znth i sorted inhabitant)))))) (((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all)))))))) ((@sublist PointF) (0) ((k + 1 )) (((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth k ((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all)) inhabitant)))) ((pointf_get_y ((Znth i sorted inhabitant)))))) (((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all)))))) ((i - 1 ) + 1 ) (k + 1 ) lower_n ) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth k ((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all)) inhabitant)))) ((pointf_get_y ((Znth i sorted inhabitant)))))) (((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all)))))) ) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth k ((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all)) inhabitant)))) ((pointf_get_y ((Znth i sorted inhabitant)))))) (((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all)))))) ) ”
  &&  “ (((@Zlength PointF) (((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth k ((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all)) inhabitant)))) ((pointf_get_y ((Znth i sorted inhabitant)))))) (((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all)))))) = (2 * n )) ”
  &&  “ (lower_n = ((@Zlength PointF) (((@sublist PointF) (0) (lower_n) (((@sublist PointF) (0) ((k + 1 )) (((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth k ((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all)) inhabitant)))) ((pointf_get_y ((Znth i sorted inhabitant)))))) (((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all))))))))))) ”
  &&  emp
).

Definition andrew_build_from_sorted_entail_wit_8_2_split_goal_1 :=
forall (sorted: (@list PointF)) (n: Z) (lower: (@list PointF)) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (lower_n: Z) (k: Z)  `(Inhabited PointF) (PreH1 : (fp32_gt (fp32_sub ((fp32_mul ((fp32_sub ((pointf_get_x ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant)))))) ((fp32_sub ((pointf_get_y ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant)))))))) ((fp32_mul ((fp32_sub ((pointf_get_y ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant)))))) ((fp32_sub ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant))))))))) (fp32_of_real ((0.0)%R)) )) (PreH2 : (k > lower_n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (0 <= i)) (PreH6 : (i <= (n - 2 ))) (PreH7 : (2 <= lower_n)) (PreH8 : (lower_n <= k)) (PreH9 : (k < (2 * n ))) (PreH10 : (lower_n = ((@Zlength PointF) (lower)))) (PreH11 : (lower = ((@sublist PointF) (0) (lower_n) (((@sublist PointF) (0) (k) (hull_all)))))) (PreH12 : (((@Zlength PointF) (sorted)) = n)) (PreH13 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH14 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH15 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH16 : (pointf_xy_sorted sorted )) (PreH17 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH18 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH19 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH20 : (pointf_upper_pop_inv sorted lower before ((@sublist PointF) (0) (k) (hull_all)) i k lower_n )) (PreH21 : (lower_n <= ((@Zlength PointF) (before)))) (PreH22 : (lower_n <= n)) (PreH23 : (((@Zlength PointF) (before)) <= (lower_n + (n - (i + 1 ) ) ))) (PreH24 : ((1 <= (i + 1 )) -> (((@Zlength PointF) (before)) < (2 * n )))) (PreH25 : (((i + 1 ) <= 0) -> (lower_n < ((@Zlength PointF) (before))))),
  ((1 <= ((i - 1 ) + 1 )) -> ((k + 1 ) < (2 * n )))
.

Definition andrew_build_from_sorted_entail_wit_8_2_split_goal_2 :=
forall (sorted: (@list PointF)) (n: Z) (lower: (@list PointF)) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (lower_n: Z) (k: Z)  `(Inhabited PointF) (PreH1 : (fp32_gt (fp32_sub ((fp32_mul ((fp32_sub ((pointf_get_x ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant)))))) ((fp32_sub ((pointf_get_y ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant)))))))) ((fp32_mul ((fp32_sub ((pointf_get_y ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant)))))) ((fp32_sub ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant))))))))) (fp32_of_real ((0.0)%R)) )) (PreH2 : (k > lower_n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (0 <= i)) (PreH6 : (i <= (n - 2 ))) (PreH7 : (2 <= lower_n)) (PreH8 : (lower_n <= k)) (PreH9 : (k < (2 * n ))) (PreH10 : (lower_n = ((@Zlength PointF) (lower)))) (PreH11 : (lower = ((@sublist PointF) (0) (lower_n) (((@sublist PointF) (0) (k) (hull_all)))))) (PreH12 : (((@Zlength PointF) (sorted)) = n)) (PreH13 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH14 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH15 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH16 : (pointf_xy_sorted sorted )) (PreH17 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH18 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH19 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH20 : (pointf_upper_pop_inv sorted lower before ((@sublist PointF) (0) (k) (hull_all)) i k lower_n )) (PreH21 : (lower_n <= ((@Zlength PointF) (before)))) (PreH22 : (lower_n <= n)) (PreH23 : (((@Zlength PointF) (before)) <= (lower_n + (n - (i + 1 ) ) ))) (PreH24 : ((1 <= (i + 1 )) -> (((@Zlength PointF) (before)) < (2 * n )))) (PreH25 : (((i + 1 ) <= 0) -> (lower_n < ((@Zlength PointF) (before))))),
  ((k + 1 ) <= (lower_n + (n - ((i - 1 ) + 1 ) ) ))
.

Definition andrew_build_from_sorted_entail_wit_8_2_split_goal_3 :=
forall (sorted: (@list PointF)) (n: Z) (lower: (@list PointF)) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (lower_n: Z) (k: Z)  `(Inhabited PointF) (PreH1 : (fp32_gt (fp32_sub ((fp32_mul ((fp32_sub ((pointf_get_x ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant)))))) ((fp32_sub ((pointf_get_y ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant)))))))) ((fp32_mul ((fp32_sub ((pointf_get_y ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant)))))) ((fp32_sub ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant))))))))) (fp32_of_real ((0.0)%R)) )) (PreH2 : (k > lower_n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (0 <= i)) (PreH6 : (i <= (n - 2 ))) (PreH7 : (2 <= lower_n)) (PreH8 : (lower_n <= k)) (PreH9 : (k < (2 * n ))) (PreH10 : (lower_n = ((@Zlength PointF) (lower)))) (PreH11 : (lower = ((@sublist PointF) (0) (lower_n) (((@sublist PointF) (0) (k) (hull_all)))))) (PreH12 : (((@Zlength PointF) (sorted)) = n)) (PreH13 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH14 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH15 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH16 : (pointf_xy_sorted sorted )) (PreH17 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH18 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH19 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH20 : (pointf_upper_pop_inv sorted lower before ((@sublist PointF) (0) (k) (hull_all)) i k lower_n )) (PreH21 : (lower_n <= ((@Zlength PointF) (before)))) (PreH22 : (lower_n <= n)) (PreH23 : (((@Zlength PointF) (before)) <= (lower_n + (n - (i + 1 ) ) ))) (PreH24 : ((1 <= (i + 1 )) -> (((@Zlength PointF) (before)) < (2 * n )))) (PreH25 : (((i + 1 ) <= 0) -> (lower_n < ((@Zlength PointF) (before))))),
  (pointf_upper_scan_inv sorted ((@sublist PointF) (0) (lower_n) (((@sublist PointF) (0) ((k + 1 )) (((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth k ((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all)) inhabitant)))) ((pointf_get_y ((Znth i sorted inhabitant)))))) (((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all)))))))) ((@sublist PointF) (0) ((k + 1 )) (((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth k ((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all)) inhabitant)))) ((pointf_get_y ((Znth i sorted inhabitant)))))) (((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all)))))) ((i - 1 ) + 1 ) (k + 1 ) lower_n )
.

Definition andrew_build_from_sorted_entail_wit_8_2_split_goal_4 :=
forall (sorted: (@list PointF)) (n: Z) (lower: (@list PointF)) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (lower_n: Z) (k: Z)  `(Inhabited PointF) (PreH1 : (fp32_gt (fp32_sub ((fp32_mul ((fp32_sub ((pointf_get_x ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant)))))) ((fp32_sub ((pointf_get_y ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant)))))))) ((fp32_mul ((fp32_sub ((pointf_get_y ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant)))))) ((fp32_sub ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant))))))))) (fp32_of_real ((0.0)%R)) )) (PreH2 : (k > lower_n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (0 <= i)) (PreH6 : (i <= (n - 2 ))) (PreH7 : (2 <= lower_n)) (PreH8 : (lower_n <= k)) (PreH9 : (k < (2 * n ))) (PreH10 : (lower_n = ((@Zlength PointF) (lower)))) (PreH11 : (lower = ((@sublist PointF) (0) (lower_n) (((@sublist PointF) (0) (k) (hull_all)))))) (PreH12 : (((@Zlength PointF) (sorted)) = n)) (PreH13 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH14 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH15 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH16 : (pointf_xy_sorted sorted )) (PreH17 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH18 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH19 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH20 : (pointf_upper_pop_inv sorted lower before ((@sublist PointF) (0) (k) (hull_all)) i k lower_n )) (PreH21 : (lower_n <= ((@Zlength PointF) (before)))) (PreH22 : (lower_n <= n)) (PreH23 : (((@Zlength PointF) (before)) <= (lower_n + (n - (i + 1 ) ) ))) (PreH24 : ((1 <= (i + 1 )) -> (((@Zlength PointF) (before)) < (2 * n )))) (PreH25 : (((i + 1 ) <= 0) -> (lower_n < ((@Zlength PointF) (before))))),
  ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth k ((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all)) inhabitant)))) ((pointf_get_y ((Znth i sorted inhabitant)))))) (((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all)))))) )
.

Definition andrew_build_from_sorted_entail_wit_8_2_split_goal_5 :=
forall (sorted: (@list PointF)) (n: Z) (lower: (@list PointF)) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (lower_n: Z) (k: Z)  `(Inhabited PointF) (PreH1 : (fp32_gt (fp32_sub ((fp32_mul ((fp32_sub ((pointf_get_x ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant)))))) ((fp32_sub ((pointf_get_y ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant)))))))) ((fp32_mul ((fp32_sub ((pointf_get_y ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant)))))) ((fp32_sub ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant))))))))) (fp32_of_real ((0.0)%R)) )) (PreH2 : (k > lower_n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (0 <= i)) (PreH6 : (i <= (n - 2 ))) (PreH7 : (2 <= lower_n)) (PreH8 : (lower_n <= k)) (PreH9 : (k < (2 * n ))) (PreH10 : (lower_n = ((@Zlength PointF) (lower)))) (PreH11 : (lower = ((@sublist PointF) (0) (lower_n) (((@sublist PointF) (0) (k) (hull_all)))))) (PreH12 : (((@Zlength PointF) (sorted)) = n)) (PreH13 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH14 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH15 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH16 : (pointf_xy_sorted sorted )) (PreH17 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH18 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH19 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH20 : (pointf_upper_pop_inv sorted lower before ((@sublist PointF) (0) (k) (hull_all)) i k lower_n )) (PreH21 : (lower_n <= ((@Zlength PointF) (before)))) (PreH22 : (lower_n <= n)) (PreH23 : (((@Zlength PointF) (before)) <= (lower_n + (n - (i + 1 ) ) ))) (PreH24 : ((1 <= (i + 1 )) -> (((@Zlength PointF) (before)) < (2 * n )))) (PreH25 : (((i + 1 ) <= 0) -> (lower_n < ((@Zlength PointF) (before))))),
  ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth k ((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all)) inhabitant)))) ((pointf_get_y ((Znth i sorted inhabitant)))))) (((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all)))))) )
.

Definition andrew_build_from_sorted_entail_wit_8_2_split_goal_6 :=
forall (sorted: (@list PointF)) (n: Z) (lower: (@list PointF)) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (lower_n: Z) (k: Z)  `(Inhabited PointF) (PreH1 : (fp32_gt (fp32_sub ((fp32_mul ((fp32_sub ((pointf_get_x ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant)))))) ((fp32_sub ((pointf_get_y ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant)))))))) ((fp32_mul ((fp32_sub ((pointf_get_y ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant)))))) ((fp32_sub ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant))))))))) (fp32_of_real ((0.0)%R)) )) (PreH2 : (k > lower_n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (0 <= i)) (PreH6 : (i <= (n - 2 ))) (PreH7 : (2 <= lower_n)) (PreH8 : (lower_n <= k)) (PreH9 : (k < (2 * n ))) (PreH10 : (lower_n = ((@Zlength PointF) (lower)))) (PreH11 : (lower = ((@sublist PointF) (0) (lower_n) (((@sublist PointF) (0) (k) (hull_all)))))) (PreH12 : (((@Zlength PointF) (sorted)) = n)) (PreH13 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH14 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH15 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH16 : (pointf_xy_sorted sorted )) (PreH17 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH18 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH19 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH20 : (pointf_upper_pop_inv sorted lower before ((@sublist PointF) (0) (k) (hull_all)) i k lower_n )) (PreH21 : (lower_n <= ((@Zlength PointF) (before)))) (PreH22 : (lower_n <= n)) (PreH23 : (((@Zlength PointF) (before)) <= (lower_n + (n - (i + 1 ) ) ))) (PreH24 : ((1 <= (i + 1 )) -> (((@Zlength PointF) (before)) < (2 * n )))) (PreH25 : (((i + 1 ) <= 0) -> (lower_n < ((@Zlength PointF) (before))))),
  (((@Zlength PointF) (((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth k ((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all)) inhabitant)))) ((pointf_get_y ((Znth i sorted inhabitant)))))) (((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all)))))) = (2 * n ))
.

Definition andrew_build_from_sorted_entail_wit_8_2_split_goal_7 :=
forall (sorted: (@list PointF)) (n: Z) (lower: (@list PointF)) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (lower_n: Z) (k: Z)  `(Inhabited PointF) (PreH1 : (fp32_gt (fp32_sub ((fp32_mul ((fp32_sub ((pointf_get_x ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant)))))) ((fp32_sub ((pointf_get_y ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant)))))))) ((fp32_mul ((fp32_sub ((pointf_get_y ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant)))))) ((fp32_sub ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant))))))))) (fp32_of_real ((0.0)%R)) )) (PreH2 : (k > lower_n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (0 <= i)) (PreH6 : (i <= (n - 2 ))) (PreH7 : (2 <= lower_n)) (PreH8 : (lower_n <= k)) (PreH9 : (k < (2 * n ))) (PreH10 : (lower_n = ((@Zlength PointF) (lower)))) (PreH11 : (lower = ((@sublist PointF) (0) (lower_n) (((@sublist PointF) (0) (k) (hull_all)))))) (PreH12 : (((@Zlength PointF) (sorted)) = n)) (PreH13 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH14 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH15 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH16 : (pointf_xy_sorted sorted )) (PreH17 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH18 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH19 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH20 : (pointf_upper_pop_inv sorted lower before ((@sublist PointF) (0) (k) (hull_all)) i k lower_n )) (PreH21 : (lower_n <= ((@Zlength PointF) (before)))) (PreH22 : (lower_n <= n)) (PreH23 : (((@Zlength PointF) (before)) <= (lower_n + (n - (i + 1 ) ) ))) (PreH24 : ((1 <= (i + 1 )) -> (((@Zlength PointF) (before)) < (2 * n )))) (PreH25 : (((i + 1 ) <= 0) -> (lower_n < ((@Zlength PointF) (before))))),
  (lower_n = ((@Zlength PointF) (((@sublist PointF) (0) (lower_n) (((@sublist PointF) (0) ((k + 1 )) (((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth k ((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all)) inhabitant)))) ((pointf_get_y ((Znth i sorted inhabitant)))))) (((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all)))))))))))
.

Definition andrew_build_from_sorted_return_wit_1 :=
(
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (lower: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (lower_n: Z) (k: Z)  (PreH1 : (i < 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= (i + 1 ))) (PreH5 : ((i + 1 ) <= (n - 1 ))) (PreH6 : (2 <= lower_n)) (PreH7 : (lower_n <= k)) (PreH8 : (k <= (2 * n ))) (PreH9 : (lower_n = ((@Zlength PointF) (lower)))) (PreH10 : (lower = ((@sublist PointF) (0) (lower_n) (((@sublist PointF) (0) (k) (hull_all)))))) (PreH11 : (((@Zlength PointF) (sorted)) = n)) (PreH12 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH13 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH14 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH15 : (pointf_xy_sorted sorted )) (PreH16 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH17 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH18 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH19 : (pointf_upper_scan_inv sorted lower ((@sublist PointF) (0) (k) (hull_all)) (i + 1 ) k lower_n )) (PreH20 : (lower_n <= n)) (PreH21 : (k <= (lower_n + (n - (i + 1 ) ) ))) (PreH22 : ((1 <= (i + 1 )) -> (k < (2 * n )))) (PreH23 : (((i + 1 ) <= 0) -> (lower_n < k))),
  (PointFArray.full pts n sorted )
  **  (PointFArray.full hull (2 * n ) hull_all )
|--
  EX (pts_out: (@list PointF))  (hull_all_2: (@list PointF))  (out: (@list PointF)) ,
  “ (out = ((@sublist PointF) (0) ((k - 1 )) (hull_all_2))) ”
  &&  “ (((@Zlength PointF) (out)) = (k - 1 )) ”
  &&  “ (is_andrew_hull_float sorted pts_out out ) ”
  &&  (PointFArray.full pts n pts_out )
  **  (PointFArray.full hull (2 * n ) hull_all_2 )
) \/
(
forall (sorted: (@list PointF)) (n: Z) (lower: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (lower_n: Z) (k: Z)  (PreH1 : (i < 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= (i + 1 ))) (PreH5 : ((i + 1 ) <= (n - 1 ))) (PreH6 : (2 <= lower_n)) (PreH7 : (lower_n <= k)) (PreH8 : (k <= (2 * n ))) (PreH9 : (lower_n = ((@Zlength PointF) (lower)))) (PreH10 : (lower = ((@sublist PointF) (0) (lower_n) (((@sublist PointF) (0) (k) (hull_all)))))) (PreH11 : (((@Zlength PointF) (sorted)) = n)) (PreH12 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH13 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH14 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH15 : (pointf_xy_sorted sorted )) (PreH16 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH17 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH18 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH19 : (pointf_upper_scan_inv sorted lower ((@sublist PointF) (0) (k) (hull_all)) (i + 1 ) k lower_n )) (PreH20 : (lower_n <= n)) (PreH21 : (k <= (lower_n + (n - (i + 1 ) ) ))) (PreH22 : ((1 <= (i + 1 )) -> (k < (2 * n )))) (PreH23 : (((i + 1 ) <= 0) -> (lower_n < k))),
  TT && emp 
|--
  “ (is_andrew_hull_float sorted sorted ((@sublist PointF) (0) ((k - 1 )) (hull_all)) ) ”
  &&  “ (((@Zlength PointF) (((@sublist PointF) (0) ((k - 1 )) (hull_all)))) = (k - 1 )) ”
  &&  emp
).

Definition andrew_build_from_sorted_return_wit_1_split_goal_1 :=
forall (sorted: (@list PointF)) (n: Z) (lower: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (lower_n: Z) (k: Z)  (PreH1 : (i < 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= (i + 1 ))) (PreH5 : ((i + 1 ) <= (n - 1 ))) (PreH6 : (2 <= lower_n)) (PreH7 : (lower_n <= k)) (PreH8 : (k <= (2 * n ))) (PreH9 : (lower_n = ((@Zlength PointF) (lower)))) (PreH10 : (lower = ((@sublist PointF) (0) (lower_n) (((@sublist PointF) (0) (k) (hull_all)))))) (PreH11 : (((@Zlength PointF) (sorted)) = n)) (PreH12 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH13 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH14 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH15 : (pointf_xy_sorted sorted )) (PreH16 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH17 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH18 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH19 : (pointf_upper_scan_inv sorted lower ((@sublist PointF) (0) (k) (hull_all)) (i + 1 ) k lower_n )) (PreH20 : (lower_n <= n)) (PreH21 : (k <= (lower_n + (n - (i + 1 ) ) ))) (PreH22 : ((1 <= (i + 1 )) -> (k < (2 * n )))) (PreH23 : (((i + 1 ) <= 0) -> (lower_n < k))),
  (is_andrew_hull_float sorted sorted ((@sublist PointF) (0) ((k - 1 )) (hull_all)) )
.

Definition andrew_build_from_sorted_return_wit_1_split_goal_2 :=
forall (sorted: (@list PointF)) (n: Z) (lower: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (lower_n: Z) (k: Z)  (PreH1 : (i < 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= (i + 1 ))) (PreH5 : ((i + 1 ) <= (n - 1 ))) (PreH6 : (2 <= lower_n)) (PreH7 : (lower_n <= k)) (PreH8 : (k <= (2 * n ))) (PreH9 : (lower_n = ((@Zlength PointF) (lower)))) (PreH10 : (lower = ((@sublist PointF) (0) (lower_n) (((@sublist PointF) (0) (k) (hull_all)))))) (PreH11 : (((@Zlength PointF) (sorted)) = n)) (PreH12 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH13 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH14 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH15 : (pointf_xy_sorted sorted )) (PreH16 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH17 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH18 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH19 : (pointf_upper_scan_inv sorted lower ((@sublist PointF) (0) (k) (hull_all)) (i + 1 ) k lower_n )) (PreH20 : (lower_n <= n)) (PreH21 : (k <= (lower_n + (n - (i + 1 ) ) ))) (PreH22 : ((1 <= (i + 1 )) -> (k < (2 * n )))) (PreH23 : (((i + 1 ) <= 0) -> (lower_n < k))),
  (((@Zlength PointF) (((@sublist PointF) (0) ((k - 1 )) (hull_all)))) = (k - 1 ))
.

Definition andrew_build_from_sorted_partial_solve_wit_1 :=
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (k: Z)  `(Inhabited PointF) (PreH1 : (k >= 2)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (0 <= k)) (PreH7 : (k <= i)) (PreH8 : (((@Zlength PointF) (sorted)) = n)) (PreH9 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH10 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH11 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH12 : (pointf_xy_sorted sorted )) (PreH13 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH14 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH15 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH16 : (pointf_lower_pop_inv sorted before ((@sublist PointF) (0) (k) (hull_all)) i k )),
  (PointFArray.full pts n sorted )
  **  (PointFArray.full hull (2 * n ) hull_all )
|--
  “ (k >= 2) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= i) ”
  &&  “ (((@Zlength PointF) (sorted)) = n) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) ) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) ) ”
  &&  “ forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) ))) ”
  &&  “ (pointf_xy_sorted sorted ) ”
  &&  “ (((@Zlength PointF) (hull_all)) = (2 * n )) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) ) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) ) ”
  &&  “ (pointf_lower_pop_inv sorted before ((@sublist PointF) (0) (k) (hull_all)) i k ) ”
  &&  ((&(((hull + ((k - 1 ) * sizeof( "PointF" ))))  # "PointF" ->ₛ "x")) # Float  |-> (pointf_get_x ((Znth (k - 1 ) hull_all inhabitant))))
  **  (PointFArray.missing_i hull (k - 1 ) 0 (2 * n ) hull_all )
  **  ((&(((hull + ((k - 1 ) * sizeof( "PointF" ))))  # "PointF" ->ₛ "y")) # Float  |-> (pointf_get_y ((Znth (k - 1 ) hull_all inhabitant))))
  **  (PointFArray.full pts n sorted )
.

Definition andrew_build_from_sorted_partial_solve_wit_2 :=
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (k: Z)  `(Inhabited PointF) (PreH1 : (k >= 2)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (0 <= k)) (PreH7 : (k <= i)) (PreH8 : (((@Zlength PointF) (sorted)) = n)) (PreH9 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH10 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH11 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH12 : (pointf_xy_sorted sorted )) (PreH13 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH14 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH15 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH16 : (pointf_lower_pop_inv sorted before ((@sublist PointF) (0) (k) (hull_all)) i k )),
  (PointFArray.full hull (2 * n ) hull_all )
  **  (PointFArray.full pts n sorted )
|--
  “ (k >= 2) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= i) ”
  &&  “ (((@Zlength PointF) (sorted)) = n) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) ) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) ) ”
  &&  “ forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) ))) ”
  &&  “ (pointf_xy_sorted sorted ) ”
  &&  “ (((@Zlength PointF) (hull_all)) = (2 * n )) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) ) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) ) ”
  &&  “ (pointf_lower_pop_inv sorted before ((@sublist PointF) (0) (k) (hull_all)) i k ) ”
  &&  ((&(((hull + ((k - 2 ) * sizeof( "PointF" ))))  # "PointF" ->ₛ "x")) # Float  |-> (pointf_get_x ((Znth (k - 2 ) hull_all inhabitant))))
  **  (PointFArray.missing_i hull (k - 2 ) 0 (2 * n ) hull_all )
  **  ((&(((hull + ((k - 2 ) * sizeof( "PointF" ))))  # "PointF" ->ₛ "y")) # Float  |-> (pointf_get_y ((Znth (k - 2 ) hull_all inhabitant))))
  **  (PointFArray.full pts n sorted )
.

Definition andrew_build_from_sorted_partial_solve_wit_3 :=
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (k: Z)  `(Inhabited PointF) (PreH1 : (k >= 2)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (0 <= k)) (PreH7 : (k <= i)) (PreH8 : (((@Zlength PointF) (sorted)) = n)) (PreH9 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH10 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH11 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH12 : (pointf_xy_sorted sorted )) (PreH13 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH14 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH15 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH16 : (pointf_lower_pop_inv sorted before ((@sublist PointF) (0) (k) (hull_all)) i k )),
  (PointFArray.full hull (2 * n ) hull_all )
  **  (PointFArray.full pts n sorted )
|--
  “ (k >= 2) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= i) ”
  &&  “ (((@Zlength PointF) (sorted)) = n) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) ) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) ) ”
  &&  “ forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) ))) ”
  &&  “ (pointf_xy_sorted sorted ) ”
  &&  “ (((@Zlength PointF) (hull_all)) = (2 * n )) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) ) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) ) ”
  &&  “ (pointf_lower_pop_inv sorted before ((@sublist PointF) (0) (k) (hull_all)) i k ) ”
  &&  ((&(((pts + (i * sizeof( "PointF" ))))  # "PointF" ->ₛ "y")) # Float  |-> (pointf_get_y ((Znth i sorted inhabitant))))
  **  (PointFArray.missing_i pts i 0 n sorted )
  **  ((&(((pts + (i * sizeof( "PointF" ))))  # "PointF" ->ₛ "x")) # Float  |-> (pointf_get_x ((Znth i sorted inhabitant))))
  **  (PointFArray.full hull (2 * n ) hull_all )
.

Definition andrew_build_from_sorted_partial_solve_wit_4 :=
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (k: Z)  `(Inhabited PointF) (PreH1 : (k >= 2)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (0 <= k)) (PreH7 : (k <= i)) (PreH8 : (((@Zlength PointF) (sorted)) = n)) (PreH9 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH10 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH11 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH12 : (pointf_xy_sorted sorted )) (PreH13 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH14 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH15 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH16 : (pointf_lower_pop_inv sorted before ((@sublist PointF) (0) (k) (hull_all)) i k )),
  (PointFArray.full pts n sorted )
  **  (PointFArray.full hull (2 * n ) hull_all )
|--
  “ (k >= 2) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= i) ”
  &&  “ (((@Zlength PointF) (sorted)) = n) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) ) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) ) ”
  &&  “ forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) ))) ”
  &&  “ (pointf_xy_sorted sorted ) ”
  &&  “ (((@Zlength PointF) (hull_all)) = (2 * n )) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) ) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) ) ”
  &&  “ (pointf_lower_pop_inv sorted before ((@sublist PointF) (0) (k) (hull_all)) i k ) ”
  &&  ((&(((hull + ((k - 2 ) * sizeof( "PointF" ))))  # "PointF" ->ₛ "y")) # Float  |-> (pointf_get_y ((Znth (k - 2 ) hull_all inhabitant))))
  **  (PointFArray.missing_i hull (k - 2 ) 0 (2 * n ) hull_all )
  **  ((&(((hull + ((k - 2 ) * sizeof( "PointF" ))))  # "PointF" ->ₛ "x")) # Float  |-> (pointf_get_x ((Znth (k - 2 ) hull_all inhabitant))))
  **  (PointFArray.full pts n sorted )
.

Definition andrew_build_from_sorted_partial_solve_wit_5 :=
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (k: Z)  `(Inhabited PointF) (PreH1 : (k >= 2)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (0 <= k)) (PreH7 : (k <= i)) (PreH8 : (((@Zlength PointF) (sorted)) = n)) (PreH9 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH10 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH11 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH12 : (pointf_xy_sorted sorted )) (PreH13 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH14 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH15 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH16 : (pointf_lower_pop_inv sorted before ((@sublist PointF) (0) (k) (hull_all)) i k )),
  (PointFArray.full hull (2 * n ) hull_all )
  **  (PointFArray.full pts n sorted )
|--
  “ (k >= 2) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= i) ”
  &&  “ (((@Zlength PointF) (sorted)) = n) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) ) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) ) ”
  &&  “ forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) ))) ”
  &&  “ (pointf_xy_sorted sorted ) ”
  &&  “ (((@Zlength PointF) (hull_all)) = (2 * n )) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) ) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) ) ”
  &&  “ (pointf_lower_pop_inv sorted before ((@sublist PointF) (0) (k) (hull_all)) i k ) ”
  &&  ((&(((hull + ((k - 1 ) * sizeof( "PointF" ))))  # "PointF" ->ₛ "y")) # Float  |-> (pointf_get_y ((Znth (k - 1 ) hull_all inhabitant))))
  **  (PointFArray.missing_i hull (k - 1 ) 0 (2 * n ) hull_all )
  **  ((&(((hull + ((k - 1 ) * sizeof( "PointF" ))))  # "PointF" ->ₛ "x")) # Float  |-> (pointf_get_x ((Znth (k - 1 ) hull_all inhabitant))))
  **  (PointFArray.full pts n sorted )
.

Definition andrew_build_from_sorted_partial_solve_wit_6 :=
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (k: Z)  `(Inhabited PointF) (PreH1 : (k >= 2)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (0 <= k)) (PreH7 : (k <= i)) (PreH8 : (((@Zlength PointF) (sorted)) = n)) (PreH9 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH10 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH11 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH12 : (pointf_xy_sorted sorted )) (PreH13 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH14 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH15 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH16 : (pointf_lower_pop_inv sorted before ((@sublist PointF) (0) (k) (hull_all)) i k )),
  (PointFArray.full hull (2 * n ) hull_all )
  **  (PointFArray.full pts n sorted )
|--
  “ (k >= 2) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= i) ”
  &&  “ (((@Zlength PointF) (sorted)) = n) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) ) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) ) ”
  &&  “ forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) ))) ”
  &&  “ (pointf_xy_sorted sorted ) ”
  &&  “ (((@Zlength PointF) (hull_all)) = (2 * n )) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) ) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) ) ”
  &&  “ (pointf_lower_pop_inv sorted before ((@sublist PointF) (0) (k) (hull_all)) i k ) ”
  &&  ((&(((hull + ((k - 2 ) * sizeof( "PointF" ))))  # "PointF" ->ₛ "y")) # Float  |-> (pointf_get_y ((Znth (k - 2 ) hull_all inhabitant))))
  **  (PointFArray.missing_i hull (k - 2 ) 0 (2 * n ) hull_all )
  **  ((&(((hull + ((k - 2 ) * sizeof( "PointF" ))))  # "PointF" ->ₛ "x")) # Float  |-> (pointf_get_x ((Znth (k - 2 ) hull_all inhabitant))))
  **  (PointFArray.full pts n sorted )
.

Definition andrew_build_from_sorted_partial_solve_wit_7 :=
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (k: Z)  `(Inhabited PointF) (PreH1 : (k >= 2)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (0 <= k)) (PreH7 : (k <= i)) (PreH8 : (((@Zlength PointF) (sorted)) = n)) (PreH9 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH10 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH11 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH12 : (pointf_xy_sorted sorted )) (PreH13 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH14 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH15 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH16 : (pointf_lower_pop_inv sorted before ((@sublist PointF) (0) (k) (hull_all)) i k )),
  (PointFArray.full hull (2 * n ) hull_all )
  **  (PointFArray.full pts n sorted )
|--
  “ (k >= 2) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= i) ”
  &&  “ (((@Zlength PointF) (sorted)) = n) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) ) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) ) ”
  &&  “ forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) ))) ”
  &&  “ (pointf_xy_sorted sorted ) ”
  &&  “ (((@Zlength PointF) (hull_all)) = (2 * n )) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) ) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) ) ”
  &&  “ (pointf_lower_pop_inv sorted before ((@sublist PointF) (0) (k) (hull_all)) i k ) ”
  &&  ((&(((pts + (i * sizeof( "PointF" ))))  # "PointF" ->ₛ "x")) # Float  |-> (pointf_get_x ((Znth i sorted inhabitant))))
  **  (PointFArray.missing_i pts i 0 n sorted )
  **  ((&(((pts + (i * sizeof( "PointF" ))))  # "PointF" ->ₛ "y")) # Float  |-> (pointf_get_y ((Znth i sorted inhabitant))))
  **  (PointFArray.full hull (2 * n ) hull_all )
.

Definition andrew_build_from_sorted_partial_solve_wit_8 :=
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (k: Z)  `(Inhabited PointF) (PreH1 : (k >= 2)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (0 <= k)) (PreH7 : (k <= i)) (PreH8 : (((@Zlength PointF) (sorted)) = n)) (PreH9 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH10 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH11 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH12 : (pointf_xy_sorted sorted )) (PreH13 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH14 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH15 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH16 : (pointf_lower_pop_inv sorted before ((@sublist PointF) (0) (k) (hull_all)) i k )),
  (PointFArray.full pts n sorted )
  **  (PointFArray.full hull (2 * n ) hull_all )
|--
  “ (k >= 2) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= i) ”
  &&  “ (((@Zlength PointF) (sorted)) = n) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) ) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) ) ”
  &&  “ forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) ))) ”
  &&  “ (pointf_xy_sorted sorted ) ”
  &&  “ (((@Zlength PointF) (hull_all)) = (2 * n )) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) ) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) ) ”
  &&  “ (pointf_lower_pop_inv sorted before ((@sublist PointF) (0) (k) (hull_all)) i k ) ”
  &&  ((&(((hull + ((k - 2 ) * sizeof( "PointF" ))))  # "PointF" ->ₛ "x")) # Float  |-> (pointf_get_x ((Znth (k - 2 ) hull_all inhabitant))))
  **  (PointFArray.missing_i hull (k - 2 ) 0 (2 * n ) hull_all )
  **  ((&(((hull + ((k - 2 ) * sizeof( "PointF" ))))  # "PointF" ->ₛ "y")) # Float  |-> (pointf_get_y ((Znth (k - 2 ) hull_all inhabitant))))
  **  (PointFArray.full pts n sorted )
.

Definition andrew_build_from_sorted_partial_solve_wit_9 :=
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (k: Z)  `(Inhabited PointF) (PreH1 : (k < 2)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (0 <= k)) (PreH7 : (k <= i)) (PreH8 : (((@Zlength PointF) (sorted)) = n)) (PreH9 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH10 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH11 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH12 : (pointf_xy_sorted sorted )) (PreH13 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH14 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH15 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH16 : (pointf_lower_pop_inv sorted before ((@sublist PointF) (0) (k) (hull_all)) i k )),
  (PointFArray.full pts n sorted )
  **  (PointFArray.full hull (2 * n ) hull_all )
|--
  “ (k < 2) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= i) ”
  &&  “ (((@Zlength PointF) (sorted)) = n) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) ) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) ) ”
  &&  “ forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) ))) ”
  &&  “ (pointf_xy_sorted sorted ) ”
  &&  “ (((@Zlength PointF) (hull_all)) = (2 * n )) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) ) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) ) ”
  &&  “ (pointf_lower_pop_inv sorted before ((@sublist PointF) (0) (k) (hull_all)) i k ) ”
  &&  ((&(((pts + (i * sizeof( "PointF" ))))  # "PointF" ->ₛ "x")) # Float  |-> (pointf_get_x ((Znth i sorted inhabitant))))
  **  (PointFArray.missing_i pts i 0 n sorted )
  **  ((&(((pts + (i * sizeof( "PointF" ))))  # "PointF" ->ₛ "y")) # Float  |-> (pointf_get_y ((Znth i sorted inhabitant))))
  **  (PointFArray.full hull (2 * n ) hull_all )
.

Definition andrew_build_from_sorted_partial_solve_wit_10 :=
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (k: Z)  `(Inhabited PointF) (PreH1 : (k < 2)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (0 <= k)) (PreH7 : (k <= i)) (PreH8 : (((@Zlength PointF) (sorted)) = n)) (PreH9 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH10 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH11 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH12 : (pointf_xy_sorted sorted )) (PreH13 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH14 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH15 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH16 : (pointf_lower_pop_inv sorted before ((@sublist PointF) (0) (k) (hull_all)) i k )),
  (PointFArray.full pts n sorted )
  **  (PointFArray.full hull (2 * n ) hull_all )
|--
  “ (k < 2) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= i) ”
  &&  “ (((@Zlength PointF) (sorted)) = n) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) ) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) ) ”
  &&  “ forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) ))) ”
  &&  “ (pointf_xy_sorted sorted ) ”
  &&  “ (((@Zlength PointF) (hull_all)) = (2 * n )) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) ) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) ) ”
  &&  “ (pointf_lower_pop_inv sorted before ((@sublist PointF) (0) (k) (hull_all)) i k ) ”
  &&  ((&(((hull + (k * sizeof( "PointF" ))))  # "PointF" ->ₛ "x")) # Float  |->_)
  **  (PointFArray.missing_i hull k 0 (2 * n ) hull_all )
  **  ((&(((hull + (k * sizeof( "PointF" ))))  # "PointF" ->ₛ "y")) # Float  |-> (pointf_get_y ((Znth k hull_all inhabitant))))
  **  (PointFArray.full pts n sorted )
.

Definition andrew_build_from_sorted_partial_solve_wit_11 :=
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (k: Z)  `(Inhabited PointF) (PreH1 : (fp32_gt (fp32_sub ((fp32_mul ((fp32_sub ((pointf_get_x ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant)))))) ((fp32_sub ((pointf_get_y ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant)))))))) ((fp32_mul ((fp32_sub ((pointf_get_y ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant)))))) ((fp32_sub ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant))))))))) (fp32_of_real ((0.0)%R)) )) (PreH2 : (k >= 2)) (PreH3 : (2 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (0 <= k)) (PreH8 : (k <= i)) (PreH9 : (((@Zlength PointF) (sorted)) = n)) (PreH10 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH11 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH12 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH13 : (pointf_xy_sorted sorted )) (PreH14 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH15 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH16 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH17 : (pointf_lower_pop_inv sorted before ((@sublist PointF) (0) (k) (hull_all)) i k )),
  (PointFArray.full hull (2 * n ) hull_all )
  **  (PointFArray.full pts n sorted )
|--
  “ (fp32_gt (fp32_sub ((fp32_mul ((fp32_sub ((pointf_get_x ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant)))))) ((fp32_sub ((pointf_get_y ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant)))))))) ((fp32_mul ((fp32_sub ((pointf_get_y ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant)))))) ((fp32_sub ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant))))))))) (fp32_of_real ((0.0)%R)) ) ”
  &&  “ (k >= 2) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= i) ”
  &&  “ (((@Zlength PointF) (sorted)) = n) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) ) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) ) ”
  &&  “ forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) ))) ”
  &&  “ (pointf_xy_sorted sorted ) ”
  &&  “ (((@Zlength PointF) (hull_all)) = (2 * n )) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) ) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) ) ”
  &&  “ (pointf_lower_pop_inv sorted before ((@sublist PointF) (0) (k) (hull_all)) i k ) ”
  &&  ((&(((pts + (i * sizeof( "PointF" ))))  # "PointF" ->ₛ "x")) # Float  |-> (pointf_get_x ((Znth i sorted inhabitant))))
  **  (PointFArray.missing_i pts i 0 n sorted )
  **  ((&(((pts + (i * sizeof( "PointF" ))))  # "PointF" ->ₛ "y")) # Float  |-> (pointf_get_y ((Znth i sorted inhabitant))))
  **  (PointFArray.full hull (2 * n ) hull_all )
.

Definition andrew_build_from_sorted_partial_solve_wit_12 :=
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (k: Z)  `(Inhabited PointF) (PreH1 : (fp32_gt (fp32_sub ((fp32_mul ((fp32_sub ((pointf_get_x ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant)))))) ((fp32_sub ((pointf_get_y ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant)))))))) ((fp32_mul ((fp32_sub ((pointf_get_y ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant)))))) ((fp32_sub ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant))))))))) (fp32_of_real ((0.0)%R)) )) (PreH2 : (k >= 2)) (PreH3 : (2 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (0 <= k)) (PreH8 : (k <= i)) (PreH9 : (((@Zlength PointF) (sorted)) = n)) (PreH10 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH11 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH12 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH13 : (pointf_xy_sorted sorted )) (PreH14 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH15 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH16 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH17 : (pointf_lower_pop_inv sorted before ((@sublist PointF) (0) (k) (hull_all)) i k )),
  (PointFArray.full pts n sorted )
  **  (PointFArray.full hull (2 * n ) hull_all )
|--
  “ (fp32_gt (fp32_sub ((fp32_mul ((fp32_sub ((pointf_get_x ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant)))))) ((fp32_sub ((pointf_get_y ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant)))))))) ((fp32_mul ((fp32_sub ((pointf_get_y ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant)))))) ((fp32_sub ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant))))))))) (fp32_of_real ((0.0)%R)) ) ”
  &&  “ (k >= 2) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= i) ”
  &&  “ (((@Zlength PointF) (sorted)) = n) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) ) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) ) ”
  &&  “ forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) ))) ”
  &&  “ (pointf_xy_sorted sorted ) ”
  &&  “ (((@Zlength PointF) (hull_all)) = (2 * n )) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) ) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) ) ”
  &&  “ (pointf_lower_pop_inv sorted before ((@sublist PointF) (0) (k) (hull_all)) i k ) ”
  &&  ((&(((hull + (k * sizeof( "PointF" ))))  # "PointF" ->ₛ "x")) # Float  |->_)
  **  (PointFArray.missing_i hull k 0 (2 * n ) hull_all )
  **  ((&(((hull + (k * sizeof( "PointF" ))))  # "PointF" ->ₛ "y")) # Float  |-> (pointf_get_y ((Znth k hull_all inhabitant))))
  **  (PointFArray.full pts n sorted )
.

Definition andrew_build_from_sorted_partial_solve_wit_13 :=
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (k: Z)  `(Inhabited PointF) (PreH1 : (k < 2)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (0 <= k)) (PreH7 : (k <= i)) (PreH8 : (((@Zlength PointF) (sorted)) = n)) (PreH9 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH10 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH11 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH12 : (pointf_xy_sorted sorted )) (PreH13 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH14 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH15 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH16 : (pointf_lower_pop_inv sorted before ((@sublist PointF) (0) (k) (hull_all)) i k )),
  (PointFArray.full hull (2 * n ) ((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all)) )
  **  (PointFArray.full pts n sorted )
|--
  “ (k < 2) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= i) ”
  &&  “ (((@Zlength PointF) (sorted)) = n) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) ) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) ) ”
  &&  “ forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) ))) ”
  &&  “ (pointf_xy_sorted sorted ) ”
  &&  “ (((@Zlength PointF) (hull_all)) = (2 * n )) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) ) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) ) ”
  &&  “ (pointf_lower_pop_inv sorted before ((@sublist PointF) (0) (k) (hull_all)) i k ) ”
  &&  ((&(((pts + (i * sizeof( "PointF" ))))  # "PointF" ->ₛ "y")) # Float  |-> (pointf_get_y ((Znth i sorted inhabitant))))
  **  (PointFArray.missing_i pts i 0 n sorted )
  **  ((&(((pts + (i * sizeof( "PointF" ))))  # "PointF" ->ₛ "x")) # Float  |-> (pointf_get_x ((Znth i sorted inhabitant))))
  **  (PointFArray.full hull (2 * n ) ((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all)) )
.

Definition andrew_build_from_sorted_partial_solve_wit_14 :=
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (k: Z)  `(Inhabited PointF) (PreH1 : (k < 2)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (0 <= k)) (PreH7 : (k <= i)) (PreH8 : (((@Zlength PointF) (sorted)) = n)) (PreH9 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH10 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH11 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH12 : (pointf_xy_sorted sorted )) (PreH13 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH14 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH15 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH16 : (pointf_lower_pop_inv sorted before ((@sublist PointF) (0) (k) (hull_all)) i k )),
  (PointFArray.full pts n sorted )
  **  (PointFArray.full hull (2 * n ) ((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all)) )
|--
  “ (k < 2) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= i) ”
  &&  “ (((@Zlength PointF) (sorted)) = n) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) ) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) ) ”
  &&  “ forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) ))) ”
  &&  “ (pointf_xy_sorted sorted ) ”
  &&  “ (((@Zlength PointF) (hull_all)) = (2 * n )) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) ) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) ) ”
  &&  “ (pointf_lower_pop_inv sorted before ((@sublist PointF) (0) (k) (hull_all)) i k ) ”
  &&  ((&(((hull + (k * sizeof( "PointF" ))))  # "PointF" ->ₛ "y")) # Float  |->_)
  **  (PointFArray.missing_i hull k 0 (2 * n ) ((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all)) )
  **  ((&(((hull + (k * sizeof( "PointF" ))))  # "PointF" ->ₛ "x")) # Float  |-> (pointf_get_x ((Znth k ((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all)) inhabitant))))
  **  (PointFArray.full pts n sorted )
.

Definition andrew_build_from_sorted_partial_solve_wit_15 :=
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (k: Z)  `(Inhabited PointF) (PreH1 : (fp32_gt (fp32_sub ((fp32_mul ((fp32_sub ((pointf_get_x ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant)))))) ((fp32_sub ((pointf_get_y ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant)))))))) ((fp32_mul ((fp32_sub ((pointf_get_y ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant)))))) ((fp32_sub ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant))))))))) (fp32_of_real ((0.0)%R)) )) (PreH2 : (k >= 2)) (PreH3 : (2 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (0 <= k)) (PreH8 : (k <= i)) (PreH9 : (((@Zlength PointF) (sorted)) = n)) (PreH10 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH11 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH12 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH13 : (pointf_xy_sorted sorted )) (PreH14 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH15 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH16 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH17 : (pointf_lower_pop_inv sorted before ((@sublist PointF) (0) (k) (hull_all)) i k )),
  (PointFArray.full hull (2 * n ) ((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all)) )
  **  (PointFArray.full pts n sorted )
|--
  “ (fp32_gt (fp32_sub ((fp32_mul ((fp32_sub ((pointf_get_x ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant)))))) ((fp32_sub ((pointf_get_y ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant)))))))) ((fp32_mul ((fp32_sub ((pointf_get_y ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant)))))) ((fp32_sub ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant))))))))) (fp32_of_real ((0.0)%R)) ) ”
  &&  “ (k >= 2) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= i) ”
  &&  “ (((@Zlength PointF) (sorted)) = n) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) ) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) ) ”
  &&  “ forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) ))) ”
  &&  “ (pointf_xy_sorted sorted ) ”
  &&  “ (((@Zlength PointF) (hull_all)) = (2 * n )) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) ) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) ) ”
  &&  “ (pointf_lower_pop_inv sorted before ((@sublist PointF) (0) (k) (hull_all)) i k ) ”
  &&  ((&(((pts + (i * sizeof( "PointF" ))))  # "PointF" ->ₛ "y")) # Float  |-> (pointf_get_y ((Znth i sorted inhabitant))))
  **  (PointFArray.missing_i pts i 0 n sorted )
  **  ((&(((pts + (i * sizeof( "PointF" ))))  # "PointF" ->ₛ "x")) # Float  |-> (pointf_get_x ((Znth i sorted inhabitant))))
  **  (PointFArray.full hull (2 * n ) ((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all)) )
.

Definition andrew_build_from_sorted_partial_solve_wit_16 :=
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (k: Z)  `(Inhabited PointF) (PreH1 : (fp32_gt (fp32_sub ((fp32_mul ((fp32_sub ((pointf_get_x ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant)))))) ((fp32_sub ((pointf_get_y ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant)))))))) ((fp32_mul ((fp32_sub ((pointf_get_y ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant)))))) ((fp32_sub ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant))))))))) (fp32_of_real ((0.0)%R)) )) (PreH2 : (k >= 2)) (PreH3 : (2 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (0 <= k)) (PreH8 : (k <= i)) (PreH9 : (((@Zlength PointF) (sorted)) = n)) (PreH10 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH11 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH12 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH13 : (pointf_xy_sorted sorted )) (PreH14 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH15 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH16 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH17 : (pointf_lower_pop_inv sorted before ((@sublist PointF) (0) (k) (hull_all)) i k )),
  (PointFArray.full pts n sorted )
  **  (PointFArray.full hull (2 * n ) ((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all)) )
|--
  “ (fp32_gt (fp32_sub ((fp32_mul ((fp32_sub ((pointf_get_x ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant)))))) ((fp32_sub ((pointf_get_y ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant)))))))) ((fp32_mul ((fp32_sub ((pointf_get_y ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant)))))) ((fp32_sub ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant))))))))) (fp32_of_real ((0.0)%R)) ) ”
  &&  “ (k >= 2) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= i) ”
  &&  “ (((@Zlength PointF) (sorted)) = n) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) ) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) ) ”
  &&  “ forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) ))) ”
  &&  “ (pointf_xy_sorted sorted ) ”
  &&  “ (((@Zlength PointF) (hull_all)) = (2 * n )) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) ) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) ) ”
  &&  “ (pointf_lower_pop_inv sorted before ((@sublist PointF) (0) (k) (hull_all)) i k ) ”
  &&  ((&(((hull + (k * sizeof( "PointF" ))))  # "PointF" ->ₛ "y")) # Float  |->_)
  **  (PointFArray.missing_i hull k 0 (2 * n ) ((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all)) )
  **  ((&(((hull + (k * sizeof( "PointF" ))))  # "PointF" ->ₛ "x")) # Float  |-> (pointf_get_x ((Znth k ((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all)) inhabitant))))
  **  (PointFArray.full pts n sorted )
.

Definition andrew_build_from_sorted_partial_solve_wit_17 :=
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (lower: (@list PointF)) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (lower_n: Z) (k: Z)  `(Inhabited PointF) (PreH1 : (k > lower_n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i <= (n - 2 ))) (PreH6 : (2 <= lower_n)) (PreH7 : (lower_n <= k)) (PreH8 : (k < (2 * n ))) (PreH9 : (lower_n = ((@Zlength PointF) (lower)))) (PreH10 : (lower = ((@sublist PointF) (0) (lower_n) (((@sublist PointF) (0) (k) (hull_all)))))) (PreH11 : (((@Zlength PointF) (sorted)) = n)) (PreH12 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH13 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH14 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH15 : (pointf_xy_sorted sorted )) (PreH16 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH17 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH18 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH19 : (pointf_upper_pop_inv sorted lower before ((@sublist PointF) (0) (k) (hull_all)) i k lower_n )) (PreH20 : (lower_n <= ((@Zlength PointF) (before)))) (PreH21 : (lower_n <= n)) (PreH22 : (((@Zlength PointF) (before)) <= (lower_n + (n - (i + 1 ) ) ))) (PreH23 : ((1 <= (i + 1 )) -> (((@Zlength PointF) (before)) < (2 * n )))) (PreH24 : (((i + 1 ) <= 0) -> (lower_n < ((@Zlength PointF) (before))))),
  (PointFArray.full pts n sorted )
  **  (PointFArray.full hull (2 * n ) hull_all )
|--
  “ (k > lower_n) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= (n - 2 )) ”
  &&  “ (2 <= lower_n) ”
  &&  “ (lower_n <= k) ”
  &&  “ (k < (2 * n )) ”
  &&  “ (lower_n = ((@Zlength PointF) (lower))) ”
  &&  “ (lower = ((@sublist PointF) (0) (lower_n) (((@sublist PointF) (0) (k) (hull_all))))) ”
  &&  “ (((@Zlength PointF) (sorted)) = n) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) ) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) ) ”
  &&  “ forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) ))) ”
  &&  “ (pointf_xy_sorted sorted ) ”
  &&  “ (((@Zlength PointF) (hull_all)) = (2 * n )) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) ) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) ) ”
  &&  “ (pointf_upper_pop_inv sorted lower before ((@sublist PointF) (0) (k) (hull_all)) i k lower_n ) ”
  &&  “ (lower_n <= ((@Zlength PointF) (before))) ”
  &&  “ (lower_n <= n) ”
  &&  “ (((@Zlength PointF) (before)) <= (lower_n + (n - (i + 1 ) ) )) ”
  &&  “ ((1 <= (i + 1 )) -> (((@Zlength PointF) (before)) < (2 * n ))) ”
  &&  “ (((i + 1 ) <= 0) -> (lower_n < ((@Zlength PointF) (before)))) ”
  &&  ((&(((hull + ((k - 1 ) * sizeof( "PointF" ))))  # "PointF" ->ₛ "x")) # Float  |-> (pointf_get_x ((Znth (k - 1 ) hull_all inhabitant))))
  **  (PointFArray.missing_i hull (k - 1 ) 0 (2 * n ) hull_all )
  **  ((&(((hull + ((k - 1 ) * sizeof( "PointF" ))))  # "PointF" ->ₛ "y")) # Float  |-> (pointf_get_y ((Znth (k - 1 ) hull_all inhabitant))))
  **  (PointFArray.full pts n sorted )
.

Definition andrew_build_from_sorted_partial_solve_wit_18 :=
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (lower: (@list PointF)) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (lower_n: Z) (k: Z)  `(Inhabited PointF) (PreH1 : (k > lower_n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i <= (n - 2 ))) (PreH6 : (2 <= lower_n)) (PreH7 : (lower_n <= k)) (PreH8 : (k < (2 * n ))) (PreH9 : (lower_n = ((@Zlength PointF) (lower)))) (PreH10 : (lower = ((@sublist PointF) (0) (lower_n) (((@sublist PointF) (0) (k) (hull_all)))))) (PreH11 : (((@Zlength PointF) (sorted)) = n)) (PreH12 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH13 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH14 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH15 : (pointf_xy_sorted sorted )) (PreH16 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH17 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH18 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH19 : (pointf_upper_pop_inv sorted lower before ((@sublist PointF) (0) (k) (hull_all)) i k lower_n )) (PreH20 : (lower_n <= ((@Zlength PointF) (before)))) (PreH21 : (lower_n <= n)) (PreH22 : (((@Zlength PointF) (before)) <= (lower_n + (n - (i + 1 ) ) ))) (PreH23 : ((1 <= (i + 1 )) -> (((@Zlength PointF) (before)) < (2 * n )))) (PreH24 : (((i + 1 ) <= 0) -> (lower_n < ((@Zlength PointF) (before))))),
  (PointFArray.full hull (2 * n ) hull_all )
  **  (PointFArray.full pts n sorted )
|--
  “ (k > lower_n) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= (n - 2 )) ”
  &&  “ (2 <= lower_n) ”
  &&  “ (lower_n <= k) ”
  &&  “ (k < (2 * n )) ”
  &&  “ (lower_n = ((@Zlength PointF) (lower))) ”
  &&  “ (lower = ((@sublist PointF) (0) (lower_n) (((@sublist PointF) (0) (k) (hull_all))))) ”
  &&  “ (((@Zlength PointF) (sorted)) = n) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) ) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) ) ”
  &&  “ forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) ))) ”
  &&  “ (pointf_xy_sorted sorted ) ”
  &&  “ (((@Zlength PointF) (hull_all)) = (2 * n )) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) ) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) ) ”
  &&  “ (pointf_upper_pop_inv sorted lower before ((@sublist PointF) (0) (k) (hull_all)) i k lower_n ) ”
  &&  “ (lower_n <= ((@Zlength PointF) (before))) ”
  &&  “ (lower_n <= n) ”
  &&  “ (((@Zlength PointF) (before)) <= (lower_n + (n - (i + 1 ) ) )) ”
  &&  “ ((1 <= (i + 1 )) -> (((@Zlength PointF) (before)) < (2 * n ))) ”
  &&  “ (((i + 1 ) <= 0) -> (lower_n < ((@Zlength PointF) (before)))) ”
  &&  ((&(((hull + ((k - 2 ) * sizeof( "PointF" ))))  # "PointF" ->ₛ "x")) # Float  |-> (pointf_get_x ((Znth (k - 2 ) hull_all inhabitant))))
  **  (PointFArray.missing_i hull (k - 2 ) 0 (2 * n ) hull_all )
  **  ((&(((hull + ((k - 2 ) * sizeof( "PointF" ))))  # "PointF" ->ₛ "y")) # Float  |-> (pointf_get_y ((Znth (k - 2 ) hull_all inhabitant))))
  **  (PointFArray.full pts n sorted )
.

Definition andrew_build_from_sorted_partial_solve_wit_19 :=
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (lower: (@list PointF)) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (lower_n: Z) (k: Z)  `(Inhabited PointF) (PreH1 : (k > lower_n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i <= (n - 2 ))) (PreH6 : (2 <= lower_n)) (PreH7 : (lower_n <= k)) (PreH8 : (k < (2 * n ))) (PreH9 : (lower_n = ((@Zlength PointF) (lower)))) (PreH10 : (lower = ((@sublist PointF) (0) (lower_n) (((@sublist PointF) (0) (k) (hull_all)))))) (PreH11 : (((@Zlength PointF) (sorted)) = n)) (PreH12 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH13 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH14 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH15 : (pointf_xy_sorted sorted )) (PreH16 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH17 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH18 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH19 : (pointf_upper_pop_inv sorted lower before ((@sublist PointF) (0) (k) (hull_all)) i k lower_n )) (PreH20 : (lower_n <= ((@Zlength PointF) (before)))) (PreH21 : (lower_n <= n)) (PreH22 : (((@Zlength PointF) (before)) <= (lower_n + (n - (i + 1 ) ) ))) (PreH23 : ((1 <= (i + 1 )) -> (((@Zlength PointF) (before)) < (2 * n )))) (PreH24 : (((i + 1 ) <= 0) -> (lower_n < ((@Zlength PointF) (before))))),
  (PointFArray.full hull (2 * n ) hull_all )
  **  (PointFArray.full pts n sorted )
|--
  “ (k > lower_n) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= (n - 2 )) ”
  &&  “ (2 <= lower_n) ”
  &&  “ (lower_n <= k) ”
  &&  “ (k < (2 * n )) ”
  &&  “ (lower_n = ((@Zlength PointF) (lower))) ”
  &&  “ (lower = ((@sublist PointF) (0) (lower_n) (((@sublist PointF) (0) (k) (hull_all))))) ”
  &&  “ (((@Zlength PointF) (sorted)) = n) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) ) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) ) ”
  &&  “ forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) ))) ”
  &&  “ (pointf_xy_sorted sorted ) ”
  &&  “ (((@Zlength PointF) (hull_all)) = (2 * n )) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) ) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) ) ”
  &&  “ (pointf_upper_pop_inv sorted lower before ((@sublist PointF) (0) (k) (hull_all)) i k lower_n ) ”
  &&  “ (lower_n <= ((@Zlength PointF) (before))) ”
  &&  “ (lower_n <= n) ”
  &&  “ (((@Zlength PointF) (before)) <= (lower_n + (n - (i + 1 ) ) )) ”
  &&  “ ((1 <= (i + 1 )) -> (((@Zlength PointF) (before)) < (2 * n ))) ”
  &&  “ (((i + 1 ) <= 0) -> (lower_n < ((@Zlength PointF) (before)))) ”
  &&  ((&(((pts + (i * sizeof( "PointF" ))))  # "PointF" ->ₛ "y")) # Float  |-> (pointf_get_y ((Znth i sorted inhabitant))))
  **  (PointFArray.missing_i pts i 0 n sorted )
  **  ((&(((pts + (i * sizeof( "PointF" ))))  # "PointF" ->ₛ "x")) # Float  |-> (pointf_get_x ((Znth i sorted inhabitant))))
  **  (PointFArray.full hull (2 * n ) hull_all )
.

Definition andrew_build_from_sorted_partial_solve_wit_20 :=
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (lower: (@list PointF)) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (lower_n: Z) (k: Z)  `(Inhabited PointF) (PreH1 : (k > lower_n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i <= (n - 2 ))) (PreH6 : (2 <= lower_n)) (PreH7 : (lower_n <= k)) (PreH8 : (k < (2 * n ))) (PreH9 : (lower_n = ((@Zlength PointF) (lower)))) (PreH10 : (lower = ((@sublist PointF) (0) (lower_n) (((@sublist PointF) (0) (k) (hull_all)))))) (PreH11 : (((@Zlength PointF) (sorted)) = n)) (PreH12 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH13 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH14 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH15 : (pointf_xy_sorted sorted )) (PreH16 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH17 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH18 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH19 : (pointf_upper_pop_inv sorted lower before ((@sublist PointF) (0) (k) (hull_all)) i k lower_n )) (PreH20 : (lower_n <= ((@Zlength PointF) (before)))) (PreH21 : (lower_n <= n)) (PreH22 : (((@Zlength PointF) (before)) <= (lower_n + (n - (i + 1 ) ) ))) (PreH23 : ((1 <= (i + 1 )) -> (((@Zlength PointF) (before)) < (2 * n )))) (PreH24 : (((i + 1 ) <= 0) -> (lower_n < ((@Zlength PointF) (before))))),
  (PointFArray.full pts n sorted )
  **  (PointFArray.full hull (2 * n ) hull_all )
|--
  “ (k > lower_n) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= (n - 2 )) ”
  &&  “ (2 <= lower_n) ”
  &&  “ (lower_n <= k) ”
  &&  “ (k < (2 * n )) ”
  &&  “ (lower_n = ((@Zlength PointF) (lower))) ”
  &&  “ (lower = ((@sublist PointF) (0) (lower_n) (((@sublist PointF) (0) (k) (hull_all))))) ”
  &&  “ (((@Zlength PointF) (sorted)) = n) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) ) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) ) ”
  &&  “ forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) ))) ”
  &&  “ (pointf_xy_sorted sorted ) ”
  &&  “ (((@Zlength PointF) (hull_all)) = (2 * n )) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) ) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) ) ”
  &&  “ (pointf_upper_pop_inv sorted lower before ((@sublist PointF) (0) (k) (hull_all)) i k lower_n ) ”
  &&  “ (lower_n <= ((@Zlength PointF) (before))) ”
  &&  “ (lower_n <= n) ”
  &&  “ (((@Zlength PointF) (before)) <= (lower_n + (n - (i + 1 ) ) )) ”
  &&  “ ((1 <= (i + 1 )) -> (((@Zlength PointF) (before)) < (2 * n ))) ”
  &&  “ (((i + 1 ) <= 0) -> (lower_n < ((@Zlength PointF) (before)))) ”
  &&  ((&(((hull + ((k - 2 ) * sizeof( "PointF" ))))  # "PointF" ->ₛ "y")) # Float  |-> (pointf_get_y ((Znth (k - 2 ) hull_all inhabitant))))
  **  (PointFArray.missing_i hull (k - 2 ) 0 (2 * n ) hull_all )
  **  ((&(((hull + ((k - 2 ) * sizeof( "PointF" ))))  # "PointF" ->ₛ "x")) # Float  |-> (pointf_get_x ((Znth (k - 2 ) hull_all inhabitant))))
  **  (PointFArray.full pts n sorted )
.

Definition andrew_build_from_sorted_partial_solve_wit_21 :=
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (lower: (@list PointF)) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (lower_n: Z) (k: Z)  `(Inhabited PointF) (PreH1 : (k > lower_n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i <= (n - 2 ))) (PreH6 : (2 <= lower_n)) (PreH7 : (lower_n <= k)) (PreH8 : (k < (2 * n ))) (PreH9 : (lower_n = ((@Zlength PointF) (lower)))) (PreH10 : (lower = ((@sublist PointF) (0) (lower_n) (((@sublist PointF) (0) (k) (hull_all)))))) (PreH11 : (((@Zlength PointF) (sorted)) = n)) (PreH12 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH13 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH14 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH15 : (pointf_xy_sorted sorted )) (PreH16 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH17 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH18 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH19 : (pointf_upper_pop_inv sorted lower before ((@sublist PointF) (0) (k) (hull_all)) i k lower_n )) (PreH20 : (lower_n <= ((@Zlength PointF) (before)))) (PreH21 : (lower_n <= n)) (PreH22 : (((@Zlength PointF) (before)) <= (lower_n + (n - (i + 1 ) ) ))) (PreH23 : ((1 <= (i + 1 )) -> (((@Zlength PointF) (before)) < (2 * n )))) (PreH24 : (((i + 1 ) <= 0) -> (lower_n < ((@Zlength PointF) (before))))),
  (PointFArray.full hull (2 * n ) hull_all )
  **  (PointFArray.full pts n sorted )
|--
  “ (k > lower_n) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= (n - 2 )) ”
  &&  “ (2 <= lower_n) ”
  &&  “ (lower_n <= k) ”
  &&  “ (k < (2 * n )) ”
  &&  “ (lower_n = ((@Zlength PointF) (lower))) ”
  &&  “ (lower = ((@sublist PointF) (0) (lower_n) (((@sublist PointF) (0) (k) (hull_all))))) ”
  &&  “ (((@Zlength PointF) (sorted)) = n) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) ) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) ) ”
  &&  “ forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) ))) ”
  &&  “ (pointf_xy_sorted sorted ) ”
  &&  “ (((@Zlength PointF) (hull_all)) = (2 * n )) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) ) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) ) ”
  &&  “ (pointf_upper_pop_inv sorted lower before ((@sublist PointF) (0) (k) (hull_all)) i k lower_n ) ”
  &&  “ (lower_n <= ((@Zlength PointF) (before))) ”
  &&  “ (lower_n <= n) ”
  &&  “ (((@Zlength PointF) (before)) <= (lower_n + (n - (i + 1 ) ) )) ”
  &&  “ ((1 <= (i + 1 )) -> (((@Zlength PointF) (before)) < (2 * n ))) ”
  &&  “ (((i + 1 ) <= 0) -> (lower_n < ((@Zlength PointF) (before)))) ”
  &&  ((&(((hull + ((k - 1 ) * sizeof( "PointF" ))))  # "PointF" ->ₛ "y")) # Float  |-> (pointf_get_y ((Znth (k - 1 ) hull_all inhabitant))))
  **  (PointFArray.missing_i hull (k - 1 ) 0 (2 * n ) hull_all )
  **  ((&(((hull + ((k - 1 ) * sizeof( "PointF" ))))  # "PointF" ->ₛ "x")) # Float  |-> (pointf_get_x ((Znth (k - 1 ) hull_all inhabitant))))
  **  (PointFArray.full pts n sorted )
.

Definition andrew_build_from_sorted_partial_solve_wit_22 :=
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (lower: (@list PointF)) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (lower_n: Z) (k: Z)  `(Inhabited PointF) (PreH1 : (k > lower_n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i <= (n - 2 ))) (PreH6 : (2 <= lower_n)) (PreH7 : (lower_n <= k)) (PreH8 : (k < (2 * n ))) (PreH9 : (lower_n = ((@Zlength PointF) (lower)))) (PreH10 : (lower = ((@sublist PointF) (0) (lower_n) (((@sublist PointF) (0) (k) (hull_all)))))) (PreH11 : (((@Zlength PointF) (sorted)) = n)) (PreH12 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH13 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH14 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH15 : (pointf_xy_sorted sorted )) (PreH16 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH17 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH18 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH19 : (pointf_upper_pop_inv sorted lower before ((@sublist PointF) (0) (k) (hull_all)) i k lower_n )) (PreH20 : (lower_n <= ((@Zlength PointF) (before)))) (PreH21 : (lower_n <= n)) (PreH22 : (((@Zlength PointF) (before)) <= (lower_n + (n - (i + 1 ) ) ))) (PreH23 : ((1 <= (i + 1 )) -> (((@Zlength PointF) (before)) < (2 * n )))) (PreH24 : (((i + 1 ) <= 0) -> (lower_n < ((@Zlength PointF) (before))))),
  (PointFArray.full hull (2 * n ) hull_all )
  **  (PointFArray.full pts n sorted )
|--
  “ (k > lower_n) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= (n - 2 )) ”
  &&  “ (2 <= lower_n) ”
  &&  “ (lower_n <= k) ”
  &&  “ (k < (2 * n )) ”
  &&  “ (lower_n = ((@Zlength PointF) (lower))) ”
  &&  “ (lower = ((@sublist PointF) (0) (lower_n) (((@sublist PointF) (0) (k) (hull_all))))) ”
  &&  “ (((@Zlength PointF) (sorted)) = n) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) ) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) ) ”
  &&  “ forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) ))) ”
  &&  “ (pointf_xy_sorted sorted ) ”
  &&  “ (((@Zlength PointF) (hull_all)) = (2 * n )) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) ) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) ) ”
  &&  “ (pointf_upper_pop_inv sorted lower before ((@sublist PointF) (0) (k) (hull_all)) i k lower_n ) ”
  &&  “ (lower_n <= ((@Zlength PointF) (before))) ”
  &&  “ (lower_n <= n) ”
  &&  “ (((@Zlength PointF) (before)) <= (lower_n + (n - (i + 1 ) ) )) ”
  &&  “ ((1 <= (i + 1 )) -> (((@Zlength PointF) (before)) < (2 * n ))) ”
  &&  “ (((i + 1 ) <= 0) -> (lower_n < ((@Zlength PointF) (before)))) ”
  &&  ((&(((hull + ((k - 2 ) * sizeof( "PointF" ))))  # "PointF" ->ₛ "y")) # Float  |-> (pointf_get_y ((Znth (k - 2 ) hull_all inhabitant))))
  **  (PointFArray.missing_i hull (k - 2 ) 0 (2 * n ) hull_all )
  **  ((&(((hull + ((k - 2 ) * sizeof( "PointF" ))))  # "PointF" ->ₛ "x")) # Float  |-> (pointf_get_x ((Znth (k - 2 ) hull_all inhabitant))))
  **  (PointFArray.full pts n sorted )
.

Definition andrew_build_from_sorted_partial_solve_wit_23 :=
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (lower: (@list PointF)) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (lower_n: Z) (k: Z)  `(Inhabited PointF) (PreH1 : (k > lower_n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i <= (n - 2 ))) (PreH6 : (2 <= lower_n)) (PreH7 : (lower_n <= k)) (PreH8 : (k < (2 * n ))) (PreH9 : (lower_n = ((@Zlength PointF) (lower)))) (PreH10 : (lower = ((@sublist PointF) (0) (lower_n) (((@sublist PointF) (0) (k) (hull_all)))))) (PreH11 : (((@Zlength PointF) (sorted)) = n)) (PreH12 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH13 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH14 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH15 : (pointf_xy_sorted sorted )) (PreH16 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH17 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH18 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH19 : (pointf_upper_pop_inv sorted lower before ((@sublist PointF) (0) (k) (hull_all)) i k lower_n )) (PreH20 : (lower_n <= ((@Zlength PointF) (before)))) (PreH21 : (lower_n <= n)) (PreH22 : (((@Zlength PointF) (before)) <= (lower_n + (n - (i + 1 ) ) ))) (PreH23 : ((1 <= (i + 1 )) -> (((@Zlength PointF) (before)) < (2 * n )))) (PreH24 : (((i + 1 ) <= 0) -> (lower_n < ((@Zlength PointF) (before))))),
  (PointFArray.full hull (2 * n ) hull_all )
  **  (PointFArray.full pts n sorted )
|--
  “ (k > lower_n) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= (n - 2 )) ”
  &&  “ (2 <= lower_n) ”
  &&  “ (lower_n <= k) ”
  &&  “ (k < (2 * n )) ”
  &&  “ (lower_n = ((@Zlength PointF) (lower))) ”
  &&  “ (lower = ((@sublist PointF) (0) (lower_n) (((@sublist PointF) (0) (k) (hull_all))))) ”
  &&  “ (((@Zlength PointF) (sorted)) = n) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) ) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) ) ”
  &&  “ forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) ))) ”
  &&  “ (pointf_xy_sorted sorted ) ”
  &&  “ (((@Zlength PointF) (hull_all)) = (2 * n )) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) ) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) ) ”
  &&  “ (pointf_upper_pop_inv sorted lower before ((@sublist PointF) (0) (k) (hull_all)) i k lower_n ) ”
  &&  “ (lower_n <= ((@Zlength PointF) (before))) ”
  &&  “ (lower_n <= n) ”
  &&  “ (((@Zlength PointF) (before)) <= (lower_n + (n - (i + 1 ) ) )) ”
  &&  “ ((1 <= (i + 1 )) -> (((@Zlength PointF) (before)) < (2 * n ))) ”
  &&  “ (((i + 1 ) <= 0) -> (lower_n < ((@Zlength PointF) (before)))) ”
  &&  ((&(((pts + (i * sizeof( "PointF" ))))  # "PointF" ->ₛ "x")) # Float  |-> (pointf_get_x ((Znth i sorted inhabitant))))
  **  (PointFArray.missing_i pts i 0 n sorted )
  **  ((&(((pts + (i * sizeof( "PointF" ))))  # "PointF" ->ₛ "y")) # Float  |-> (pointf_get_y ((Znth i sorted inhabitant))))
  **  (PointFArray.full hull (2 * n ) hull_all )
.

Definition andrew_build_from_sorted_partial_solve_wit_24 :=
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (lower: (@list PointF)) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (lower_n: Z) (k: Z)  `(Inhabited PointF) (PreH1 : (k > lower_n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i <= (n - 2 ))) (PreH6 : (2 <= lower_n)) (PreH7 : (lower_n <= k)) (PreH8 : (k < (2 * n ))) (PreH9 : (lower_n = ((@Zlength PointF) (lower)))) (PreH10 : (lower = ((@sublist PointF) (0) (lower_n) (((@sublist PointF) (0) (k) (hull_all)))))) (PreH11 : (((@Zlength PointF) (sorted)) = n)) (PreH12 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH13 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH14 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH15 : (pointf_xy_sorted sorted )) (PreH16 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH17 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH18 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH19 : (pointf_upper_pop_inv sorted lower before ((@sublist PointF) (0) (k) (hull_all)) i k lower_n )) (PreH20 : (lower_n <= ((@Zlength PointF) (before)))) (PreH21 : (lower_n <= n)) (PreH22 : (((@Zlength PointF) (before)) <= (lower_n + (n - (i + 1 ) ) ))) (PreH23 : ((1 <= (i + 1 )) -> (((@Zlength PointF) (before)) < (2 * n )))) (PreH24 : (((i + 1 ) <= 0) -> (lower_n < ((@Zlength PointF) (before))))),
  (PointFArray.full pts n sorted )
  **  (PointFArray.full hull (2 * n ) hull_all )
|--
  “ (k > lower_n) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= (n - 2 )) ”
  &&  “ (2 <= lower_n) ”
  &&  “ (lower_n <= k) ”
  &&  “ (k < (2 * n )) ”
  &&  “ (lower_n = ((@Zlength PointF) (lower))) ”
  &&  “ (lower = ((@sublist PointF) (0) (lower_n) (((@sublist PointF) (0) (k) (hull_all))))) ”
  &&  “ (((@Zlength PointF) (sorted)) = n) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) ) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) ) ”
  &&  “ forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) ))) ”
  &&  “ (pointf_xy_sorted sorted ) ”
  &&  “ (((@Zlength PointF) (hull_all)) = (2 * n )) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) ) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) ) ”
  &&  “ (pointf_upper_pop_inv sorted lower before ((@sublist PointF) (0) (k) (hull_all)) i k lower_n ) ”
  &&  “ (lower_n <= ((@Zlength PointF) (before))) ”
  &&  “ (lower_n <= n) ”
  &&  “ (((@Zlength PointF) (before)) <= (lower_n + (n - (i + 1 ) ) )) ”
  &&  “ ((1 <= (i + 1 )) -> (((@Zlength PointF) (before)) < (2 * n ))) ”
  &&  “ (((i + 1 ) <= 0) -> (lower_n < ((@Zlength PointF) (before)))) ”
  &&  ((&(((hull + ((k - 2 ) * sizeof( "PointF" ))))  # "PointF" ->ₛ "x")) # Float  |-> (pointf_get_x ((Znth (k - 2 ) hull_all inhabitant))))
  **  (PointFArray.missing_i hull (k - 2 ) 0 (2 * n ) hull_all )
  **  ((&(((hull + ((k - 2 ) * sizeof( "PointF" ))))  # "PointF" ->ₛ "y")) # Float  |-> (pointf_get_y ((Znth (k - 2 ) hull_all inhabitant))))
  **  (PointFArray.full pts n sorted )
.

Definition andrew_build_from_sorted_partial_solve_wit_25 :=
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (lower: (@list PointF)) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (lower_n: Z) (k: Z)  `(Inhabited PointF) (PreH1 : (k <= lower_n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i <= (n - 2 ))) (PreH6 : (2 <= lower_n)) (PreH7 : (lower_n <= k)) (PreH8 : (k < (2 * n ))) (PreH9 : (lower_n = ((@Zlength PointF) (lower)))) (PreH10 : (lower = ((@sublist PointF) (0) (lower_n) (((@sublist PointF) (0) (k) (hull_all)))))) (PreH11 : (((@Zlength PointF) (sorted)) = n)) (PreH12 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH13 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH14 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH15 : (pointf_xy_sorted sorted )) (PreH16 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH17 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH18 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH19 : (pointf_upper_pop_inv sorted lower before ((@sublist PointF) (0) (k) (hull_all)) i k lower_n )) (PreH20 : (lower_n <= ((@Zlength PointF) (before)))) (PreH21 : (lower_n <= n)) (PreH22 : (((@Zlength PointF) (before)) <= (lower_n + (n - (i + 1 ) ) ))) (PreH23 : ((1 <= (i + 1 )) -> (((@Zlength PointF) (before)) < (2 * n )))) (PreH24 : (((i + 1 ) <= 0) -> (lower_n < ((@Zlength PointF) (before))))),
  (PointFArray.full pts n sorted )
  **  (PointFArray.full hull (2 * n ) hull_all )
|--
  “ (k <= lower_n) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= (n - 2 )) ”
  &&  “ (2 <= lower_n) ”
  &&  “ (lower_n <= k) ”
  &&  “ (k < (2 * n )) ”
  &&  “ (lower_n = ((@Zlength PointF) (lower))) ”
  &&  “ (lower = ((@sublist PointF) (0) (lower_n) (((@sublist PointF) (0) (k) (hull_all))))) ”
  &&  “ (((@Zlength PointF) (sorted)) = n) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) ) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) ) ”
  &&  “ forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) ))) ”
  &&  “ (pointf_xy_sorted sorted ) ”
  &&  “ (((@Zlength PointF) (hull_all)) = (2 * n )) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) ) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) ) ”
  &&  “ (pointf_upper_pop_inv sorted lower before ((@sublist PointF) (0) (k) (hull_all)) i k lower_n ) ”
  &&  “ (lower_n <= ((@Zlength PointF) (before))) ”
  &&  “ (lower_n <= n) ”
  &&  “ (((@Zlength PointF) (before)) <= (lower_n + (n - (i + 1 ) ) )) ”
  &&  “ ((1 <= (i + 1 )) -> (((@Zlength PointF) (before)) < (2 * n ))) ”
  &&  “ (((i + 1 ) <= 0) -> (lower_n < ((@Zlength PointF) (before)))) ”
  &&  ((&(((pts + (i * sizeof( "PointF" ))))  # "PointF" ->ₛ "x")) # Float  |-> (pointf_get_x ((Znth i sorted inhabitant))))
  **  (PointFArray.missing_i pts i 0 n sorted )
  **  ((&(((pts + (i * sizeof( "PointF" ))))  # "PointF" ->ₛ "y")) # Float  |-> (pointf_get_y ((Znth i sorted inhabitant))))
  **  (PointFArray.full hull (2 * n ) hull_all )
.

Definition andrew_build_from_sorted_partial_solve_wit_26 :=
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (lower: (@list PointF)) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (lower_n: Z) (k: Z)  `(Inhabited PointF) (PreH1 : (k <= lower_n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i <= (n - 2 ))) (PreH6 : (2 <= lower_n)) (PreH7 : (lower_n <= k)) (PreH8 : (k < (2 * n ))) (PreH9 : (lower_n = ((@Zlength PointF) (lower)))) (PreH10 : (lower = ((@sublist PointF) (0) (lower_n) (((@sublist PointF) (0) (k) (hull_all)))))) (PreH11 : (((@Zlength PointF) (sorted)) = n)) (PreH12 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH13 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH14 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH15 : (pointf_xy_sorted sorted )) (PreH16 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH17 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH18 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH19 : (pointf_upper_pop_inv sorted lower before ((@sublist PointF) (0) (k) (hull_all)) i k lower_n )) (PreH20 : (lower_n <= ((@Zlength PointF) (before)))) (PreH21 : (lower_n <= n)) (PreH22 : (((@Zlength PointF) (before)) <= (lower_n + (n - (i + 1 ) ) ))) (PreH23 : ((1 <= (i + 1 )) -> (((@Zlength PointF) (before)) < (2 * n )))) (PreH24 : (((i + 1 ) <= 0) -> (lower_n < ((@Zlength PointF) (before))))),
  (PointFArray.full pts n sorted )
  **  (PointFArray.full hull (2 * n ) hull_all )
|--
  “ (k <= lower_n) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= (n - 2 )) ”
  &&  “ (2 <= lower_n) ”
  &&  “ (lower_n <= k) ”
  &&  “ (k < (2 * n )) ”
  &&  “ (lower_n = ((@Zlength PointF) (lower))) ”
  &&  “ (lower = ((@sublist PointF) (0) (lower_n) (((@sublist PointF) (0) (k) (hull_all))))) ”
  &&  “ (((@Zlength PointF) (sorted)) = n) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) ) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) ) ”
  &&  “ forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) ))) ”
  &&  “ (pointf_xy_sorted sorted ) ”
  &&  “ (((@Zlength PointF) (hull_all)) = (2 * n )) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) ) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) ) ”
  &&  “ (pointf_upper_pop_inv sorted lower before ((@sublist PointF) (0) (k) (hull_all)) i k lower_n ) ”
  &&  “ (lower_n <= ((@Zlength PointF) (before))) ”
  &&  “ (lower_n <= n) ”
  &&  “ (((@Zlength PointF) (before)) <= (lower_n + (n - (i + 1 ) ) )) ”
  &&  “ ((1 <= (i + 1 )) -> (((@Zlength PointF) (before)) < (2 * n ))) ”
  &&  “ (((i + 1 ) <= 0) -> (lower_n < ((@Zlength PointF) (before)))) ”
  &&  ((&(((hull + (k * sizeof( "PointF" ))))  # "PointF" ->ₛ "x")) # Float  |->_)
  **  (PointFArray.missing_i hull k 0 (2 * n ) hull_all )
  **  ((&(((hull + (k * sizeof( "PointF" ))))  # "PointF" ->ₛ "y")) # Float  |-> (pointf_get_y ((Znth k hull_all inhabitant))))
  **  (PointFArray.full pts n sorted )
.

Definition andrew_build_from_sorted_partial_solve_wit_27 :=
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (lower: (@list PointF)) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (lower_n: Z) (k: Z)  `(Inhabited PointF) (PreH1 : (fp32_gt (fp32_sub ((fp32_mul ((fp32_sub ((pointf_get_x ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant)))))) ((fp32_sub ((pointf_get_y ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant)))))))) ((fp32_mul ((fp32_sub ((pointf_get_y ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant)))))) ((fp32_sub ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant))))))))) (fp32_of_real ((0.0)%R)) )) (PreH2 : (k > lower_n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (0 <= i)) (PreH6 : (i <= (n - 2 ))) (PreH7 : (2 <= lower_n)) (PreH8 : (lower_n <= k)) (PreH9 : (k < (2 * n ))) (PreH10 : (lower_n = ((@Zlength PointF) (lower)))) (PreH11 : (lower = ((@sublist PointF) (0) (lower_n) (((@sublist PointF) (0) (k) (hull_all)))))) (PreH12 : (((@Zlength PointF) (sorted)) = n)) (PreH13 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH14 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH15 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH16 : (pointf_xy_sorted sorted )) (PreH17 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH18 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH19 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH20 : (pointf_upper_pop_inv sorted lower before ((@sublist PointF) (0) (k) (hull_all)) i k lower_n )) (PreH21 : (lower_n <= ((@Zlength PointF) (before)))) (PreH22 : (lower_n <= n)) (PreH23 : (((@Zlength PointF) (before)) <= (lower_n + (n - (i + 1 ) ) ))) (PreH24 : ((1 <= (i + 1 )) -> (((@Zlength PointF) (before)) < (2 * n )))) (PreH25 : (((i + 1 ) <= 0) -> (lower_n < ((@Zlength PointF) (before))))),
  (PointFArray.full hull (2 * n ) hull_all )
  **  (PointFArray.full pts n sorted )
|--
  “ (fp32_gt (fp32_sub ((fp32_mul ((fp32_sub ((pointf_get_x ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant)))))) ((fp32_sub ((pointf_get_y ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant)))))))) ((fp32_mul ((fp32_sub ((pointf_get_y ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant)))))) ((fp32_sub ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant))))))))) (fp32_of_real ((0.0)%R)) ) ”
  &&  “ (k > lower_n) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= (n - 2 )) ”
  &&  “ (2 <= lower_n) ”
  &&  “ (lower_n <= k) ”
  &&  “ (k < (2 * n )) ”
  &&  “ (lower_n = ((@Zlength PointF) (lower))) ”
  &&  “ (lower = ((@sublist PointF) (0) (lower_n) (((@sublist PointF) (0) (k) (hull_all))))) ”
  &&  “ (((@Zlength PointF) (sorted)) = n) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) ) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) ) ”
  &&  “ forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) ))) ”
  &&  “ (pointf_xy_sorted sorted ) ”
  &&  “ (((@Zlength PointF) (hull_all)) = (2 * n )) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) ) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) ) ”
  &&  “ (pointf_upper_pop_inv sorted lower before ((@sublist PointF) (0) (k) (hull_all)) i k lower_n ) ”
  &&  “ (lower_n <= ((@Zlength PointF) (before))) ”
  &&  “ (lower_n <= n) ”
  &&  “ (((@Zlength PointF) (before)) <= (lower_n + (n - (i + 1 ) ) )) ”
  &&  “ ((1 <= (i + 1 )) -> (((@Zlength PointF) (before)) < (2 * n ))) ”
  &&  “ (((i + 1 ) <= 0) -> (lower_n < ((@Zlength PointF) (before)))) ”
  &&  ((&(((pts + (i * sizeof( "PointF" ))))  # "PointF" ->ₛ "x")) # Float  |-> (pointf_get_x ((Znth i sorted inhabitant))))
  **  (PointFArray.missing_i pts i 0 n sorted )
  **  ((&(((pts + (i * sizeof( "PointF" ))))  # "PointF" ->ₛ "y")) # Float  |-> (pointf_get_y ((Znth i sorted inhabitant))))
  **  (PointFArray.full hull (2 * n ) hull_all )
.

Definition andrew_build_from_sorted_partial_solve_wit_28 :=
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (lower: (@list PointF)) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (lower_n: Z) (k: Z)  `(Inhabited PointF) (PreH1 : (fp32_gt (fp32_sub ((fp32_mul ((fp32_sub ((pointf_get_x ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant)))))) ((fp32_sub ((pointf_get_y ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant)))))))) ((fp32_mul ((fp32_sub ((pointf_get_y ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant)))))) ((fp32_sub ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant))))))))) (fp32_of_real ((0.0)%R)) )) (PreH2 : (k > lower_n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (0 <= i)) (PreH6 : (i <= (n - 2 ))) (PreH7 : (2 <= lower_n)) (PreH8 : (lower_n <= k)) (PreH9 : (k < (2 * n ))) (PreH10 : (lower_n = ((@Zlength PointF) (lower)))) (PreH11 : (lower = ((@sublist PointF) (0) (lower_n) (((@sublist PointF) (0) (k) (hull_all)))))) (PreH12 : (((@Zlength PointF) (sorted)) = n)) (PreH13 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH14 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH15 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH16 : (pointf_xy_sorted sorted )) (PreH17 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH18 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH19 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH20 : (pointf_upper_pop_inv sorted lower before ((@sublist PointF) (0) (k) (hull_all)) i k lower_n )) (PreH21 : (lower_n <= ((@Zlength PointF) (before)))) (PreH22 : (lower_n <= n)) (PreH23 : (((@Zlength PointF) (before)) <= (lower_n + (n - (i + 1 ) ) ))) (PreH24 : ((1 <= (i + 1 )) -> (((@Zlength PointF) (before)) < (2 * n )))) (PreH25 : (((i + 1 ) <= 0) -> (lower_n < ((@Zlength PointF) (before))))),
  (PointFArray.full pts n sorted )
  **  (PointFArray.full hull (2 * n ) hull_all )
|--
  “ (fp32_gt (fp32_sub ((fp32_mul ((fp32_sub ((pointf_get_x ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant)))))) ((fp32_sub ((pointf_get_y ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant)))))))) ((fp32_mul ((fp32_sub ((pointf_get_y ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant)))))) ((fp32_sub ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant))))))))) (fp32_of_real ((0.0)%R)) ) ”
  &&  “ (k > lower_n) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= (n - 2 )) ”
  &&  “ (2 <= lower_n) ”
  &&  “ (lower_n <= k) ”
  &&  “ (k < (2 * n )) ”
  &&  “ (lower_n = ((@Zlength PointF) (lower))) ”
  &&  “ (lower = ((@sublist PointF) (0) (lower_n) (((@sublist PointF) (0) (k) (hull_all))))) ”
  &&  “ (((@Zlength PointF) (sorted)) = n) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) ) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) ) ”
  &&  “ forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) ))) ”
  &&  “ (pointf_xy_sorted sorted ) ”
  &&  “ (((@Zlength PointF) (hull_all)) = (2 * n )) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) ) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) ) ”
  &&  “ (pointf_upper_pop_inv sorted lower before ((@sublist PointF) (0) (k) (hull_all)) i k lower_n ) ”
  &&  “ (lower_n <= ((@Zlength PointF) (before))) ”
  &&  “ (lower_n <= n) ”
  &&  “ (((@Zlength PointF) (before)) <= (lower_n + (n - (i + 1 ) ) )) ”
  &&  “ ((1 <= (i + 1 )) -> (((@Zlength PointF) (before)) < (2 * n ))) ”
  &&  “ (((i + 1 ) <= 0) -> (lower_n < ((@Zlength PointF) (before)))) ”
  &&  ((&(((hull + (k * sizeof( "PointF" ))))  # "PointF" ->ₛ "x")) # Float  |->_)
  **  (PointFArray.missing_i hull k 0 (2 * n ) hull_all )
  **  ((&(((hull + (k * sizeof( "PointF" ))))  # "PointF" ->ₛ "y")) # Float  |-> (pointf_get_y ((Znth k hull_all inhabitant))))
  **  (PointFArray.full pts n sorted )
.

Definition andrew_build_from_sorted_partial_solve_wit_29 :=
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (lower: (@list PointF)) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (lower_n: Z) (k: Z)  `(Inhabited PointF) (PreH1 : (k <= lower_n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i <= (n - 2 ))) (PreH6 : (2 <= lower_n)) (PreH7 : (lower_n <= k)) (PreH8 : (k < (2 * n ))) (PreH9 : (lower_n = ((@Zlength PointF) (lower)))) (PreH10 : (lower = ((@sublist PointF) (0) (lower_n) (((@sublist PointF) (0) (k) (hull_all)))))) (PreH11 : (((@Zlength PointF) (sorted)) = n)) (PreH12 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH13 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH14 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH15 : (pointf_xy_sorted sorted )) (PreH16 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH17 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH18 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH19 : (pointf_upper_pop_inv sorted lower before ((@sublist PointF) (0) (k) (hull_all)) i k lower_n )) (PreH20 : (lower_n <= ((@Zlength PointF) (before)))) (PreH21 : (lower_n <= n)) (PreH22 : (((@Zlength PointF) (before)) <= (lower_n + (n - (i + 1 ) ) ))) (PreH23 : ((1 <= (i + 1 )) -> (((@Zlength PointF) (before)) < (2 * n )))) (PreH24 : (((i + 1 ) <= 0) -> (lower_n < ((@Zlength PointF) (before))))),
  (PointFArray.full hull (2 * n ) ((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all)) )
  **  (PointFArray.full pts n sorted )
|--
  “ (k <= lower_n) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= (n - 2 )) ”
  &&  “ (2 <= lower_n) ”
  &&  “ (lower_n <= k) ”
  &&  “ (k < (2 * n )) ”
  &&  “ (lower_n = ((@Zlength PointF) (lower))) ”
  &&  “ (lower = ((@sublist PointF) (0) (lower_n) (((@sublist PointF) (0) (k) (hull_all))))) ”
  &&  “ (((@Zlength PointF) (sorted)) = n) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) ) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) ) ”
  &&  “ forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) ))) ”
  &&  “ (pointf_xy_sorted sorted ) ”
  &&  “ (((@Zlength PointF) (hull_all)) = (2 * n )) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) ) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) ) ”
  &&  “ (pointf_upper_pop_inv sorted lower before ((@sublist PointF) (0) (k) (hull_all)) i k lower_n ) ”
  &&  “ (lower_n <= ((@Zlength PointF) (before))) ”
  &&  “ (lower_n <= n) ”
  &&  “ (((@Zlength PointF) (before)) <= (lower_n + (n - (i + 1 ) ) )) ”
  &&  “ ((1 <= (i + 1 )) -> (((@Zlength PointF) (before)) < (2 * n ))) ”
  &&  “ (((i + 1 ) <= 0) -> (lower_n < ((@Zlength PointF) (before)))) ”
  &&  ((&(((pts + (i * sizeof( "PointF" ))))  # "PointF" ->ₛ "y")) # Float  |-> (pointf_get_y ((Znth i sorted inhabitant))))
  **  (PointFArray.missing_i pts i 0 n sorted )
  **  ((&(((pts + (i * sizeof( "PointF" ))))  # "PointF" ->ₛ "x")) # Float  |-> (pointf_get_x ((Znth i sorted inhabitant))))
  **  (PointFArray.full hull (2 * n ) ((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all)) )
.

Definition andrew_build_from_sorted_partial_solve_wit_30 :=
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (lower: (@list PointF)) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (lower_n: Z) (k: Z)  `(Inhabited PointF) (PreH1 : (k <= lower_n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i <= (n - 2 ))) (PreH6 : (2 <= lower_n)) (PreH7 : (lower_n <= k)) (PreH8 : (k < (2 * n ))) (PreH9 : (lower_n = ((@Zlength PointF) (lower)))) (PreH10 : (lower = ((@sublist PointF) (0) (lower_n) (((@sublist PointF) (0) (k) (hull_all)))))) (PreH11 : (((@Zlength PointF) (sorted)) = n)) (PreH12 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH13 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH14 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH15 : (pointf_xy_sorted sorted )) (PreH16 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH17 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH18 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH19 : (pointf_upper_pop_inv sorted lower before ((@sublist PointF) (0) (k) (hull_all)) i k lower_n )) (PreH20 : (lower_n <= ((@Zlength PointF) (before)))) (PreH21 : (lower_n <= n)) (PreH22 : (((@Zlength PointF) (before)) <= (lower_n + (n - (i + 1 ) ) ))) (PreH23 : ((1 <= (i + 1 )) -> (((@Zlength PointF) (before)) < (2 * n )))) (PreH24 : (((i + 1 ) <= 0) -> (lower_n < ((@Zlength PointF) (before))))),
  (PointFArray.full pts n sorted )
  **  (PointFArray.full hull (2 * n ) ((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all)) )
|--
  “ (k <= lower_n) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= (n - 2 )) ”
  &&  “ (2 <= lower_n) ”
  &&  “ (lower_n <= k) ”
  &&  “ (k < (2 * n )) ”
  &&  “ (lower_n = ((@Zlength PointF) (lower))) ”
  &&  “ (lower = ((@sublist PointF) (0) (lower_n) (((@sublist PointF) (0) (k) (hull_all))))) ”
  &&  “ (((@Zlength PointF) (sorted)) = n) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) ) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) ) ”
  &&  “ forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) ))) ”
  &&  “ (pointf_xy_sorted sorted ) ”
  &&  “ (((@Zlength PointF) (hull_all)) = (2 * n )) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) ) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) ) ”
  &&  “ (pointf_upper_pop_inv sorted lower before ((@sublist PointF) (0) (k) (hull_all)) i k lower_n ) ”
  &&  “ (lower_n <= ((@Zlength PointF) (before))) ”
  &&  “ (lower_n <= n) ”
  &&  “ (((@Zlength PointF) (before)) <= (lower_n + (n - (i + 1 ) ) )) ”
  &&  “ ((1 <= (i + 1 )) -> (((@Zlength PointF) (before)) < (2 * n ))) ”
  &&  “ (((i + 1 ) <= 0) -> (lower_n < ((@Zlength PointF) (before)))) ”
  &&  ((&(((hull + (k * sizeof( "PointF" ))))  # "PointF" ->ₛ "y")) # Float  |->_)
  **  (PointFArray.missing_i hull k 0 (2 * n ) ((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all)) )
  **  ((&(((hull + (k * sizeof( "PointF" ))))  # "PointF" ->ₛ "x")) # Float  |-> (pointf_get_x ((Znth k ((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all)) inhabitant))))
  **  (PointFArray.full pts n sorted )
.

Definition andrew_build_from_sorted_partial_solve_wit_31 :=
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (lower: (@list PointF)) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (lower_n: Z) (k: Z)  `(Inhabited PointF) (PreH1 : (fp32_gt (fp32_sub ((fp32_mul ((fp32_sub ((pointf_get_x ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant)))))) ((fp32_sub ((pointf_get_y ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant)))))))) ((fp32_mul ((fp32_sub ((pointf_get_y ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant)))))) ((fp32_sub ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant))))))))) (fp32_of_real ((0.0)%R)) )) (PreH2 : (k > lower_n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (0 <= i)) (PreH6 : (i <= (n - 2 ))) (PreH7 : (2 <= lower_n)) (PreH8 : (lower_n <= k)) (PreH9 : (k < (2 * n ))) (PreH10 : (lower_n = ((@Zlength PointF) (lower)))) (PreH11 : (lower = ((@sublist PointF) (0) (lower_n) (((@sublist PointF) (0) (k) (hull_all)))))) (PreH12 : (((@Zlength PointF) (sorted)) = n)) (PreH13 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH14 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH15 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH16 : (pointf_xy_sorted sorted )) (PreH17 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH18 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH19 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH20 : (pointf_upper_pop_inv sorted lower before ((@sublist PointF) (0) (k) (hull_all)) i k lower_n )) (PreH21 : (lower_n <= ((@Zlength PointF) (before)))) (PreH22 : (lower_n <= n)) (PreH23 : (((@Zlength PointF) (before)) <= (lower_n + (n - (i + 1 ) ) ))) (PreH24 : ((1 <= (i + 1 )) -> (((@Zlength PointF) (before)) < (2 * n )))) (PreH25 : (((i + 1 ) <= 0) -> (lower_n < ((@Zlength PointF) (before))))),
  (PointFArray.full hull (2 * n ) ((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all)) )
  **  (PointFArray.full pts n sorted )
|--
  “ (fp32_gt (fp32_sub ((fp32_mul ((fp32_sub ((pointf_get_x ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant)))))) ((fp32_sub ((pointf_get_y ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant)))))))) ((fp32_mul ((fp32_sub ((pointf_get_y ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant)))))) ((fp32_sub ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant))))))))) (fp32_of_real ((0.0)%R)) ) ”
  &&  “ (k > lower_n) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= (n - 2 )) ”
  &&  “ (2 <= lower_n) ”
  &&  “ (lower_n <= k) ”
  &&  “ (k < (2 * n )) ”
  &&  “ (lower_n = ((@Zlength PointF) (lower))) ”
  &&  “ (lower = ((@sublist PointF) (0) (lower_n) (((@sublist PointF) (0) (k) (hull_all))))) ”
  &&  “ (((@Zlength PointF) (sorted)) = n) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) ) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) ) ”
  &&  “ forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) ))) ”
  &&  “ (pointf_xy_sorted sorted ) ”
  &&  “ (((@Zlength PointF) (hull_all)) = (2 * n )) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) ) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) ) ”
  &&  “ (pointf_upper_pop_inv sorted lower before ((@sublist PointF) (0) (k) (hull_all)) i k lower_n ) ”
  &&  “ (lower_n <= ((@Zlength PointF) (before))) ”
  &&  “ (lower_n <= n) ”
  &&  “ (((@Zlength PointF) (before)) <= (lower_n + (n - (i + 1 ) ) )) ”
  &&  “ ((1 <= (i + 1 )) -> (((@Zlength PointF) (before)) < (2 * n ))) ”
  &&  “ (((i + 1 ) <= 0) -> (lower_n < ((@Zlength PointF) (before)))) ”
  &&  ((&(((pts + (i * sizeof( "PointF" ))))  # "PointF" ->ₛ "y")) # Float  |-> (pointf_get_y ((Znth i sorted inhabitant))))
  **  (PointFArray.missing_i pts i 0 n sorted )
  **  ((&(((pts + (i * sizeof( "PointF" ))))  # "PointF" ->ₛ "x")) # Float  |-> (pointf_get_x ((Znth i sorted inhabitant))))
  **  (PointFArray.full hull (2 * n ) ((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all)) )
.

Definition andrew_build_from_sorted_partial_solve_wit_32 :=
forall (sorted: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (lower: (@list PointF)) (before: (@list PointF)) (hull_all: (@list PointF)) (i: Z) (lower_n: Z) (k: Z)  `(Inhabited PointF) (PreH1 : (fp32_gt (fp32_sub ((fp32_mul ((fp32_sub ((pointf_get_x ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant)))))) ((fp32_sub ((pointf_get_y ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant)))))))) ((fp32_mul ((fp32_sub ((pointf_get_y ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant)))))) ((fp32_sub ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant))))))))) (fp32_of_real ((0.0)%R)) )) (PreH2 : (k > lower_n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (0 <= i)) (PreH6 : (i <= (n - 2 ))) (PreH7 : (2 <= lower_n)) (PreH8 : (lower_n <= k)) (PreH9 : (k < (2 * n ))) (PreH10 : (lower_n = ((@Zlength PointF) (lower)))) (PreH11 : (lower = ((@sublist PointF) (0) (lower_n) (((@sublist PointF) (0) (k) (hull_all)))))) (PreH12 : (((@Zlength PointF) (sorted)) = n)) (PreH13 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) )) (PreH14 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) )) (PreH15 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH16 : (pointf_xy_sorted sorted )) (PreH17 : (((@Zlength PointF) (hull_all)) = (2 * n ))) (PreH18 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) )) (PreH19 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) )) (PreH20 : (pointf_upper_pop_inv sorted lower before ((@sublist PointF) (0) (k) (hull_all)) i k lower_n )) (PreH21 : (lower_n <= ((@Zlength PointF) (before)))) (PreH22 : (lower_n <= n)) (PreH23 : (((@Zlength PointF) (before)) <= (lower_n + (n - (i + 1 ) ) ))) (PreH24 : ((1 <= (i + 1 )) -> (((@Zlength PointF) (before)) < (2 * n )))) (PreH25 : (((i + 1 ) <= 0) -> (lower_n < ((@Zlength PointF) (before))))),
  (PointFArray.full pts n sorted )
  **  (PointFArray.full hull (2 * n ) ((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all)) )
|--
  “ (fp32_gt (fp32_sub ((fp32_mul ((fp32_sub ((pointf_get_x ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant)))))) ((fp32_sub ((pointf_get_y ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant)))))))) ((fp32_mul ((fp32_sub ((pointf_get_y ((Znth (k - 1 ) hull_all inhabitant)))) ((pointf_get_y ((Znth (k - 2 ) hull_all inhabitant)))))) ((fp32_sub ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_x ((Znth (k - 2 ) hull_all inhabitant))))))))) (fp32_of_real ((0.0)%R)) ) ”
  &&  “ (k > lower_n) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= (n - 2 )) ”
  &&  “ (2 <= lower_n) ”
  &&  “ (lower_n <= k) ”
  &&  “ (k < (2 * n )) ”
  &&  “ (lower_n = ((@Zlength PointF) (lower))) ”
  &&  “ (lower = ((@sublist PointF) (0) (lower_n) (((@sublist PointF) (0) (k) (hull_all))))) ”
  &&  “ (((@Zlength PointF) (sorted)) = n) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (sorted)) ) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (sorted)) ) ”
  &&  “ forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted ) /\ ((@In PointF) pb sorted )) /\ ((@In PointF) pc sorted )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) ))) ”
  &&  “ (pointf_xy_sorted sorted ) ”
  &&  “ (((@Zlength PointF) (hull_all)) = (2 * n )) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_all)) ) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_all)) ) ”
  &&  “ (pointf_upper_pop_inv sorted lower before ((@sublist PointF) (0) (k) (hull_all)) i k lower_n ) ”
  &&  “ (lower_n <= ((@Zlength PointF) (before))) ”
  &&  “ (lower_n <= n) ”
  &&  “ (((@Zlength PointF) (before)) <= (lower_n + (n - (i + 1 ) ) )) ”
  &&  “ ((1 <= (i + 1 )) -> (((@Zlength PointF) (before)) < (2 * n ))) ”
  &&  “ (((i + 1 ) <= 0) -> (lower_n < ((@Zlength PointF) (before)))) ”
  &&  ((&(((hull + (k * sizeof( "PointF" ))))  # "PointF" ->ₛ "y")) # Float  |->_)
  **  (PointFArray.missing_i hull k 0 (2 * n ) ((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all)) )
  **  ((&(((hull + (k * sizeof( "PointF" ))))  # "PointF" ->ₛ "x")) # Float  |-> (pointf_get_x ((Znth k ((@replace_Znth PointF) (k) ((pointf_mk ((pointf_get_x ((Znth i sorted inhabitant)))) ((pointf_get_y ((Znth k hull_all inhabitant)))))) (hull_all)) inhabitant))))
  **  (PointFArray.full pts n sorted )
.

(*----- Function convex_hull_float -----*)

Definition convex_hull_float_safety_wit_1 :=
forall (input: (@list PointF)) (hull_init: (@list PointF)) (pts: Z) (n: Z) (hull: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 50000)) (PreH3 : (((@Zlength PointF) (input)) = n)) (PreH4 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (input)) )) (PreH5 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (input)) )) (PreH6 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa input ) /\ ((@In PointF) pb input )) /\ ((@In PointF) pc input )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH7 : (((@Zlength PointF) (hull_init)) = (2 * n ))) (PreH8 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_init)) )) (PreH9 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_init)) )),
  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  (PointFArray.full pts n input )
  **  (PointFArray.full hull (2 * n ) hull_init )
|--
  “ ((n - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n - 1 )) ”
.

Definition convex_hull_float_safety_wit_2 :=
forall (input: (@list PointF)) (hull_init: (@list PointF)) (pts: Z) (n: Z) (hull: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 50000)) (PreH3 : (((@Zlength PointF) (input)) = n)) (PreH4 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (input)) )) (PreH5 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (input)) )) (PreH6 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa input ) /\ ((@In PointF) pb input )) /\ ((@In PointF) pc input )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH7 : (((@Zlength PointF) (hull_init)) = (2 * n ))) (PreH8 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_init)) )) (PreH9 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_init)) )),
  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  (PointFArray.full pts n input )
  **  (PointFArray.full hull (2 * n ) hull_init )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition convex_hull_float_safety_wit_3 :=
forall (input: (@list PointF)) (hull_init: (@list PointF)) (pts: Z) (n: Z) (hull: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 50000)) (PreH3 : (((@Zlength PointF) (input)) = n)) (PreH4 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (input)) )) (PreH5 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (input)) )) (PreH6 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa input ) /\ ((@In PointF) pb input )) /\ ((@In PointF) pc input )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH7 : (((@Zlength PointF) (hull_init)) = (2 * n ))) (PreH8 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_init)) )) (PreH9 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_init)) )),
  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  (PointFArray.full pts n input )
  **  (PointFArray.full hull (2 * n ) hull_init )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition convex_hull_float_return_wit_1 :=
(
forall (input: (@list PointF)) (hull_init: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (out: (@list PointF)) (retval: Z) (pts_out: (@list PointF)) (hull_all: (@list PointF)) (out_2: (@list PointF))  (PreH1 : (out_2 = ((@sublist PointF) (0) (retval) (hull_all)))) (PreH2 : (((@Zlength PointF) (out_2)) = retval)) (PreH3 : (is_andrew_hull_float out pts_out out_2 )) (PreH4 : (pointf_permutation input out )) (PreH5 : (pointf_same_outside_range input out 0 (n - 1 ) )) (PreH6 : (pointf_xy_sorted_range out 0 (n - 1 ) )) (PreH7 : (2 <= n)) (PreH8 : (n <= 50000)) (PreH9 : (((@Zlength PointF) (input)) = n)) (PreH10 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (input)) )) (PreH11 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (input)) )) (PreH12 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa input ) /\ ((@In PointF) pb input )) /\ ((@In PointF) pc input )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH13 : (((@Zlength PointF) (hull_init)) = (2 * n ))) (PreH14 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_init)) )) (PreH15 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_init)) )),
  (PointFArray.full pts n pts_out )
  **  (PointFArray.full hull (2 * n ) hull_all )
|--
  EX (sorted: (@list PointF))  (hull_all_2: (@list PointF))  (out_3: (@list PointF)) ,
  “ (out_3 = ((@sublist PointF) (0) (retval) (hull_all_2))) ”
  &&  “ (((@Zlength PointF) (out_3)) = retval) ”
  &&  “ (is_andrew_hull_float input sorted out_3 ) ”
  &&  (PointFArray.full pts n sorted )
  **  (PointFArray.full hull (2 * n ) hull_all_2 )
) \/
(
forall (input: (@list PointF)) (hull_init: (@list PointF)) (n: Z) (out: (@list PointF)) (retval: Z) (pts_out: (@list PointF)) (hull_all: (@list PointF)) (out_2: (@list PointF))  (PreH1 : (out_2 = ((@sublist PointF) (0) (retval) (hull_all)))) (PreH2 : (((@Zlength PointF) (out_2)) = retval)) (PreH3 : (is_andrew_hull_float out pts_out out_2 )) (PreH4 : (pointf_permutation input out )) (PreH5 : (pointf_same_outside_range input out 0 (n - 1 ) )) (PreH6 : (pointf_xy_sorted_range out 0 (n - 1 ) )) (PreH7 : (2 <= n)) (PreH8 : (n <= 50000)) (PreH9 : (((@Zlength PointF) (input)) = n)) (PreH10 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (input)) )) (PreH11 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (input)) )) (PreH12 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa input ) /\ ((@In PointF) pb input )) /\ ((@In PointF) pc input )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH13 : (((@Zlength PointF) (hull_init)) = (2 * n ))) (PreH14 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_init)) )) (PreH15 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_init)) )),
  TT && emp 
|--
  “ (is_andrew_hull_float input pts_out out_2 ) ”
  &&  emp
).

Definition convex_hull_float_return_wit_1_split_goal_1 :=
forall (input: (@list PointF)) (hull_init: (@list PointF)) (n: Z) (out: (@list PointF)) (retval: Z) (pts_out: (@list PointF)) (hull_all: (@list PointF)) (out_2: (@list PointF))  (PreH1 : (out_2 = ((@sublist PointF) (0) (retval) (hull_all)))) (PreH2 : (((@Zlength PointF) (out_2)) = retval)) (PreH3 : (is_andrew_hull_float out pts_out out_2 )) (PreH4 : (pointf_permutation input out )) (PreH5 : (pointf_same_outside_range input out 0 (n - 1 ) )) (PreH6 : (pointf_xy_sorted_range out 0 (n - 1 ) )) (PreH7 : (2 <= n)) (PreH8 : (n <= 50000)) (PreH9 : (((@Zlength PointF) (input)) = n)) (PreH10 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (input)) )) (PreH11 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (input)) )) (PreH12 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa input ) /\ ((@In PointF) pb input )) /\ ((@In PointF) pc input )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH13 : (((@Zlength PointF) (hull_init)) = (2 * n ))) (PreH14 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_init)) )) (PreH15 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_init)) )),
  (is_andrew_hull_float input pts_out out_2 )
.

Definition convex_hull_float_partial_solve_wit_1 :=
forall (input: (@list PointF)) (hull_init: (@list PointF)) (pts: Z) (n: Z) (hull: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 50000)) (PreH3 : (((@Zlength PointF) (input)) = n)) (PreH4 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (input)) )) (PreH5 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (input)) )) (PreH6 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa input ) /\ ((@In PointF) pb input )) /\ ((@In PointF) pc input )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH7 : (((@Zlength PointF) (hull_init)) = (2 * n ))) (PreH8 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_init)) )) (PreH9 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_init)) )),
  (PointFArray.full pts n input )
  **  (PointFArray.full hull (2 * n ) hull_init )
|--
  “ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= 0) ”
  &&  “ ((-1) <= (n - 1 )) ”
  &&  “ ((n - 1 ) < n) ”
  &&  “ (((@Zlength PointF) (input)) = n) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (input)) ) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (input)) ) ”
  &&  “ forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa input ) /\ ((@In PointF) pb input )) /\ ((@In PointF) pc input )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) ))) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (((@Zlength PointF) (input)) = n) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (input)) ) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (input)) ) ”
  &&  “ forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa input ) /\ ((@In PointF) pb input )) /\ ((@In PointF) pc input )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) ))) ”
  &&  “ (((@Zlength PointF) (hull_init)) = (2 * n )) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_init)) ) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_init)) ) ”
  &&  (PointFArray.full pts n input )
  **  (PointFArray.full hull (2 * n ) hull_init )
.

Definition convex_hull_float_partial_solve_wit_2_pure :=
(
forall (input: (@list PointF)) (hull_init: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (out: (@list PointF))  (PreH1 : (pointf_permutation input out )) (PreH2 : (pointf_same_outside_range input out 0 (n - 1 ) )) (PreH3 : (pointf_xy_sorted_range out 0 (n - 1 ) )) (PreH4 : (2 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (((@Zlength PointF) (input)) = n)) (PreH7 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (input)) )) (PreH8 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (input)) )) (PreH9 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa input ) /\ ((@In PointF) pb input )) /\ ((@In PointF) pc input )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH10 : (((@Zlength PointF) (hull_init)) = (2 * n ))) (PreH11 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_init)) )) (PreH12 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_init)) )),
  (PointFArray.full pts n out )
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  (PointFArray.full hull (2 * n ) hull_init )
|--
  “ (pointf_xy_sorted out ) ”
  &&  “ forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa out ) /\ ((@In PointF) pb out )) /\ ((@In PointF) pc out )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) ))) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (out)) ) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (out)) ) ”
  &&  “ (((@Zlength PointF) (out)) = n) ”
) \/
(
forall (input: (@list PointF)) (hull_init: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (out: (@list PointF))  (PreH1 : (n <= INT_MAX)) (PreH2 : (n >= INT_MIN)) (PreH3 : (pointf_permutation input out )) (PreH4 : (pointf_same_outside_range input out 0 (n - 1 ) )) (PreH5 : (pointf_xy_sorted_range out 0 (n - 1 ) )) (PreH6 : (2 <= n)) (PreH7 : (n <= 50000)) (PreH8 : (((@Zlength PointF) (input)) = n)) (PreH9 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (input)) )) (PreH10 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (input)) )) (PreH11 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa input ) /\ ((@In PointF) pb input )) /\ ((@In PointF) pc input )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH12 : (((@Zlength PointF) (hull_init)) = (2 * n ))) (PreH13 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_init)) )) (PreH14 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_init)) )),
  (PointFArray.full pts n out )
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  (PointFArray.full hull (2 * n ) hull_init )
|--
  “ (((@Zlength PointF) (out)) = n) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (out)) ) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (out)) ) ”
  &&  “ forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa out ) /\ ((@In PointF) pb out )) /\ ((@In PointF) pc out )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) ))) ”
  &&  “ (pointf_xy_sorted out ) ”
).

Definition convex_hull_float_partial_solve_wit_2_pure_split_goal_1 :=
forall (input: (@list PointF)) (hull_init: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (out: (@list PointF))  (PreH1 : (n <= INT_MAX)) (PreH2 : (n >= INT_MIN)) (PreH3 : (pointf_permutation input out )) (PreH4 : (pointf_same_outside_range input out 0 (n - 1 ) )) (PreH5 : (pointf_xy_sorted_range out 0 (n - 1 ) )) (PreH6 : (2 <= n)) (PreH7 : (n <= 50000)) (PreH8 : (((@Zlength PointF) (input)) = n)) (PreH9 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (input)) )) (PreH10 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (input)) )) (PreH11 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa input ) /\ ((@In PointF) pb input )) /\ ((@In PointF) pc input )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH12 : (((@Zlength PointF) (hull_init)) = (2 * n ))) (PreH13 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_init)) )) (PreH14 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_init)) )),
  (PointFArray.full pts n out )
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  (PointFArray.full hull (2 * n ) hull_init )
|--
  “ (((@Zlength PointF) (out)) = n) ”
.

Definition convex_hull_float_partial_solve_wit_2_pure_split_goal_2 :=
forall (input: (@list PointF)) (hull_init: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (out: (@list PointF))  (PreH1 : (n <= INT_MAX)) (PreH2 : (n >= INT_MIN)) (PreH3 : (pointf_permutation input out )) (PreH4 : (pointf_same_outside_range input out 0 (n - 1 ) )) (PreH5 : (pointf_xy_sorted_range out 0 (n - 1 ) )) (PreH6 : (2 <= n)) (PreH7 : (n <= 50000)) (PreH8 : (((@Zlength PointF) (input)) = n)) (PreH9 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (input)) )) (PreH10 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (input)) )) (PreH11 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa input ) /\ ((@In PointF) pb input )) /\ ((@In PointF) pc input )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH12 : (((@Zlength PointF) (hull_init)) = (2 * n ))) (PreH13 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_init)) )) (PreH14 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_init)) )),
  (PointFArray.full pts n out )
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  (PointFArray.full hull (2 * n ) hull_init )
|--
  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (out)) ) ”
.

Definition convex_hull_float_partial_solve_wit_2_pure_split_goal_3 :=
forall (input: (@list PointF)) (hull_init: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (out: (@list PointF))  (PreH1 : (n <= INT_MAX)) (PreH2 : (n >= INT_MIN)) (PreH3 : (pointf_permutation input out )) (PreH4 : (pointf_same_outside_range input out 0 (n - 1 ) )) (PreH5 : (pointf_xy_sorted_range out 0 (n - 1 ) )) (PreH6 : (2 <= n)) (PreH7 : (n <= 50000)) (PreH8 : (((@Zlength PointF) (input)) = n)) (PreH9 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (input)) )) (PreH10 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (input)) )) (PreH11 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa input ) /\ ((@In PointF) pb input )) /\ ((@In PointF) pc input )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH12 : (((@Zlength PointF) (hull_init)) = (2 * n ))) (PreH13 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_init)) )) (PreH14 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_init)) )),
  (PointFArray.full pts n out )
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  (PointFArray.full hull (2 * n ) hull_init )
|--
  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (out)) ) ”
.

Definition convex_hull_float_partial_solve_wit_2_pure_split_goal_4 :=
forall (input: (@list PointF)) (hull_init: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (out: (@list PointF))  (PreH1 : (n <= INT_MAX)) (PreH2 : (n >= INT_MIN)) (PreH3 : (pointf_permutation input out )) (PreH4 : (pointf_same_outside_range input out 0 (n - 1 ) )) (PreH5 : (pointf_xy_sorted_range out 0 (n - 1 ) )) (PreH6 : (2 <= n)) (PreH7 : (n <= 50000)) (PreH8 : (((@Zlength PointF) (input)) = n)) (PreH9 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (input)) )) (PreH10 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (input)) )) (PreH11 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa input ) /\ ((@In PointF) pb input )) /\ ((@In PointF) pc input )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH12 : (((@Zlength PointF) (hull_init)) = (2 * n ))) (PreH13 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_init)) )) (PreH14 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_init)) )),
  (PointFArray.full pts n out )
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  (PointFArray.full hull (2 * n ) hull_init )
|--
  “ forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa out ) /\ ((@In PointF) pb out )) /\ ((@In PointF) pc out )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) ))) ”
.

Definition convex_hull_float_partial_solve_wit_2_pure_split_goal_5 :=
forall (input: (@list PointF)) (hull_init: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (out: (@list PointF))  (PreH1 : (n <= INT_MAX)) (PreH2 : (n >= INT_MIN)) (PreH3 : (pointf_permutation input out )) (PreH4 : (pointf_same_outside_range input out 0 (n - 1 ) )) (PreH5 : (pointf_xy_sorted_range out 0 (n - 1 ) )) (PreH6 : (2 <= n)) (PreH7 : (n <= 50000)) (PreH8 : (((@Zlength PointF) (input)) = n)) (PreH9 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (input)) )) (PreH10 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (input)) )) (PreH11 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa input ) /\ ((@In PointF) pb input )) /\ ((@In PointF) pc input )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH12 : (((@Zlength PointF) (hull_init)) = (2 * n ))) (PreH13 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_init)) )) (PreH14 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_init)) )),
  (PointFArray.full pts n out )
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  (PointFArray.full hull (2 * n ) hull_init )
|--
  “ (pointf_xy_sorted out ) ”
.

Definition convex_hull_float_partial_solve_wit_2_aux :=
forall (input: (@list PointF)) (hull_init: (@list PointF)) (pts: Z) (n: Z) (hull: Z) (out: (@list PointF))  (PreH1 : (pointf_permutation input out )) (PreH2 : (pointf_same_outside_range input out 0 (n - 1 ) )) (PreH3 : (pointf_xy_sorted_range out 0 (n - 1 ) )) (PreH4 : (2 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (((@Zlength PointF) (input)) = n)) (PreH7 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (input)) )) (PreH8 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (input)) )) (PreH9 : forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa input ) /\ ((@In PointF) pb input )) /\ ((@In PointF) pc input )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) )))) (PreH10 : (((@Zlength PointF) (hull_init)) = (2 * n ))) (PreH11 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_init)) )) (PreH12 : ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_init)) )),
  (PointFArray.full pts n out )
  **  (PointFArray.full hull (2 * n ) hull_init )
|--
  “ (2 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (((@Zlength PointF) (out)) = n) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (out)) ) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (out)) ) ”
  &&  “ forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa out ) /\ ((@In PointF) pb out )) /\ ((@In PointF) pc out )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) ))) ”
  &&  “ (pointf_xy_sorted out ) ”
  &&  “ (((@Zlength PointF) (hull_init)) = (2 * n )) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_init)) ) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_init)) ) ”
  &&  “ (pointf_permutation input out ) ”
  &&  “ (pointf_same_outside_range input out 0 (n - 1 ) ) ”
  &&  “ (pointf_xy_sorted_range out 0 (n - 1 ) ) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (((@Zlength PointF) (input)) = n) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (input)) ) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (input)) ) ”
  &&  “ forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa input ) /\ ((@In PointF) pb input )) /\ ((@In PointF) pc input )) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa)))) ) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))) )) /\ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) )) /\ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) )) /\ (fp32_isFinite (pointf_cross (pa) (pb) (pc)) ))) ”
  &&  “ (((@Zlength PointF) (hull_init)) = (2 * n )) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_x) (hull_init)) ) ”
  &&  “ ((@Forall fp32) fp32_isFinite ((@map PointF fp32) (pointf_get_y) (hull_init)) ) ”
  &&  (PointFArray.full pts n out )
  **  (PointFArray.full hull (2 * n ) hull_init )
.

Definition convex_hull_float_partial_solve_wit_2 := convex_hull_float_partial_solve_wit_2_pure -> convex_hull_float_partial_solve_wit_2_aux.

Module Type VC_Correct.

Include pointf_array_Strategy_Correct.

Axiom proof_of_point_cmp_xy_safety_wit_1 : point_cmp_xy_safety_wit_1.
Axiom proof_of_point_cmp_xy_safety_wit_2 : point_cmp_xy_safety_wit_2.
Axiom proof_of_point_cmp_xy_safety_wit_3 : point_cmp_xy_safety_wit_3.
Axiom proof_of_point_cmp_xy_safety_wit_4 : point_cmp_xy_safety_wit_4.
Axiom proof_of_point_cmp_xy_safety_wit_5 : point_cmp_xy_safety_wit_5.
Axiom proof_of_point_cmp_xy_safety_wit_6 : point_cmp_xy_safety_wit_6.
Axiom proof_of_point_cmp_xy_safety_wit_7 : point_cmp_xy_safety_wit_7.
Axiom proof_of_point_cmp_xy_safety_wit_8 : point_cmp_xy_safety_wit_8.
Axiom proof_of_point_cmp_xy_safety_wit_9 : point_cmp_xy_safety_wit_9.
Axiom proof_of_point_cmp_xy_safety_wit_10 : point_cmp_xy_safety_wit_10.
Axiom proof_of_point_cmp_xy_safety_wit_11 : point_cmp_xy_safety_wit_11.
Axiom proof_of_point_cmp_xy_return_wit_1 : point_cmp_xy_return_wit_1.
Axiom proof_of_point_cmp_xy_return_wit_2 : point_cmp_xy_return_wit_2.
Axiom proof_of_point_cmp_xy_return_wit_3 : point_cmp_xy_return_wit_3.
Axiom proof_of_point_cmp_xy_return_wit_4 : point_cmp_xy_return_wit_4.
Axiom proof_of_point_cmp_xy_return_wit_5 : point_cmp_xy_return_wit_5.
Axiom proof_of_point_cross_safety_wit_1 : point_cross_safety_wit_1.
Axiom proof_of_point_cross_safety_wit_2 : point_cross_safety_wit_2.
Axiom proof_of_point_cross_safety_wit_3 : point_cross_safety_wit_3.
Axiom proof_of_point_cross_safety_wit_4 : point_cross_safety_wit_4.
Axiom proof_of_point_cross_safety_wit_5 : point_cross_safety_wit_5.
Axiom proof_of_point_cross_safety_wit_6 : point_cross_safety_wit_6.
Axiom proof_of_point_cross_safety_wit_7 : point_cross_safety_wit_7.
Axiom proof_of_point_cross_return_wit_1 : point_cross_return_wit_1.
Axiom proof_of_swap_points_return_wit_1 : swap_points_return_wit_1.
Axiom proof_of_swap_points_partial_solve_wit_1 : swap_points_partial_solve_wit_1.
Axiom proof_of_swap_points_partial_solve_wit_2 : swap_points_partial_solve_wit_2.
Axiom proof_of_swap_points_partial_solve_wit_3 : swap_points_partial_solve_wit_3.
Axiom proof_of_swap_points_partial_solve_wit_4 : swap_points_partial_solve_wit_4.
Axiom proof_of_swap_points_partial_solve_wit_5 : swap_points_partial_solve_wit_5.
Axiom proof_of_swap_points_partial_solve_wit_6 : swap_points_partial_solve_wit_6.
Axiom proof_of_swap_points_partial_solve_wit_7 : swap_points_partial_solve_wit_7.
Axiom proof_of_swap_points_partial_solve_wit_8 : swap_points_partial_solve_wit_8.
Axiom proof_of_partition_xy_points_safety_wit_1 : partition_xy_points_safety_wit_1.
Axiom proof_of_partition_xy_points_safety_wit_2 : partition_xy_points_safety_wit_2.
Axiom proof_of_partition_xy_points_safety_wit_3 : partition_xy_points_safety_wit_3.
Axiom proof_of_partition_xy_points_safety_wit_4 : partition_xy_points_safety_wit_4.
Axiom proof_of_partition_xy_points_safety_wit_5 : partition_xy_points_safety_wit_5.
Axiom proof_of_partition_xy_points_safety_wit_6 : partition_xy_points_safety_wit_6.
Axiom proof_of_partition_xy_points_safety_wit_7 : partition_xy_points_safety_wit_7.
Axiom proof_of_partition_xy_points_safety_wit_8 : partition_xy_points_safety_wit_8.
Axiom proof_of_partition_xy_points_safety_wit_9 : partition_xy_points_safety_wit_9.
Axiom proof_of_partition_xy_points_safety_wit_10 : partition_xy_points_safety_wit_10.
Axiom proof_of_partition_xy_points_safety_wit_11 : partition_xy_points_safety_wit_11.
Axiom proof_of_partition_xy_points_safety_wit_12 : partition_xy_points_safety_wit_12.
Axiom proof_of_partition_xy_points_safety_wit_13 : partition_xy_points_safety_wit_13.
Axiom proof_of_partition_xy_points_entail_wit_1 : partition_xy_points_entail_wit_1.
Axiom proof_of_partition_xy_points_entail_wit_2_1 : partition_xy_points_entail_wit_2_1.
Axiom proof_of_partition_xy_points_entail_wit_2_2 : partition_xy_points_entail_wit_2_2.
Axiom proof_of_partition_xy_points_entail_wit_2_3 : partition_xy_points_entail_wit_2_3.
Axiom proof_of_partition_xy_points_return_wit_1 : partition_xy_points_return_wit_1.
Axiom proof_of_partition_xy_points_return_wit_2 : partition_xy_points_return_wit_2.
Axiom proof_of_partition_xy_points_partial_solve_wit_1 : partition_xy_points_partial_solve_wit_1.
Axiom proof_of_partition_xy_points_partial_solve_wit_2 : partition_xy_points_partial_solve_wit_2.
Axiom proof_of_partition_xy_points_partial_solve_wit_3 : partition_xy_points_partial_solve_wit_3.
Axiom proof_of_partition_xy_points_partial_solve_wit_4 : partition_xy_points_partial_solve_wit_4.
Axiom proof_of_partition_xy_points_partial_solve_wit_5_pure : partition_xy_points_partial_solve_wit_5_pure.
Axiom proof_of_partition_xy_points_partial_solve_wit_5 : partition_xy_points_partial_solve_wit_5.
Axiom proof_of_partition_xy_points_partial_solve_wit_6 : partition_xy_points_partial_solve_wit_6.
Axiom proof_of_partition_xy_points_partial_solve_wit_7 : partition_xy_points_partial_solve_wit_7.
Axiom proof_of_quicksort_xy_points_safety_wit_1 : quicksort_xy_points_safety_wit_1.
Axiom proof_of_quicksort_xy_points_safety_wit_2 : quicksort_xy_points_safety_wit_2.
Axiom proof_of_quicksort_xy_points_safety_wit_3 : quicksort_xy_points_safety_wit_3.
Axiom proof_of_quicksort_xy_points_safety_wit_4 : quicksort_xy_points_safety_wit_4.
Axiom proof_of_quicksort_xy_points_safety_wit_5 : quicksort_xy_points_safety_wit_5.
Axiom proof_of_quicksort_xy_points_safety_wit_6 : quicksort_xy_points_safety_wit_6.
Axiom proof_of_quicksort_xy_points_safety_wit_7 : quicksort_xy_points_safety_wit_7.
Axiom proof_of_quicksort_xy_points_return_wit_1 : quicksort_xy_points_return_wit_1.
Axiom proof_of_quicksort_xy_points_return_wit_2 : quicksort_xy_points_return_wit_2.
Axiom proof_of_quicksort_xy_points_return_wit_3 : quicksort_xy_points_return_wit_3.
Axiom proof_of_quicksort_xy_points_return_wit_4 : quicksort_xy_points_return_wit_4.
Axiom proof_of_quicksort_xy_points_partial_solve_wit_1 : quicksort_xy_points_partial_solve_wit_1.
Axiom proof_of_quicksort_xy_points_partial_solve_wit_2_pure : quicksort_xy_points_partial_solve_wit_2_pure.
Axiom proof_of_quicksort_xy_points_partial_solve_wit_2 : quicksort_xy_points_partial_solve_wit_2.
Axiom proof_of_quicksort_xy_points_partial_solve_wit_3_pure : quicksort_xy_points_partial_solve_wit_3_pure.
Axiom proof_of_quicksort_xy_points_partial_solve_wit_3 : quicksort_xy_points_partial_solve_wit_3.
Axiom proof_of_quicksort_xy_points_partial_solve_wit_4_pure : quicksort_xy_points_partial_solve_wit_4_pure.
Axiom proof_of_quicksort_xy_points_partial_solve_wit_4 : quicksort_xy_points_partial_solve_wit_4.
Axiom proof_of_andrew_build_from_sorted_safety_wit_1 : andrew_build_from_sorted_safety_wit_1.
Axiom proof_of_andrew_build_from_sorted_safety_wit_2 : andrew_build_from_sorted_safety_wit_2.
Axiom proof_of_andrew_build_from_sorted_safety_wit_3 : andrew_build_from_sorted_safety_wit_3.
Axiom proof_of_andrew_build_from_sorted_safety_wit_4 : andrew_build_from_sorted_safety_wit_4.
Axiom proof_of_andrew_build_from_sorted_safety_wit_5 : andrew_build_from_sorted_safety_wit_5.
Axiom proof_of_andrew_build_from_sorted_safety_wit_6 : andrew_build_from_sorted_safety_wit_6.
Axiom proof_of_andrew_build_from_sorted_safety_wit_7 : andrew_build_from_sorted_safety_wit_7.
Axiom proof_of_andrew_build_from_sorted_safety_wit_8 : andrew_build_from_sorted_safety_wit_8.
Axiom proof_of_andrew_build_from_sorted_safety_wit_9 : andrew_build_from_sorted_safety_wit_9.
Axiom proof_of_andrew_build_from_sorted_safety_wit_10 : andrew_build_from_sorted_safety_wit_10.
Axiom proof_of_andrew_build_from_sorted_safety_wit_11 : andrew_build_from_sorted_safety_wit_11.
Axiom proof_of_andrew_build_from_sorted_safety_wit_12 : andrew_build_from_sorted_safety_wit_12.
Axiom proof_of_andrew_build_from_sorted_safety_wit_13 : andrew_build_from_sorted_safety_wit_13.
Axiom proof_of_andrew_build_from_sorted_safety_wit_14 : andrew_build_from_sorted_safety_wit_14.
Axiom proof_of_andrew_build_from_sorted_safety_wit_15 : andrew_build_from_sorted_safety_wit_15.
Axiom proof_of_andrew_build_from_sorted_safety_wit_16 : andrew_build_from_sorted_safety_wit_16.
Axiom proof_of_andrew_build_from_sorted_safety_wit_17 : andrew_build_from_sorted_safety_wit_17.
Axiom proof_of_andrew_build_from_sorted_safety_wit_18 : andrew_build_from_sorted_safety_wit_18.
Axiom proof_of_andrew_build_from_sorted_safety_wit_19 : andrew_build_from_sorted_safety_wit_19.
Axiom proof_of_andrew_build_from_sorted_safety_wit_20 : andrew_build_from_sorted_safety_wit_20.
Axiom proof_of_andrew_build_from_sorted_safety_wit_21 : andrew_build_from_sorted_safety_wit_21.
Axiom proof_of_andrew_build_from_sorted_safety_wit_22 : andrew_build_from_sorted_safety_wit_22.
Axiom proof_of_andrew_build_from_sorted_safety_wit_23 : andrew_build_from_sorted_safety_wit_23.
Axiom proof_of_andrew_build_from_sorted_safety_wit_24 : andrew_build_from_sorted_safety_wit_24.
Axiom proof_of_andrew_build_from_sorted_safety_wit_25 : andrew_build_from_sorted_safety_wit_25.
Axiom proof_of_andrew_build_from_sorted_safety_wit_26 : andrew_build_from_sorted_safety_wit_26.
Axiom proof_of_andrew_build_from_sorted_safety_wit_27 : andrew_build_from_sorted_safety_wit_27.
Axiom proof_of_andrew_build_from_sorted_safety_wit_28 : andrew_build_from_sorted_safety_wit_28.
Axiom proof_of_andrew_build_from_sorted_safety_wit_29 : andrew_build_from_sorted_safety_wit_29.
Axiom proof_of_andrew_build_from_sorted_safety_wit_30 : andrew_build_from_sorted_safety_wit_30.
Axiom proof_of_andrew_build_from_sorted_safety_wit_31 : andrew_build_from_sorted_safety_wit_31.
Axiom proof_of_andrew_build_from_sorted_safety_wit_32 : andrew_build_from_sorted_safety_wit_32.
Axiom proof_of_andrew_build_from_sorted_safety_wit_33 : andrew_build_from_sorted_safety_wit_33.
Axiom proof_of_andrew_build_from_sorted_safety_wit_34 : andrew_build_from_sorted_safety_wit_34.
Axiom proof_of_andrew_build_from_sorted_safety_wit_35 : andrew_build_from_sorted_safety_wit_35.
Axiom proof_of_andrew_build_from_sorted_safety_wit_36 : andrew_build_from_sorted_safety_wit_36.
Axiom proof_of_andrew_build_from_sorted_safety_wit_37 : andrew_build_from_sorted_safety_wit_37.
Axiom proof_of_andrew_build_from_sorted_safety_wit_38 : andrew_build_from_sorted_safety_wit_38.
Axiom proof_of_andrew_build_from_sorted_safety_wit_39 : andrew_build_from_sorted_safety_wit_39.
Axiom proof_of_andrew_build_from_sorted_safety_wit_40 : andrew_build_from_sorted_safety_wit_40.
Axiom proof_of_andrew_build_from_sorted_safety_wit_41 : andrew_build_from_sorted_safety_wit_41.
Axiom proof_of_andrew_build_from_sorted_safety_wit_42 : andrew_build_from_sorted_safety_wit_42.
Axiom proof_of_andrew_build_from_sorted_safety_wit_43 : andrew_build_from_sorted_safety_wit_43.
Axiom proof_of_andrew_build_from_sorted_safety_wit_44 : andrew_build_from_sorted_safety_wit_44.
Axiom proof_of_andrew_build_from_sorted_safety_wit_45 : andrew_build_from_sorted_safety_wit_45.
Axiom proof_of_andrew_build_from_sorted_safety_wit_46 : andrew_build_from_sorted_safety_wit_46.
Axiom proof_of_andrew_build_from_sorted_safety_wit_47 : andrew_build_from_sorted_safety_wit_47.
Axiom proof_of_andrew_build_from_sorted_safety_wit_48 : andrew_build_from_sorted_safety_wit_48.
Axiom proof_of_andrew_build_from_sorted_safety_wit_49 : andrew_build_from_sorted_safety_wit_49.
Axiom proof_of_andrew_build_from_sorted_safety_wit_50 : andrew_build_from_sorted_safety_wit_50.
Axiom proof_of_andrew_build_from_sorted_safety_wit_51 : andrew_build_from_sorted_safety_wit_51.
Axiom proof_of_andrew_build_from_sorted_safety_wit_52 : andrew_build_from_sorted_safety_wit_52.
Axiom proof_of_andrew_build_from_sorted_safety_wit_53 : andrew_build_from_sorted_safety_wit_53.
Axiom proof_of_andrew_build_from_sorted_safety_wit_54 : andrew_build_from_sorted_safety_wit_54.
Axiom proof_of_andrew_build_from_sorted_safety_wit_55 : andrew_build_from_sorted_safety_wit_55.
Axiom proof_of_andrew_build_from_sorted_safety_wit_56 : andrew_build_from_sorted_safety_wit_56.
Axiom proof_of_andrew_build_from_sorted_safety_wit_57 : andrew_build_from_sorted_safety_wit_57.
Axiom proof_of_andrew_build_from_sorted_safety_wit_58 : andrew_build_from_sorted_safety_wit_58.
Axiom proof_of_andrew_build_from_sorted_safety_wit_59 : andrew_build_from_sorted_safety_wit_59.
Axiom proof_of_andrew_build_from_sorted_safety_wit_60 : andrew_build_from_sorted_safety_wit_60.
Axiom proof_of_andrew_build_from_sorted_safety_wit_61 : andrew_build_from_sorted_safety_wit_61.
Axiom proof_of_andrew_build_from_sorted_safety_wit_62 : andrew_build_from_sorted_safety_wit_62.
Axiom proof_of_andrew_build_from_sorted_safety_wit_63 : andrew_build_from_sorted_safety_wit_63.
Axiom proof_of_andrew_build_from_sorted_safety_wit_64 : andrew_build_from_sorted_safety_wit_64.
Axiom proof_of_andrew_build_from_sorted_safety_wit_65 : andrew_build_from_sorted_safety_wit_65.
Axiom proof_of_andrew_build_from_sorted_safety_wit_66 : andrew_build_from_sorted_safety_wit_66.
Axiom proof_of_andrew_build_from_sorted_safety_wit_67 : andrew_build_from_sorted_safety_wit_67.
Axiom proof_of_andrew_build_from_sorted_safety_wit_68 : andrew_build_from_sorted_safety_wit_68.
Axiom proof_of_andrew_build_from_sorted_entail_wit_1 : andrew_build_from_sorted_entail_wit_1.
Axiom proof_of_andrew_build_from_sorted_entail_wit_2 : andrew_build_from_sorted_entail_wit_2.
Axiom proof_of_andrew_build_from_sorted_entail_wit_3 : andrew_build_from_sorted_entail_wit_3.
Axiom proof_of_andrew_build_from_sorted_entail_wit_4_1 : andrew_build_from_sorted_entail_wit_4_1.
Axiom proof_of_andrew_build_from_sorted_entail_wit_4_2 : andrew_build_from_sorted_entail_wit_4_2.
Axiom proof_of_andrew_build_from_sorted_entail_wit_5 : andrew_build_from_sorted_entail_wit_5.
Axiom proof_of_andrew_build_from_sorted_entail_wit_6 : andrew_build_from_sorted_entail_wit_6.
Axiom proof_of_andrew_build_from_sorted_entail_wit_7 : andrew_build_from_sorted_entail_wit_7.
Axiom proof_of_andrew_build_from_sorted_entail_wit_8_1 : andrew_build_from_sorted_entail_wit_8_1.
Axiom proof_of_andrew_build_from_sorted_entail_wit_8_2 : andrew_build_from_sorted_entail_wit_8_2.
Axiom proof_of_andrew_build_from_sorted_return_wit_1 : andrew_build_from_sorted_return_wit_1.
Axiom proof_of_andrew_build_from_sorted_partial_solve_wit_1 : andrew_build_from_sorted_partial_solve_wit_1.
Axiom proof_of_andrew_build_from_sorted_partial_solve_wit_2 : andrew_build_from_sorted_partial_solve_wit_2.
Axiom proof_of_andrew_build_from_sorted_partial_solve_wit_3 : andrew_build_from_sorted_partial_solve_wit_3.
Axiom proof_of_andrew_build_from_sorted_partial_solve_wit_4 : andrew_build_from_sorted_partial_solve_wit_4.
Axiom proof_of_andrew_build_from_sorted_partial_solve_wit_5 : andrew_build_from_sorted_partial_solve_wit_5.
Axiom proof_of_andrew_build_from_sorted_partial_solve_wit_6 : andrew_build_from_sorted_partial_solve_wit_6.
Axiom proof_of_andrew_build_from_sorted_partial_solve_wit_7 : andrew_build_from_sorted_partial_solve_wit_7.
Axiom proof_of_andrew_build_from_sorted_partial_solve_wit_8 : andrew_build_from_sorted_partial_solve_wit_8.
Axiom proof_of_andrew_build_from_sorted_partial_solve_wit_9 : andrew_build_from_sorted_partial_solve_wit_9.
Axiom proof_of_andrew_build_from_sorted_partial_solve_wit_10 : andrew_build_from_sorted_partial_solve_wit_10.
Axiom proof_of_andrew_build_from_sorted_partial_solve_wit_11 : andrew_build_from_sorted_partial_solve_wit_11.
Axiom proof_of_andrew_build_from_sorted_partial_solve_wit_12 : andrew_build_from_sorted_partial_solve_wit_12.
Axiom proof_of_andrew_build_from_sorted_partial_solve_wit_13 : andrew_build_from_sorted_partial_solve_wit_13.
Axiom proof_of_andrew_build_from_sorted_partial_solve_wit_14 : andrew_build_from_sorted_partial_solve_wit_14.
Axiom proof_of_andrew_build_from_sorted_partial_solve_wit_15 : andrew_build_from_sorted_partial_solve_wit_15.
Axiom proof_of_andrew_build_from_sorted_partial_solve_wit_16 : andrew_build_from_sorted_partial_solve_wit_16.
Axiom proof_of_andrew_build_from_sorted_partial_solve_wit_17 : andrew_build_from_sorted_partial_solve_wit_17.
Axiom proof_of_andrew_build_from_sorted_partial_solve_wit_18 : andrew_build_from_sorted_partial_solve_wit_18.
Axiom proof_of_andrew_build_from_sorted_partial_solve_wit_19 : andrew_build_from_sorted_partial_solve_wit_19.
Axiom proof_of_andrew_build_from_sorted_partial_solve_wit_20 : andrew_build_from_sorted_partial_solve_wit_20.
Axiom proof_of_andrew_build_from_sorted_partial_solve_wit_21 : andrew_build_from_sorted_partial_solve_wit_21.
Axiom proof_of_andrew_build_from_sorted_partial_solve_wit_22 : andrew_build_from_sorted_partial_solve_wit_22.
Axiom proof_of_andrew_build_from_sorted_partial_solve_wit_23 : andrew_build_from_sorted_partial_solve_wit_23.
Axiom proof_of_andrew_build_from_sorted_partial_solve_wit_24 : andrew_build_from_sorted_partial_solve_wit_24.
Axiom proof_of_andrew_build_from_sorted_partial_solve_wit_25 : andrew_build_from_sorted_partial_solve_wit_25.
Axiom proof_of_andrew_build_from_sorted_partial_solve_wit_26 : andrew_build_from_sorted_partial_solve_wit_26.
Axiom proof_of_andrew_build_from_sorted_partial_solve_wit_27 : andrew_build_from_sorted_partial_solve_wit_27.
Axiom proof_of_andrew_build_from_sorted_partial_solve_wit_28 : andrew_build_from_sorted_partial_solve_wit_28.
Axiom proof_of_andrew_build_from_sorted_partial_solve_wit_29 : andrew_build_from_sorted_partial_solve_wit_29.
Axiom proof_of_andrew_build_from_sorted_partial_solve_wit_30 : andrew_build_from_sorted_partial_solve_wit_30.
Axiom proof_of_andrew_build_from_sorted_partial_solve_wit_31 : andrew_build_from_sorted_partial_solve_wit_31.
Axiom proof_of_andrew_build_from_sorted_partial_solve_wit_32 : andrew_build_from_sorted_partial_solve_wit_32.
Axiom proof_of_convex_hull_float_safety_wit_1 : convex_hull_float_safety_wit_1.
Axiom proof_of_convex_hull_float_safety_wit_2 : convex_hull_float_safety_wit_2.
Axiom proof_of_convex_hull_float_safety_wit_3 : convex_hull_float_safety_wit_3.
Axiom proof_of_convex_hull_float_return_wit_1 : convex_hull_float_return_wit_1.
Axiom proof_of_convex_hull_float_partial_solve_wit_1 : convex_hull_float_partial_solve_wit_1.
Axiom proof_of_convex_hull_float_partial_solve_wit_2_pure : convex_hull_float_partial_solve_wit_2_pure.
Axiom proof_of_convex_hull_float_partial_solve_wit_2 : convex_hull_float_partial_solve_wit_2.

End VC_Correct.
