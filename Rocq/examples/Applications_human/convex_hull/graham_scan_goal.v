From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.convex_hull.convex_hull_lib.
Require Import SimpleC.EE.QCP_demos_LLM.sll_merge_rel_lib.
Local Open Scope monad.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap relations.
From FP Require Import PartialOrder_Setoid BourbakiWitt.
Local Open Scope sac.
From SimpleC.EE.Applications_human.convex_hull Require Import point_array_strategy_goal.
From SimpleC.EE.Applications_human.convex_hull Require Import point_array_strategy_proof.
From SimpleC.EE.Applications_human.convex_hull Require Import safeexec_strategy_goal.
From SimpleC.EE.Applications_human.convex_hull Require Import safeexec_strategy_proof.

Module Specs.
Module graham_scan.
Definition default : naive_C_Rules.Spec ([ * struct "Point"; i32;  * struct "Point"], i32)%ctype :=
  fun F =>
ALL (pts_l: (@list Point)),
HoareFun ([ * struct "Point"; i32;  * struct "Point"], i32)%ctype
  (fun '((_ as pts), ((_ as n), (_ as hull))) =>
  (“ (2 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (((@Zlength Point) (pts_l)) = n) ”
  &&  “ (points_in_bound pts_l ) ”
  &&  (PointArray.full pts n pts_l )
  **  (PointArray.undef_full hull n )))
  (fun '((_ as pts), ((_ as n), (_ as hull))) retval =>
  (EX (pts_out: (@list Point))  (hull_out: (@list Point)) ,
  “ (((@Zlength Point) (pts_out)) = n) ”
  &&  “ (((@Zlength Point) (hull_out)) <= n) ”
  &&  “ (((@Zlength Point) (hull_out)) >= 1) ”
  &&  “ (points_in_bound pts_out ) ”
  &&  “ (point_permutation pts_l pts_out ) ”
  &&  “ (is_convex_hull pts_l hull_out ) ”
  &&  “ (retval = ((@Zlength Point) (hull_out))) ”
  &&  (PointArray.full pts n pts_out )
  **  (PointArray.seg hull 0 retval hull_out )
  **  (PointArray.undef_seg hull retval n )))
  F.
End graham_scan.
Module quicksort_polar_points.
Definition default : naive_C_Rules.Spec ([ * struct "Point"; i32; i32; i32; i32; i32], void)%ctype :=
  fun F =>
ALL (pts_l: (@list Point)),
HoareFun ([ * struct "Point"; i32; i32; i32; i32; i32], void)%ctype
  (fun '((_ as pts), ((_ as n), ((_ as left), ((_ as right), ((_ as gx), (_ as gy)))))) =>
  (“ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= left) ”
  &&  “ ((-1) <= right) ”
  &&  “ (right < n) ”
  &&  “ (((@Zlength Point) (pts_l)) = n) ”
  &&  “ (points_in_bound pts_l ) ”
  &&  “ (point_in_bound (point_mk (gx) (gy)) ) ”
  &&  “ (leftmost (point_mk (gx) (gy)) pts_l ) ”
  &&  (PointArray.full pts n pts_l )))
  (fun '((_ as pts), ((_ as n), ((_ as left), ((_ as right), ((_ as gx), (_ as gy)))))) (_ : unit) =>
  (EX (pts_out: (@list Point)) ,
  “ (((@Zlength Point) (pts_out)) = n) ”
  &&  “ (points_in_bound pts_out ) ”
  &&  “ (leftmost (point_mk (gx) (gy)) pts_out ) ”
  &&  “ (point_permutation pts_l pts_out ) ”
  &&  “ (point_same_outside_range pts_l pts_out left right ) ”
  &&  “ (point_sorted_range (point_mk (gx) (gy)) pts_out left right ) ”
  &&  (PointArray.full pts n pts_out )))
  F.
End quicksort_polar_points.
Module partition_polar_points.
Definition default : naive_C_Rules.Spec ([ * struct "Point"; i32; i32; i32; i32; i32], i32)%ctype :=
  fun F =>
ALL (pts_l: (@list Point)),
HoareFun ([ * struct "Point"; i32; i32; i32; i32; i32], i32)%ctype
  (fun '((_ as pts), ((_ as n), ((_ as low), ((_ as high), ((_ as gx), (_ as gy)))))) =>
  (“ (0 <= low) ”
  &&  “ (low <= high) ”
  &&  “ (high < n) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (((@Zlength Point) (pts_l)) = n) ”
  &&  “ (points_in_bound pts_l ) ”
  &&  “ (point_in_bound (point_mk (gx) (gy)) ) ”
  &&  “ (leftmost (point_mk (gx) (gy)) pts_l ) ”
  &&  (PointArray.full pts n pts_l )))
  (fun '((_ as pts), ((_ as n), ((_ as low), ((_ as high), ((_ as gx), (_ as gy)))))) retval =>
  (EX (pts_out: (@list Point)) ,
  “ (low <= retval) ”
  &&  “ (retval <= high) ”
  &&  “ (((@Zlength Point) (pts_out)) = n) ”
  &&  “ (points_in_bound pts_out ) ”
  &&  “ (leftmost (point_mk (gx) (gy)) pts_out ) ”
  &&  “ (point_permutation pts_l pts_out ) ”
  &&  “ (point_same_outside_range pts_l pts_out low high ) ”
  &&  “ (point_polar_partitioned_at (point_mk (gx) (gy)) pts_out low high retval ) ”
  &&  (PointArray.full pts n pts_out )))
  F.
End partition_polar_points.
Module swap_points.
Definition default : naive_C_Rules.Spec ([ * struct "Point"; i32; i32; i32], void)%ctype :=
  fun F =>
ALL (pts_l: (@list Point)),
HoareFun ([ * struct "Point"; i32; i32; i32], void)%ctype
  (fun '((_ as pts), ((_ as n), ((_ as i), (_ as j)))) =>
  (“ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < n) ”
  &&  “ (i <> j) ”
  &&  “ (((@Zlength Point) (pts_l)) = n) ”
  &&  (PointArray.full pts n pts_l )))
  (fun '((_ as pts), ((_ as n), ((_ as i), (_ as j)))) (_ : unit) =>
  (“ (((@Zlength Point) (pts_l)) = n) ”
  &&  (PointArray.full pts n (point_swap (pts_l) (i) (j)) )))
  F.
End swap_points.
Module build_hull_from_sorted_tail.
Definition low_level_spec : naive_C_Rules.Spec ([ * struct "Point";  * struct "Point"; i32;  * struct "Point"], i32)%ctype :=
  fun F =>
ALL (pivot0: Point),
ALL (l: (@list Point)),
ALL (X: (unit -> ((@list Point) -> Prop))),
HoareFun ([ * struct "Point";  * struct "Point"; i32;  * struct "Point"], i32)%ctype
  (fun '((_ as pivot), ((_ as sorted_tail), ((_ as tail_n), (_ as hull)))) =>
  (“ (1 <= tail_n) ”
  &&  “ (tail_n < INT_MAX) ”
  &&  “ (tail_n = ((@Zlength Point) (l))) ”
  &&  “ (point_polar_sorted pivot0 l ) ”
  &&  “ (leftmost pivot0 ((@rev Point) (l)) ) ”
  &&  “ (point_in_bound pivot0 ) ”
  &&  “ (points_in_bound l ) ”
  &&  “ ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (empty_point_stack)) (build_hull (pivot0) (l)) X ) ”
  &&  (store_point pivot pivot0 )
  **  (PointArray.full sorted_tail tail_n l )
  **  (PointArray.undef_full hull (tail_n + 1 ) )))
  (fun '((_ as pivot), ((_ as sorted_tail), ((_ as tail_n), (_ as hull)))) retval =>
  (EX (stk: (@list Point)) ,
  “ (retval = ((@Zlength Point) (((@rev Point) (stk))))) ”
  &&  “ (point_in_bound pivot0 ) ”
  &&  “ (points_in_bound l ) ”
  &&  “ (points_in_bound ((@rev Point) (stk)) ) ”
  &&  “ ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) ((@Monad.ret ( StateRelMonad.M  (@list Point)) _ unit) (tt)) X ) ”
  &&  (store_point pivot pivot0 )
  **  (PointArray.full sorted_tail tail_n l )
  **  (PointArray.seg hull 0 retval ((@rev Point) (stk)) )
  **  (PointArray.undef_seg hull retval (tail_n + 1 ) )))
  F.
Definition high_level_spec : naive_C_Rules.Spec ([ * struct "Point";  * struct "Point"; i32;  * struct "Point"], i32)%ctype :=
  fun F =>
ALL (pivot0: Point),
ALL (l: (@list Point)),
HoareFun ([ * struct "Point";  * struct "Point"; i32;  * struct "Point"], i32)%ctype
  (fun '((_ as pivot), ((_ as sorted_tail), ((_ as tail_n), (_ as hull)))) =>
  (“ (1 <= tail_n) ”
  &&  “ (tail_n < INT_MAX) ”
  &&  “ (tail_n = ((@Zlength Point) (l))) ”
  &&  “ (point_polar_sorted pivot0 l ) ”
  &&  “ (leftmost pivot0 ((@rev Point) (l)) ) ”
  &&  “ (point_in_bound pivot0 ) ”
  &&  “ (points_in_bound l ) ”
  &&  (store_point pivot pivot0 )
  **  (PointArray.full sorted_tail tail_n l )
  **  (PointArray.undef_full hull (tail_n + 1 ) )))
  (fun '((_ as pivot), ((_ as sorted_tail), ((_ as tail_n), (_ as hull)))) retval =>
  (EX (hull_out: (@list Point)) ,
  “ (retval = ((@Zlength Point) (hull_out))) ”
  &&  “ (point_in_bound pivot0 ) ”
  &&  “ (points_in_bound l ) ”
  &&  “ (is_convex_hull ((@cons Point) (pivot0) (l)) hull_out ) ”
  &&  (store_point pivot pivot0 )
  **  (PointArray.full sorted_tail tail_n l )
  **  (PointArray.seg hull 0 retval hull_out )
  **  (PointArray.undef_seg hull retval (tail_n + 1 ) )))
  F.
End build_hull_from_sorted_tail.
Module cmp_polar.
Definition default : naive_C_Rules.Spec ([i32; i32; i32; i32; i32; i32], i32)%ctype :=
  fun F =>
HoareFun ([i32; i32; i32; i32; i32; i32], i32)%ctype
  (fun '((_ as gp_x), ((_ as gp_y), ((_ as a_x), ((_ as a_y), ((_ as b_x), (_ as b_y)))))) =>
  (“ (point_in_bound (point_mk (gp_x) (gp_y)) ) ”
  &&  “ (point_in_bound (point_mk (a_x) (a_y)) ) ”
  &&  “ (point_in_bound (point_mk (b_x) (b_y)) ) ”
  &&  emp))
  (fun '((_ as gp_x), ((_ as gp_y), ((_ as a_x), ((_ as a_y), ((_ as b_x), (_ as b_y)))))) retval =>
  (“ (retval = (point_cmp_polar ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y))))) ”
  &&  emp))
  F.
End cmp_polar.
Module dot_prod.
Definition default : naive_C_Rules.Spec ([i32; i32; i32; i32; i32; i32], i32)%ctype :=
  fun F =>
HoareFun ([i32; i32; i32; i32; i32; i32], i32)%ctype
  (fun '((_ as a_x), ((_ as a_y), ((_ as b_x), ((_ as b_y), ((_ as c_x), (_ as c_y)))))) =>
  (“ ((-point_bound) <= a_x) ”
  &&  “ (a_x <= point_bound) ”
  &&  “ ((-point_bound) <= a_y) ”
  &&  “ (a_y <= point_bound) ”
  &&  “ ((-point_bound) <= b_x) ”
  &&  “ (b_x <= point_bound) ”
  &&  “ ((-point_bound) <= b_y) ”
  &&  “ (b_y <= point_bound) ”
  &&  “ ((-point_bound) <= c_x) ”
  &&  “ (c_x <= point_bound) ”
  &&  “ ((-point_bound) <= c_y) ”
  &&  “ (c_y <= point_bound) ”
  &&  emp))
  (fun '((_ as a_x), ((_ as a_y), ((_ as b_x), ((_ as b_y), ((_ as c_x), (_ as c_y)))))) retval =>
  (“ (retval = (point_dot_by_value (a_x) (a_y) (b_x) (b_y) (c_x) (c_y))) ”
  &&  emp))
  F.
End dot_prod.
Module cross_prod.
Definition default : naive_C_Rules.Spec ([i32; i32; i32; i32; i32; i32], i32)%ctype :=
  fun F =>
HoareFun ([i32; i32; i32; i32; i32; i32], i32)%ctype
  (fun '((_ as a_x), ((_ as a_y), ((_ as b_x), ((_ as b_y), ((_ as c_x), (_ as c_y)))))) =>
  (“ ((-point_bound) <= a_x) ”
  &&  “ (a_x <= point_bound) ”
  &&  “ ((-point_bound) <= a_y) ”
  &&  “ (a_y <= point_bound) ”
  &&  “ ((-point_bound) <= b_x) ”
  &&  “ (b_x <= point_bound) ”
  &&  “ ((-point_bound) <= b_y) ”
  &&  “ (b_y <= point_bound) ”
  &&  “ ((-point_bound) <= c_x) ”
  &&  “ (c_x <= point_bound) ”
  &&  “ ((-point_bound) <= c_y) ”
  &&  “ (c_y <= point_bound) ”
  &&  emp))
  (fun '((_ as a_x), ((_ as a_y), ((_ as b_x), ((_ as b_y), ((_ as c_x), (_ as c_y)))))) retval =>
  (“ (retval = (point_cross_by_value (a_x) (a_y) (b_x) (b_y) (c_x) (c_y))) ”
  &&  emp))
  F.
End cross_prod.
Module leftdown.
Definition default : naive_C_Rules.Spec ([i32; i32; i32; i32], i32)%ctype :=
  fun F =>
HoareFun ([i32; i32; i32; i32], i32)%ctype
  (fun '((_ as a_x), ((_ as a_y), ((_ as b_x), (_ as b_y)))) =>
  (TT && emp ))
  (fun '((_ as a_x), ((_ as a_y), ((_ as b_x), (_ as b_y)))) retval =>
  (“ (retval = (point_cmp_leftdown ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y))))) ”
  &&  emp))
  F.
End leftdown.
End Specs.

Module FnPtrSpec.
Module graham_scan.
Definition default : Assertion :=
  func_ptr_spec ( &( "graham_scan" ) ) Specs.graham_scan.default.
End graham_scan.
Module quicksort_polar_points.
Definition default : Assertion :=
  func_ptr_spec ( &( "quicksort_polar_points" ) ) Specs.quicksort_polar_points.default.
End quicksort_polar_points.
Module partition_polar_points.
Definition default : Assertion :=
  func_ptr_spec ( &( "partition_polar_points" ) ) Specs.partition_polar_points.default.
End partition_polar_points.
Module swap_points.
Definition default : Assertion :=
  func_ptr_spec ( &( "swap_points" ) ) Specs.swap_points.default.
End swap_points.
Module build_hull_from_sorted_tail.
Definition low_level_spec : Assertion :=
  func_ptr_spec ( &( "build_hull_from_sorted_tail" ) ) Specs.build_hull_from_sorted_tail.low_level_spec.
Definition high_level_spec : Assertion :=
  func_ptr_spec ( &( "build_hull_from_sorted_tail" ) ) Specs.build_hull_from_sorted_tail.high_level_spec.
End build_hull_from_sorted_tail.
Module cmp_polar.
Definition default : Assertion :=
  func_ptr_spec ( &( "cmp_polar" ) ) Specs.cmp_polar.default.
End cmp_polar.
Module dot_prod.
Definition default : Assertion :=
  func_ptr_spec ( &( "dot_prod" ) ) Specs.dot_prod.default.
End dot_prod.
Module cross_prod.
Definition default : Assertion :=
  func_ptr_spec ( &( "cross_prod" ) ) Specs.cross_prod.default.
End cross_prod.
Module leftdown.
Definition default : Assertion :=
  func_ptr_spec ( &( "leftdown" ) ) Specs.leftdown.default.
End leftdown.
End FnPtrSpec.

(*----- Function leftdown -----*)

Definition leftdown_safety_wit_1 :=
forall (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_x < b_x)),
  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (1 <> (INT_MIN)) ”
.

Definition leftdown_safety_wit_2 :=
forall (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_x < b_x)),
  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition leftdown_safety_wit_3 :=
forall (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_x > b_x)) (PreH2 : (a_x >= b_x)),
  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition leftdown_safety_wit_4 :=
forall (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_y < b_y)) (PreH2 : (a_x <= b_x)) (PreH3 : (a_x >= b_x)),
  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (1 <> (INT_MIN)) ”
.

Definition leftdown_safety_wit_5 :=
forall (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_y < b_y)) (PreH2 : (a_x <= b_x)) (PreH3 : (a_x >= b_x)),
  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition leftdown_safety_wit_6 :=
forall (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_y > b_y)) (PreH2 : (a_y >= b_y)) (PreH3 : (a_x <= b_x)) (PreH4 : (a_x >= b_x)),
  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition leftdown_safety_wit_7 :=
forall (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_y <= b_y)) (PreH2 : (a_y >= b_y)) (PreH3 : (a_x <= b_x)) (PreH4 : (a_x >= b_x)),
  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition leftdown_entail_wit_1 :=
  TT && emp 
|--
  TT && emp 
.

Definition leftdown_return_wit_1 :=
(
forall (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_y <= b_y)) (PreH2 : (a_y >= b_y)) (PreH3 : (a_x <= b_x)) (PreH4 : (a_x >= b_x)),
  TT && emp 
|--
  “ (0 = (point_cmp_leftdown ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y))))) ”
  &&  emp
) \/
(
forall (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_y <= b_y)) (PreH2 : (a_y >= b_y)) (PreH3 : (a_x <= b_x)) (PreH4 : (a_x >= b_x)),
  TT && emp 
|--
  “ (0 = (point_cmp_leftdown ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y))))) ”
  &&  emp
).

Definition leftdown_return_wit_1_split_goal_1 :=
forall (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_y <= b_y)) (PreH2 : (a_y >= b_y)) (PreH3 : (a_x <= b_x)) (PreH4 : (a_x >= b_x)),
  (0 = (point_cmp_leftdown ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y)))))
.

Definition leftdown_return_wit_2 :=
(
forall (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_y > b_y)) (PreH2 : (a_y >= b_y)) (PreH3 : (a_x <= b_x)) (PreH4 : (a_x >= b_x)),
  TT && emp 
|--
  “ (1 = (point_cmp_leftdown ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y))))) ”
  &&  emp
) \/
(
forall (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_y > b_y)) (PreH2 : (a_y >= b_y)) (PreH3 : (a_x <= b_x)) (PreH4 : (a_x >= b_x)),
  TT && emp 
|--
  “ (1 = (point_cmp_leftdown ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y))))) ”
  &&  emp
).

Definition leftdown_return_wit_2_split_goal_1 :=
forall (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_y > b_y)) (PreH2 : (a_y >= b_y)) (PreH3 : (a_x <= b_x)) (PreH4 : (a_x >= b_x)),
  (1 = (point_cmp_leftdown ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y)))))
.

Definition leftdown_return_wit_3 :=
(
forall (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_y < b_y)) (PreH2 : (a_x <= b_x)) (PreH3 : (a_x >= b_x)),
  TT && emp 
|--
  “ ((-1) = (point_cmp_leftdown ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y))))) ”
  &&  emp
) \/
(
forall (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_y < b_y)) (PreH2 : (a_x <= b_x)) (PreH3 : (a_x >= b_x)),
  TT && emp 
|--
  “ ((-1) = (point_cmp_leftdown ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y))))) ”
  &&  emp
).

Definition leftdown_return_wit_3_split_goal_1 :=
forall (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_y < b_y)) (PreH2 : (a_x <= b_x)) (PreH3 : (a_x >= b_x)),
  ((-1) = (point_cmp_leftdown ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y)))))
.

Definition leftdown_return_wit_4 :=
(
forall (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_x > b_x)) (PreH2 : (a_x >= b_x)),
  TT && emp 
|--
  “ (1 = (point_cmp_leftdown ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y))))) ”
  &&  emp
) \/
(
forall (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_x > b_x)) (PreH2 : (a_x >= b_x)),
  TT && emp 
|--
  “ (1 = (point_cmp_leftdown ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y))))) ”
  &&  emp
).

Definition leftdown_return_wit_4_split_goal_1 :=
forall (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_x > b_x)) (PreH2 : (a_x >= b_x)),
  (1 = (point_cmp_leftdown ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y)))))
.

Definition leftdown_return_wit_5 :=
(
forall (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_x < b_x)),
  TT && emp 
|--
  “ ((-1) = (point_cmp_leftdown ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y))))) ”
  &&  emp
) \/
(
forall (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_x < b_x)),
  TT && emp 
|--
  “ ((-1) = (point_cmp_leftdown ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y))))) ”
  &&  emp
).

Definition leftdown_return_wit_5_split_goal_1 :=
forall (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_x < b_x)),
  ((-1) = (point_cmp_leftdown ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y)))))
.

(*----- Function cross_prod -----*)

Definition cross_prod_safety_wit_1 :=
(
forall (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (c_x: Z) (c_y: Z)  (PreH1 : ((-point_bound) <= a_x)) (PreH2 : (a_x <= point_bound)) (PreH3 : ((-point_bound) <= a_y)) (PreH4 : (a_y <= point_bound)) (PreH5 : ((-point_bound) <= b_x)) (PreH6 : (b_x <= point_bound)) (PreH7 : ((-point_bound) <= b_y)) (PreH8 : (b_y <= point_bound)) (PreH9 : ((-point_bound) <= c_x)) (PreH10 : (c_x <= point_bound)) (PreH11 : ((-point_bound) <= c_y)) (PreH12 : (c_y <= point_bound)),
  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
  **  ((( &( "c_x" ) )) # Int  |-> c_x)
  **  ((( &( "c_y" ) )) # Int  |-> c_y)
|--
  “ ((((b_x - a_x ) * (c_y - a_y ) ) - ((b_y - a_y ) * (c_x - a_x ) ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((b_x - a_x ) * (c_y - a_y ) ) - ((b_y - a_y ) * (c_x - a_x ) ) )) ”
) \/
(
forall (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (c_x: Z) (c_y: Z)  (PreH1 : ((-point_bound) <= a_x)) (PreH2 : (a_x <= point_bound)) (PreH3 : ((-point_bound) <= a_y)) (PreH4 : (a_y <= point_bound)) (PreH5 : ((-point_bound) <= b_x)) (PreH6 : (b_x <= point_bound)) (PreH7 : ((-point_bound) <= b_y)) (PreH8 : (b_y <= point_bound)) (PreH9 : ((-point_bound) <= c_x)) (PreH10 : (c_x <= point_bound)) (PreH11 : ((-point_bound) <= c_y)) (PreH12 : (c_y <= point_bound)),
  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
  **  ((( &( "c_x" ) )) # Int  |-> c_x)
  **  ((( &( "c_y" ) )) # Int  |-> c_y)
|--
  “ ((((b_x - a_x ) * (c_y - a_y ) ) - ((b_y - a_y ) * (c_x - a_x ) ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((b_x - a_x ) * (c_y - a_y ) ) - ((b_y - a_y ) * (c_x - a_x ) ) )) ”
).

Definition cross_prod_safety_wit_1_split_goal_1 :=
forall (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (c_x: Z) (c_y: Z)  (PreH1 : ((-point_bound) <= a_x)) (PreH2 : (a_x <= point_bound)) (PreH3 : ((-point_bound) <= a_y)) (PreH4 : (a_y <= point_bound)) (PreH5 : ((-point_bound) <= b_x)) (PreH6 : (b_x <= point_bound)) (PreH7 : ((-point_bound) <= b_y)) (PreH8 : (b_y <= point_bound)) (PreH9 : ((-point_bound) <= c_x)) (PreH10 : (c_x <= point_bound)) (PreH11 : ((-point_bound) <= c_y)) (PreH12 : (c_y <= point_bound)),
  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
  **  ((( &( "c_x" ) )) # Int  |-> c_x)
  **  ((( &( "c_y" ) )) # Int  |-> c_y)
|--
  “ ((((b_x - a_x ) * (c_y - a_y ) ) - ((b_y - a_y ) * (c_x - a_x ) ) ) <= INT_MAX) ”
.

Definition cross_prod_safety_wit_1_split_goal_2 :=
forall (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (c_x: Z) (c_y: Z)  (PreH1 : ((-point_bound) <= a_x)) (PreH2 : (a_x <= point_bound)) (PreH3 : ((-point_bound) <= a_y)) (PreH4 : (a_y <= point_bound)) (PreH5 : ((-point_bound) <= b_x)) (PreH6 : (b_x <= point_bound)) (PreH7 : ((-point_bound) <= b_y)) (PreH8 : (b_y <= point_bound)) (PreH9 : ((-point_bound) <= c_x)) (PreH10 : (c_x <= point_bound)) (PreH11 : ((-point_bound) <= c_y)) (PreH12 : (c_y <= point_bound)),
  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
  **  ((( &( "c_x" ) )) # Int  |-> c_x)
  **  ((( &( "c_y" ) )) # Int  |-> c_y)
|--
  “ ((INT_MIN) <= (((b_x - a_x ) * (c_y - a_y ) ) - ((b_y - a_y ) * (c_x - a_x ) ) )) ”
.

Definition cross_prod_safety_wit_2 :=
(
forall (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (c_x: Z) (c_y: Z)  (PreH1 : ((-point_bound) <= a_x)) (PreH2 : (a_x <= point_bound)) (PreH3 : ((-point_bound) <= a_y)) (PreH4 : (a_y <= point_bound)) (PreH5 : ((-point_bound) <= b_x)) (PreH6 : (b_x <= point_bound)) (PreH7 : ((-point_bound) <= b_y)) (PreH8 : (b_y <= point_bound)) (PreH9 : ((-point_bound) <= c_x)) (PreH10 : (c_x <= point_bound)) (PreH11 : ((-point_bound) <= c_y)) (PreH12 : (c_y <= point_bound)),
  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
  **  ((( &( "c_x" ) )) # Int  |-> c_x)
  **  ((( &( "c_y" ) )) # Int  |-> c_y)
|--
  “ (((b_y - a_y ) * (c_x - a_x ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((b_y - a_y ) * (c_x - a_x ) )) ”
) \/
(
forall (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (c_x: Z) (c_y: Z)  (PreH1 : ((-point_bound) <= a_x)) (PreH2 : (a_x <= point_bound)) (PreH3 : ((-point_bound) <= a_y)) (PreH4 : (a_y <= point_bound)) (PreH5 : ((-point_bound) <= b_x)) (PreH6 : (b_x <= point_bound)) (PreH7 : ((-point_bound) <= b_y)) (PreH8 : (b_y <= point_bound)) (PreH9 : ((-point_bound) <= c_x)) (PreH10 : (c_x <= point_bound)) (PreH11 : ((-point_bound) <= c_y)) (PreH12 : (c_y <= point_bound)),
  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
  **  ((( &( "c_x" ) )) # Int  |-> c_x)
  **  ((( &( "c_y" ) )) # Int  |-> c_y)
|--
  “ (((b_y - a_y ) * (c_x - a_x ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((b_y - a_y ) * (c_x - a_x ) )) ”
).

Definition cross_prod_safety_wit_2_split_goal_1 :=
forall (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (c_x: Z) (c_y: Z)  (PreH1 : ((-point_bound) <= a_x)) (PreH2 : (a_x <= point_bound)) (PreH3 : ((-point_bound) <= a_y)) (PreH4 : (a_y <= point_bound)) (PreH5 : ((-point_bound) <= b_x)) (PreH6 : (b_x <= point_bound)) (PreH7 : ((-point_bound) <= b_y)) (PreH8 : (b_y <= point_bound)) (PreH9 : ((-point_bound) <= c_x)) (PreH10 : (c_x <= point_bound)) (PreH11 : ((-point_bound) <= c_y)) (PreH12 : (c_y <= point_bound)),
  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
  **  ((( &( "c_x" ) )) # Int  |-> c_x)
  **  ((( &( "c_y" ) )) # Int  |-> c_y)
|--
  “ (((b_y - a_y ) * (c_x - a_x ) ) <= INT_MAX) ”
.

Definition cross_prod_safety_wit_2_split_goal_2 :=
forall (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (c_x: Z) (c_y: Z)  (PreH1 : ((-point_bound) <= a_x)) (PreH2 : (a_x <= point_bound)) (PreH3 : ((-point_bound) <= a_y)) (PreH4 : (a_y <= point_bound)) (PreH5 : ((-point_bound) <= b_x)) (PreH6 : (b_x <= point_bound)) (PreH7 : ((-point_bound) <= b_y)) (PreH8 : (b_y <= point_bound)) (PreH9 : ((-point_bound) <= c_x)) (PreH10 : (c_x <= point_bound)) (PreH11 : ((-point_bound) <= c_y)) (PreH12 : (c_y <= point_bound)),
  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
  **  ((( &( "c_x" ) )) # Int  |-> c_x)
  **  ((( &( "c_y" ) )) # Int  |-> c_y)
|--
  “ ((INT_MIN) <= ((b_y - a_y ) * (c_x - a_x ) )) ”
.

Definition cross_prod_safety_wit_3 :=
(
forall (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (c_x: Z) (c_y: Z)  (PreH1 : ((-point_bound) <= a_x)) (PreH2 : (a_x <= point_bound)) (PreH3 : ((-point_bound) <= a_y)) (PreH4 : (a_y <= point_bound)) (PreH5 : ((-point_bound) <= b_x)) (PreH6 : (b_x <= point_bound)) (PreH7 : ((-point_bound) <= b_y)) (PreH8 : (b_y <= point_bound)) (PreH9 : ((-point_bound) <= c_x)) (PreH10 : (c_x <= point_bound)) (PreH11 : ((-point_bound) <= c_y)) (PreH12 : (c_y <= point_bound)),
  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
  **  ((( &( "c_x" ) )) # Int  |-> c_x)
  **  ((( &( "c_y" ) )) # Int  |-> c_y)
|--
  “ ((c_x - a_x ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (c_x - a_x )) ”
) \/
(
forall (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (c_x: Z) (c_y: Z)  (PreH1 : ((-point_bound) <= a_x)) (PreH2 : (a_x <= point_bound)) (PreH3 : ((-point_bound) <= a_y)) (PreH4 : (a_y <= point_bound)) (PreH5 : ((-point_bound) <= b_x)) (PreH6 : (b_x <= point_bound)) (PreH7 : ((-point_bound) <= b_y)) (PreH8 : (b_y <= point_bound)) (PreH9 : ((-point_bound) <= c_x)) (PreH10 : (c_x <= point_bound)) (PreH11 : ((-point_bound) <= c_y)) (PreH12 : (c_y <= point_bound)),
  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
  **  ((( &( "c_x" ) )) # Int  |-> c_x)
  **  ((( &( "c_y" ) )) # Int  |-> c_y)
|--
  “ ((c_x - a_x ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (c_x - a_x )) ”
).

Definition cross_prod_safety_wit_3_split_goal_1 :=
forall (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (c_x: Z) (c_y: Z)  (PreH1 : ((-point_bound) <= a_x)) (PreH2 : (a_x <= point_bound)) (PreH3 : ((-point_bound) <= a_y)) (PreH4 : (a_y <= point_bound)) (PreH5 : ((-point_bound) <= b_x)) (PreH6 : (b_x <= point_bound)) (PreH7 : ((-point_bound) <= b_y)) (PreH8 : (b_y <= point_bound)) (PreH9 : ((-point_bound) <= c_x)) (PreH10 : (c_x <= point_bound)) (PreH11 : ((-point_bound) <= c_y)) (PreH12 : (c_y <= point_bound)),
  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
  **  ((( &( "c_x" ) )) # Int  |-> c_x)
  **  ((( &( "c_y" ) )) # Int  |-> c_y)
|--
  “ ((c_x - a_x ) <= INT_MAX) ”
.

Definition cross_prod_safety_wit_3_split_goal_2 :=
forall (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (c_x: Z) (c_y: Z)  (PreH1 : ((-point_bound) <= a_x)) (PreH2 : (a_x <= point_bound)) (PreH3 : ((-point_bound) <= a_y)) (PreH4 : (a_y <= point_bound)) (PreH5 : ((-point_bound) <= b_x)) (PreH6 : (b_x <= point_bound)) (PreH7 : ((-point_bound) <= b_y)) (PreH8 : (b_y <= point_bound)) (PreH9 : ((-point_bound) <= c_x)) (PreH10 : (c_x <= point_bound)) (PreH11 : ((-point_bound) <= c_y)) (PreH12 : (c_y <= point_bound)),
  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
  **  ((( &( "c_x" ) )) # Int  |-> c_x)
  **  ((( &( "c_y" ) )) # Int  |-> c_y)
|--
  “ ((INT_MIN) <= (c_x - a_x )) ”
.

Definition cross_prod_safety_wit_4 :=
(
forall (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (c_x: Z) (c_y: Z)  (PreH1 : ((-point_bound) <= a_x)) (PreH2 : (a_x <= point_bound)) (PreH3 : ((-point_bound) <= a_y)) (PreH4 : (a_y <= point_bound)) (PreH5 : ((-point_bound) <= b_x)) (PreH6 : (b_x <= point_bound)) (PreH7 : ((-point_bound) <= b_y)) (PreH8 : (b_y <= point_bound)) (PreH9 : ((-point_bound) <= c_x)) (PreH10 : (c_x <= point_bound)) (PreH11 : ((-point_bound) <= c_y)) (PreH12 : (c_y <= point_bound)),
  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
  **  ((( &( "c_x" ) )) # Int  |-> c_x)
  **  ((( &( "c_y" ) )) # Int  |-> c_y)
|--
  “ ((b_y - a_y ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (b_y - a_y )) ”
) \/
(
forall (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (c_x: Z) (c_y: Z)  (PreH1 : ((-point_bound) <= a_x)) (PreH2 : (a_x <= point_bound)) (PreH3 : ((-point_bound) <= a_y)) (PreH4 : (a_y <= point_bound)) (PreH5 : ((-point_bound) <= b_x)) (PreH6 : (b_x <= point_bound)) (PreH7 : ((-point_bound) <= b_y)) (PreH8 : (b_y <= point_bound)) (PreH9 : ((-point_bound) <= c_x)) (PreH10 : (c_x <= point_bound)) (PreH11 : ((-point_bound) <= c_y)) (PreH12 : (c_y <= point_bound)),
  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
  **  ((( &( "c_x" ) )) # Int  |-> c_x)
  **  ((( &( "c_y" ) )) # Int  |-> c_y)
|--
  “ ((b_y - a_y ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (b_y - a_y )) ”
).

Definition cross_prod_safety_wit_4_split_goal_1 :=
forall (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (c_x: Z) (c_y: Z)  (PreH1 : ((-point_bound) <= a_x)) (PreH2 : (a_x <= point_bound)) (PreH3 : ((-point_bound) <= a_y)) (PreH4 : (a_y <= point_bound)) (PreH5 : ((-point_bound) <= b_x)) (PreH6 : (b_x <= point_bound)) (PreH7 : ((-point_bound) <= b_y)) (PreH8 : (b_y <= point_bound)) (PreH9 : ((-point_bound) <= c_x)) (PreH10 : (c_x <= point_bound)) (PreH11 : ((-point_bound) <= c_y)) (PreH12 : (c_y <= point_bound)),
  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
  **  ((( &( "c_x" ) )) # Int  |-> c_x)
  **  ((( &( "c_y" ) )) # Int  |-> c_y)
|--
  “ ((b_y - a_y ) <= INT_MAX) ”
.

Definition cross_prod_safety_wit_4_split_goal_2 :=
forall (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (c_x: Z) (c_y: Z)  (PreH1 : ((-point_bound) <= a_x)) (PreH2 : (a_x <= point_bound)) (PreH3 : ((-point_bound) <= a_y)) (PreH4 : (a_y <= point_bound)) (PreH5 : ((-point_bound) <= b_x)) (PreH6 : (b_x <= point_bound)) (PreH7 : ((-point_bound) <= b_y)) (PreH8 : (b_y <= point_bound)) (PreH9 : ((-point_bound) <= c_x)) (PreH10 : (c_x <= point_bound)) (PreH11 : ((-point_bound) <= c_y)) (PreH12 : (c_y <= point_bound)),
  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
  **  ((( &( "c_x" ) )) # Int  |-> c_x)
  **  ((( &( "c_y" ) )) # Int  |-> c_y)
|--
  “ ((INT_MIN) <= (b_y - a_y )) ”
.

Definition cross_prod_safety_wit_5 :=
(
forall (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (c_x: Z) (c_y: Z)  (PreH1 : ((-point_bound) <= a_x)) (PreH2 : (a_x <= point_bound)) (PreH3 : ((-point_bound) <= a_y)) (PreH4 : (a_y <= point_bound)) (PreH5 : ((-point_bound) <= b_x)) (PreH6 : (b_x <= point_bound)) (PreH7 : ((-point_bound) <= b_y)) (PreH8 : (b_y <= point_bound)) (PreH9 : ((-point_bound) <= c_x)) (PreH10 : (c_x <= point_bound)) (PreH11 : ((-point_bound) <= c_y)) (PreH12 : (c_y <= point_bound)),
  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
  **  ((( &( "c_x" ) )) # Int  |-> c_x)
  **  ((( &( "c_y" ) )) # Int  |-> c_y)
|--
  “ (((b_x - a_x ) * (c_y - a_y ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((b_x - a_x ) * (c_y - a_y ) )) ”
) \/
(
forall (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (c_x: Z) (c_y: Z)  (PreH1 : ((-point_bound) <= a_x)) (PreH2 : (a_x <= point_bound)) (PreH3 : ((-point_bound) <= a_y)) (PreH4 : (a_y <= point_bound)) (PreH5 : ((-point_bound) <= b_x)) (PreH6 : (b_x <= point_bound)) (PreH7 : ((-point_bound) <= b_y)) (PreH8 : (b_y <= point_bound)) (PreH9 : ((-point_bound) <= c_x)) (PreH10 : (c_x <= point_bound)) (PreH11 : ((-point_bound) <= c_y)) (PreH12 : (c_y <= point_bound)),
  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
  **  ((( &( "c_x" ) )) # Int  |-> c_x)
  **  ((( &( "c_y" ) )) # Int  |-> c_y)
|--
  “ (((b_x - a_x ) * (c_y - a_y ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((b_x - a_x ) * (c_y - a_y ) )) ”
).

Definition cross_prod_safety_wit_5_split_goal_1 :=
forall (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (c_x: Z) (c_y: Z)  (PreH1 : ((-point_bound) <= a_x)) (PreH2 : (a_x <= point_bound)) (PreH3 : ((-point_bound) <= a_y)) (PreH4 : (a_y <= point_bound)) (PreH5 : ((-point_bound) <= b_x)) (PreH6 : (b_x <= point_bound)) (PreH7 : ((-point_bound) <= b_y)) (PreH8 : (b_y <= point_bound)) (PreH9 : ((-point_bound) <= c_x)) (PreH10 : (c_x <= point_bound)) (PreH11 : ((-point_bound) <= c_y)) (PreH12 : (c_y <= point_bound)),
  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
  **  ((( &( "c_x" ) )) # Int  |-> c_x)
  **  ((( &( "c_y" ) )) # Int  |-> c_y)
|--
  “ (((b_x - a_x ) * (c_y - a_y ) ) <= INT_MAX) ”
.

Definition cross_prod_safety_wit_5_split_goal_2 :=
forall (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (c_x: Z) (c_y: Z)  (PreH1 : ((-point_bound) <= a_x)) (PreH2 : (a_x <= point_bound)) (PreH3 : ((-point_bound) <= a_y)) (PreH4 : (a_y <= point_bound)) (PreH5 : ((-point_bound) <= b_x)) (PreH6 : (b_x <= point_bound)) (PreH7 : ((-point_bound) <= b_y)) (PreH8 : (b_y <= point_bound)) (PreH9 : ((-point_bound) <= c_x)) (PreH10 : (c_x <= point_bound)) (PreH11 : ((-point_bound) <= c_y)) (PreH12 : (c_y <= point_bound)),
  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
  **  ((( &( "c_x" ) )) # Int  |-> c_x)
  **  ((( &( "c_y" ) )) # Int  |-> c_y)
|--
  “ ((INT_MIN) <= ((b_x - a_x ) * (c_y - a_y ) )) ”
.

Definition cross_prod_safety_wit_6 :=
(
forall (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (c_x: Z) (c_y: Z)  (PreH1 : ((-point_bound) <= a_x)) (PreH2 : (a_x <= point_bound)) (PreH3 : ((-point_bound) <= a_y)) (PreH4 : (a_y <= point_bound)) (PreH5 : ((-point_bound) <= b_x)) (PreH6 : (b_x <= point_bound)) (PreH7 : ((-point_bound) <= b_y)) (PreH8 : (b_y <= point_bound)) (PreH9 : ((-point_bound) <= c_x)) (PreH10 : (c_x <= point_bound)) (PreH11 : ((-point_bound) <= c_y)) (PreH12 : (c_y <= point_bound)),
  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
  **  ((( &( "c_x" ) )) # Int  |-> c_x)
  **  ((( &( "c_y" ) )) # Int  |-> c_y)
|--
  “ ((c_y - a_y ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (c_y - a_y )) ”
) \/
(
forall (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (c_x: Z) (c_y: Z)  (PreH1 : ((-point_bound) <= a_x)) (PreH2 : (a_x <= point_bound)) (PreH3 : ((-point_bound) <= a_y)) (PreH4 : (a_y <= point_bound)) (PreH5 : ((-point_bound) <= b_x)) (PreH6 : (b_x <= point_bound)) (PreH7 : ((-point_bound) <= b_y)) (PreH8 : (b_y <= point_bound)) (PreH9 : ((-point_bound) <= c_x)) (PreH10 : (c_x <= point_bound)) (PreH11 : ((-point_bound) <= c_y)) (PreH12 : (c_y <= point_bound)),
  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
  **  ((( &( "c_x" ) )) # Int  |-> c_x)
  **  ((( &( "c_y" ) )) # Int  |-> c_y)
|--
  “ ((c_y - a_y ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (c_y - a_y )) ”
).

Definition cross_prod_safety_wit_6_split_goal_1 :=
forall (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (c_x: Z) (c_y: Z)  (PreH1 : ((-point_bound) <= a_x)) (PreH2 : (a_x <= point_bound)) (PreH3 : ((-point_bound) <= a_y)) (PreH4 : (a_y <= point_bound)) (PreH5 : ((-point_bound) <= b_x)) (PreH6 : (b_x <= point_bound)) (PreH7 : ((-point_bound) <= b_y)) (PreH8 : (b_y <= point_bound)) (PreH9 : ((-point_bound) <= c_x)) (PreH10 : (c_x <= point_bound)) (PreH11 : ((-point_bound) <= c_y)) (PreH12 : (c_y <= point_bound)),
  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
  **  ((( &( "c_x" ) )) # Int  |-> c_x)
  **  ((( &( "c_y" ) )) # Int  |-> c_y)
|--
  “ ((c_y - a_y ) <= INT_MAX) ”
.

Definition cross_prod_safety_wit_6_split_goal_2 :=
forall (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (c_x: Z) (c_y: Z)  (PreH1 : ((-point_bound) <= a_x)) (PreH2 : (a_x <= point_bound)) (PreH3 : ((-point_bound) <= a_y)) (PreH4 : (a_y <= point_bound)) (PreH5 : ((-point_bound) <= b_x)) (PreH6 : (b_x <= point_bound)) (PreH7 : ((-point_bound) <= b_y)) (PreH8 : (b_y <= point_bound)) (PreH9 : ((-point_bound) <= c_x)) (PreH10 : (c_x <= point_bound)) (PreH11 : ((-point_bound) <= c_y)) (PreH12 : (c_y <= point_bound)),
  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
  **  ((( &( "c_x" ) )) # Int  |-> c_x)
  **  ((( &( "c_y" ) )) # Int  |-> c_y)
|--
  “ ((INT_MIN) <= (c_y - a_y )) ”
.

Definition cross_prod_safety_wit_7 :=
(
forall (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (c_x: Z) (c_y: Z)  (PreH1 : ((-point_bound) <= a_x)) (PreH2 : (a_x <= point_bound)) (PreH3 : ((-point_bound) <= a_y)) (PreH4 : (a_y <= point_bound)) (PreH5 : ((-point_bound) <= b_x)) (PreH6 : (b_x <= point_bound)) (PreH7 : ((-point_bound) <= b_y)) (PreH8 : (b_y <= point_bound)) (PreH9 : ((-point_bound) <= c_x)) (PreH10 : (c_x <= point_bound)) (PreH11 : ((-point_bound) <= c_y)) (PreH12 : (c_y <= point_bound)),
  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
  **  ((( &( "c_x" ) )) # Int  |-> c_x)
  **  ((( &( "c_y" ) )) # Int  |-> c_y)
|--
  “ ((b_x - a_x ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (b_x - a_x )) ”
) \/
(
forall (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (c_x: Z) (c_y: Z)  (PreH1 : ((-point_bound) <= a_x)) (PreH2 : (a_x <= point_bound)) (PreH3 : ((-point_bound) <= a_y)) (PreH4 : (a_y <= point_bound)) (PreH5 : ((-point_bound) <= b_x)) (PreH6 : (b_x <= point_bound)) (PreH7 : ((-point_bound) <= b_y)) (PreH8 : (b_y <= point_bound)) (PreH9 : ((-point_bound) <= c_x)) (PreH10 : (c_x <= point_bound)) (PreH11 : ((-point_bound) <= c_y)) (PreH12 : (c_y <= point_bound)),
  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
  **  ((( &( "c_x" ) )) # Int  |-> c_x)
  **  ((( &( "c_y" ) )) # Int  |-> c_y)
|--
  “ ((b_x - a_x ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (b_x - a_x )) ”
).

Definition cross_prod_safety_wit_7_split_goal_1 :=
forall (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (c_x: Z) (c_y: Z)  (PreH1 : ((-point_bound) <= a_x)) (PreH2 : (a_x <= point_bound)) (PreH3 : ((-point_bound) <= a_y)) (PreH4 : (a_y <= point_bound)) (PreH5 : ((-point_bound) <= b_x)) (PreH6 : (b_x <= point_bound)) (PreH7 : ((-point_bound) <= b_y)) (PreH8 : (b_y <= point_bound)) (PreH9 : ((-point_bound) <= c_x)) (PreH10 : (c_x <= point_bound)) (PreH11 : ((-point_bound) <= c_y)) (PreH12 : (c_y <= point_bound)),
  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
  **  ((( &( "c_x" ) )) # Int  |-> c_x)
  **  ((( &( "c_y" ) )) # Int  |-> c_y)
|--
  “ ((b_x - a_x ) <= INT_MAX) ”
.

Definition cross_prod_safety_wit_7_split_goal_2 :=
forall (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (c_x: Z) (c_y: Z)  (PreH1 : ((-point_bound) <= a_x)) (PreH2 : (a_x <= point_bound)) (PreH3 : ((-point_bound) <= a_y)) (PreH4 : (a_y <= point_bound)) (PreH5 : ((-point_bound) <= b_x)) (PreH6 : (b_x <= point_bound)) (PreH7 : ((-point_bound) <= b_y)) (PreH8 : (b_y <= point_bound)) (PreH9 : ((-point_bound) <= c_x)) (PreH10 : (c_x <= point_bound)) (PreH11 : ((-point_bound) <= c_y)) (PreH12 : (c_y <= point_bound)),
  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
  **  ((( &( "c_x" ) )) # Int  |-> c_x)
  **  ((( &( "c_y" ) )) # Int  |-> c_y)
|--
  “ ((INT_MIN) <= (b_x - a_x )) ”
.

Definition cross_prod_entail_wit_1 :=
forall (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (c_x: Z) (c_y: Z)  (PreH1 : ((-point_bound) <= a_x)) (PreH2 : (a_x <= point_bound)) (PreH3 : ((-point_bound) <= a_y)) (PreH4 : (a_y <= point_bound)) (PreH5 : ((-point_bound) <= b_x)) (PreH6 : (b_x <= point_bound)) (PreH7 : ((-point_bound) <= b_y)) (PreH8 : (b_y <= point_bound)) (PreH9 : ((-point_bound) <= c_x)) (PreH10 : (c_x <= point_bound)) (PreH11 : ((-point_bound) <= c_y)) (PreH12 : (c_y <= point_bound)),
  TT && emp 
|--
  “ ((-point_bound) <= a_x) ”
  &&  “ (a_x <= point_bound) ”
  &&  “ ((-point_bound) <= a_y) ”
  &&  “ (a_y <= point_bound) ”
  &&  “ ((-point_bound) <= b_x) ”
  &&  “ (b_x <= point_bound) ”
  &&  “ ((-point_bound) <= b_y) ”
  &&  “ (b_y <= point_bound) ”
  &&  “ ((-point_bound) <= c_x) ”
  &&  “ (c_x <= point_bound) ”
  &&  “ ((-point_bound) <= c_y) ”
  &&  “ (c_y <= point_bound) ”
  &&  emp
.

Definition cross_prod_return_wit_1 :=
(
forall (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (c_x: Z) (c_y: Z)  (PreH1 : ((-point_bound) <= a_x)) (PreH2 : (a_x <= point_bound)) (PreH3 : ((-point_bound) <= a_y)) (PreH4 : (a_y <= point_bound)) (PreH5 : ((-point_bound) <= b_x)) (PreH6 : (b_x <= point_bound)) (PreH7 : ((-point_bound) <= b_y)) (PreH8 : (b_y <= point_bound)) (PreH9 : ((-point_bound) <= c_x)) (PreH10 : (c_x <= point_bound)) (PreH11 : ((-point_bound) <= c_y)) (PreH12 : (c_y <= point_bound)),
  TT && emp 
|--
  “ ((((b_x - a_x ) * (c_y - a_y ) ) - ((b_y - a_y ) * (c_x - a_x ) ) ) = (point_cross_by_value (a_x) (a_y) (b_x) (b_y) (c_x) (c_y))) ”
  &&  emp
) \/
(
forall (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (c_x: Z) (c_y: Z)  (PreH1 : ((-point_bound) <= a_x)) (PreH2 : (a_x <= point_bound)) (PreH3 : ((-point_bound) <= a_y)) (PreH4 : (a_y <= point_bound)) (PreH5 : ((-point_bound) <= b_x)) (PreH6 : (b_x <= point_bound)) (PreH7 : ((-point_bound) <= b_y)) (PreH8 : (b_y <= point_bound)) (PreH9 : ((-point_bound) <= c_x)) (PreH10 : (c_x <= point_bound)) (PreH11 : ((-point_bound) <= c_y)) (PreH12 : (c_y <= point_bound)),
  TT && emp 
|--
  “ ((((b_x - a_x ) * (c_y - a_y ) ) - ((b_y - a_y ) * (c_x - a_x ) ) ) = (point_cross_by_value (a_x) (a_y) (b_x) (b_y) (c_x) (c_y))) ”
  &&  emp
).

Definition cross_prod_return_wit_1_split_goal_1 :=
forall (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (c_x: Z) (c_y: Z)  (PreH1 : ((-point_bound) <= a_x)) (PreH2 : (a_x <= point_bound)) (PreH3 : ((-point_bound) <= a_y)) (PreH4 : (a_y <= point_bound)) (PreH5 : ((-point_bound) <= b_x)) (PreH6 : (b_x <= point_bound)) (PreH7 : ((-point_bound) <= b_y)) (PreH8 : (b_y <= point_bound)) (PreH9 : ((-point_bound) <= c_x)) (PreH10 : (c_x <= point_bound)) (PreH11 : ((-point_bound) <= c_y)) (PreH12 : (c_y <= point_bound)),
  ((((b_x - a_x ) * (c_y - a_y ) ) - ((b_y - a_y ) * (c_x - a_x ) ) ) = (point_cross_by_value (a_x) (a_y) (b_x) (b_y) (c_x) (c_y)))
.

(*----- Function dot_prod -----*)

Definition dot_prod_safety_wit_1 :=
(
forall (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (c_x: Z) (c_y: Z)  (PreH1 : ((-point_bound) <= a_x)) (PreH2 : (a_x <= point_bound)) (PreH3 : ((-point_bound) <= a_y)) (PreH4 : (a_y <= point_bound)) (PreH5 : ((-point_bound) <= b_x)) (PreH6 : (b_x <= point_bound)) (PreH7 : ((-point_bound) <= b_y)) (PreH8 : (b_y <= point_bound)) (PreH9 : ((-point_bound) <= c_x)) (PreH10 : (c_x <= point_bound)) (PreH11 : ((-point_bound) <= c_y)) (PreH12 : (c_y <= point_bound)),
  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
  **  ((( &( "c_x" ) )) # Int  |-> c_x)
  **  ((( &( "c_y" ) )) # Int  |-> c_y)
|--
  “ ((((b_x - a_x ) * (c_x - a_x ) ) + ((b_y - a_y ) * (c_y - a_y ) ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((b_x - a_x ) * (c_x - a_x ) ) + ((b_y - a_y ) * (c_y - a_y ) ) )) ”
) \/
(
forall (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (c_x: Z) (c_y: Z)  (PreH1 : ((-point_bound) <= a_x)) (PreH2 : (a_x <= point_bound)) (PreH3 : ((-point_bound) <= a_y)) (PreH4 : (a_y <= point_bound)) (PreH5 : ((-point_bound) <= b_x)) (PreH6 : (b_x <= point_bound)) (PreH7 : ((-point_bound) <= b_y)) (PreH8 : (b_y <= point_bound)) (PreH9 : ((-point_bound) <= c_x)) (PreH10 : (c_x <= point_bound)) (PreH11 : ((-point_bound) <= c_y)) (PreH12 : (c_y <= point_bound)),
  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
  **  ((( &( "c_x" ) )) # Int  |-> c_x)
  **  ((( &( "c_y" ) )) # Int  |-> c_y)
|--
  “ ((((b_x - a_x ) * (c_x - a_x ) ) + ((b_y - a_y ) * (c_y - a_y ) ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((b_x - a_x ) * (c_x - a_x ) ) + ((b_y - a_y ) * (c_y - a_y ) ) )) ”
).

Definition dot_prod_safety_wit_1_split_goal_1 :=
forall (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (c_x: Z) (c_y: Z)  (PreH1 : ((-point_bound) <= a_x)) (PreH2 : (a_x <= point_bound)) (PreH3 : ((-point_bound) <= a_y)) (PreH4 : (a_y <= point_bound)) (PreH5 : ((-point_bound) <= b_x)) (PreH6 : (b_x <= point_bound)) (PreH7 : ((-point_bound) <= b_y)) (PreH8 : (b_y <= point_bound)) (PreH9 : ((-point_bound) <= c_x)) (PreH10 : (c_x <= point_bound)) (PreH11 : ((-point_bound) <= c_y)) (PreH12 : (c_y <= point_bound)),
  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
  **  ((( &( "c_x" ) )) # Int  |-> c_x)
  **  ((( &( "c_y" ) )) # Int  |-> c_y)
|--
  “ ((((b_x - a_x ) * (c_x - a_x ) ) + ((b_y - a_y ) * (c_y - a_y ) ) ) <= INT_MAX) ”
.

Definition dot_prod_safety_wit_1_split_goal_2 :=
forall (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (c_x: Z) (c_y: Z)  (PreH1 : ((-point_bound) <= a_x)) (PreH2 : (a_x <= point_bound)) (PreH3 : ((-point_bound) <= a_y)) (PreH4 : (a_y <= point_bound)) (PreH5 : ((-point_bound) <= b_x)) (PreH6 : (b_x <= point_bound)) (PreH7 : ((-point_bound) <= b_y)) (PreH8 : (b_y <= point_bound)) (PreH9 : ((-point_bound) <= c_x)) (PreH10 : (c_x <= point_bound)) (PreH11 : ((-point_bound) <= c_y)) (PreH12 : (c_y <= point_bound)),
  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
  **  ((( &( "c_x" ) )) # Int  |-> c_x)
  **  ((( &( "c_y" ) )) # Int  |-> c_y)
|--
  “ ((INT_MIN) <= (((b_x - a_x ) * (c_x - a_x ) ) + ((b_y - a_y ) * (c_y - a_y ) ) )) ”
.

Definition dot_prod_safety_wit_2 :=
(
forall (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (c_x: Z) (c_y: Z)  (PreH1 : ((-point_bound) <= a_x)) (PreH2 : (a_x <= point_bound)) (PreH3 : ((-point_bound) <= a_y)) (PreH4 : (a_y <= point_bound)) (PreH5 : ((-point_bound) <= b_x)) (PreH6 : (b_x <= point_bound)) (PreH7 : ((-point_bound) <= b_y)) (PreH8 : (b_y <= point_bound)) (PreH9 : ((-point_bound) <= c_x)) (PreH10 : (c_x <= point_bound)) (PreH11 : ((-point_bound) <= c_y)) (PreH12 : (c_y <= point_bound)),
  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
  **  ((( &( "c_x" ) )) # Int  |-> c_x)
  **  ((( &( "c_y" ) )) # Int  |-> c_y)
|--
  “ (((b_y - a_y ) * (c_y - a_y ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((b_y - a_y ) * (c_y - a_y ) )) ”
) \/
(
forall (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (c_x: Z) (c_y: Z)  (PreH1 : ((-point_bound) <= a_x)) (PreH2 : (a_x <= point_bound)) (PreH3 : ((-point_bound) <= a_y)) (PreH4 : (a_y <= point_bound)) (PreH5 : ((-point_bound) <= b_x)) (PreH6 : (b_x <= point_bound)) (PreH7 : ((-point_bound) <= b_y)) (PreH8 : (b_y <= point_bound)) (PreH9 : ((-point_bound) <= c_x)) (PreH10 : (c_x <= point_bound)) (PreH11 : ((-point_bound) <= c_y)) (PreH12 : (c_y <= point_bound)),
  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
  **  ((( &( "c_x" ) )) # Int  |-> c_x)
  **  ((( &( "c_y" ) )) # Int  |-> c_y)
|--
  “ (((b_y - a_y ) * (c_y - a_y ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((b_y - a_y ) * (c_y - a_y ) )) ”
).

Definition dot_prod_safety_wit_2_split_goal_1 :=
forall (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (c_x: Z) (c_y: Z)  (PreH1 : ((-point_bound) <= a_x)) (PreH2 : (a_x <= point_bound)) (PreH3 : ((-point_bound) <= a_y)) (PreH4 : (a_y <= point_bound)) (PreH5 : ((-point_bound) <= b_x)) (PreH6 : (b_x <= point_bound)) (PreH7 : ((-point_bound) <= b_y)) (PreH8 : (b_y <= point_bound)) (PreH9 : ((-point_bound) <= c_x)) (PreH10 : (c_x <= point_bound)) (PreH11 : ((-point_bound) <= c_y)) (PreH12 : (c_y <= point_bound)),
  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
  **  ((( &( "c_x" ) )) # Int  |-> c_x)
  **  ((( &( "c_y" ) )) # Int  |-> c_y)
|--
  “ (((b_y - a_y ) * (c_y - a_y ) ) <= INT_MAX) ”
.

Definition dot_prod_safety_wit_2_split_goal_2 :=
forall (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (c_x: Z) (c_y: Z)  (PreH1 : ((-point_bound) <= a_x)) (PreH2 : (a_x <= point_bound)) (PreH3 : ((-point_bound) <= a_y)) (PreH4 : (a_y <= point_bound)) (PreH5 : ((-point_bound) <= b_x)) (PreH6 : (b_x <= point_bound)) (PreH7 : ((-point_bound) <= b_y)) (PreH8 : (b_y <= point_bound)) (PreH9 : ((-point_bound) <= c_x)) (PreH10 : (c_x <= point_bound)) (PreH11 : ((-point_bound) <= c_y)) (PreH12 : (c_y <= point_bound)),
  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
  **  ((( &( "c_x" ) )) # Int  |-> c_x)
  **  ((( &( "c_y" ) )) # Int  |-> c_y)
|--
  “ ((INT_MIN) <= ((b_y - a_y ) * (c_y - a_y ) )) ”
.

Definition dot_prod_safety_wit_3 :=
(
forall (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (c_x: Z) (c_y: Z)  (PreH1 : ((-point_bound) <= a_x)) (PreH2 : (a_x <= point_bound)) (PreH3 : ((-point_bound) <= a_y)) (PreH4 : (a_y <= point_bound)) (PreH5 : ((-point_bound) <= b_x)) (PreH6 : (b_x <= point_bound)) (PreH7 : ((-point_bound) <= b_y)) (PreH8 : (b_y <= point_bound)) (PreH9 : ((-point_bound) <= c_x)) (PreH10 : (c_x <= point_bound)) (PreH11 : ((-point_bound) <= c_y)) (PreH12 : (c_y <= point_bound)),
  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
  **  ((( &( "c_x" ) )) # Int  |-> c_x)
  **  ((( &( "c_y" ) )) # Int  |-> c_y)
|--
  “ ((c_y - a_y ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (c_y - a_y )) ”
) \/
(
forall (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (c_x: Z) (c_y: Z)  (PreH1 : ((-point_bound) <= a_x)) (PreH2 : (a_x <= point_bound)) (PreH3 : ((-point_bound) <= a_y)) (PreH4 : (a_y <= point_bound)) (PreH5 : ((-point_bound) <= b_x)) (PreH6 : (b_x <= point_bound)) (PreH7 : ((-point_bound) <= b_y)) (PreH8 : (b_y <= point_bound)) (PreH9 : ((-point_bound) <= c_x)) (PreH10 : (c_x <= point_bound)) (PreH11 : ((-point_bound) <= c_y)) (PreH12 : (c_y <= point_bound)),
  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
  **  ((( &( "c_x" ) )) # Int  |-> c_x)
  **  ((( &( "c_y" ) )) # Int  |-> c_y)
|--
  “ ((c_y - a_y ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (c_y - a_y )) ”
).

Definition dot_prod_safety_wit_3_split_goal_1 :=
forall (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (c_x: Z) (c_y: Z)  (PreH1 : ((-point_bound) <= a_x)) (PreH2 : (a_x <= point_bound)) (PreH3 : ((-point_bound) <= a_y)) (PreH4 : (a_y <= point_bound)) (PreH5 : ((-point_bound) <= b_x)) (PreH6 : (b_x <= point_bound)) (PreH7 : ((-point_bound) <= b_y)) (PreH8 : (b_y <= point_bound)) (PreH9 : ((-point_bound) <= c_x)) (PreH10 : (c_x <= point_bound)) (PreH11 : ((-point_bound) <= c_y)) (PreH12 : (c_y <= point_bound)),
  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
  **  ((( &( "c_x" ) )) # Int  |-> c_x)
  **  ((( &( "c_y" ) )) # Int  |-> c_y)
|--
  “ ((c_y - a_y ) <= INT_MAX) ”
.

Definition dot_prod_safety_wit_3_split_goal_2 :=
forall (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (c_x: Z) (c_y: Z)  (PreH1 : ((-point_bound) <= a_x)) (PreH2 : (a_x <= point_bound)) (PreH3 : ((-point_bound) <= a_y)) (PreH4 : (a_y <= point_bound)) (PreH5 : ((-point_bound) <= b_x)) (PreH6 : (b_x <= point_bound)) (PreH7 : ((-point_bound) <= b_y)) (PreH8 : (b_y <= point_bound)) (PreH9 : ((-point_bound) <= c_x)) (PreH10 : (c_x <= point_bound)) (PreH11 : ((-point_bound) <= c_y)) (PreH12 : (c_y <= point_bound)),
  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
  **  ((( &( "c_x" ) )) # Int  |-> c_x)
  **  ((( &( "c_y" ) )) # Int  |-> c_y)
|--
  “ ((INT_MIN) <= (c_y - a_y )) ”
.

Definition dot_prod_safety_wit_4 :=
(
forall (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (c_x: Z) (c_y: Z)  (PreH1 : ((-point_bound) <= a_x)) (PreH2 : (a_x <= point_bound)) (PreH3 : ((-point_bound) <= a_y)) (PreH4 : (a_y <= point_bound)) (PreH5 : ((-point_bound) <= b_x)) (PreH6 : (b_x <= point_bound)) (PreH7 : ((-point_bound) <= b_y)) (PreH8 : (b_y <= point_bound)) (PreH9 : ((-point_bound) <= c_x)) (PreH10 : (c_x <= point_bound)) (PreH11 : ((-point_bound) <= c_y)) (PreH12 : (c_y <= point_bound)),
  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
  **  ((( &( "c_x" ) )) # Int  |-> c_x)
  **  ((( &( "c_y" ) )) # Int  |-> c_y)
|--
  “ ((b_y - a_y ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (b_y - a_y )) ”
) \/
(
forall (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (c_x: Z) (c_y: Z)  (PreH1 : ((-point_bound) <= a_x)) (PreH2 : (a_x <= point_bound)) (PreH3 : ((-point_bound) <= a_y)) (PreH4 : (a_y <= point_bound)) (PreH5 : ((-point_bound) <= b_x)) (PreH6 : (b_x <= point_bound)) (PreH7 : ((-point_bound) <= b_y)) (PreH8 : (b_y <= point_bound)) (PreH9 : ((-point_bound) <= c_x)) (PreH10 : (c_x <= point_bound)) (PreH11 : ((-point_bound) <= c_y)) (PreH12 : (c_y <= point_bound)),
  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
  **  ((( &( "c_x" ) )) # Int  |-> c_x)
  **  ((( &( "c_y" ) )) # Int  |-> c_y)
|--
  “ ((b_y - a_y ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (b_y - a_y )) ”
).

Definition dot_prod_safety_wit_4_split_goal_1 :=
forall (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (c_x: Z) (c_y: Z)  (PreH1 : ((-point_bound) <= a_x)) (PreH2 : (a_x <= point_bound)) (PreH3 : ((-point_bound) <= a_y)) (PreH4 : (a_y <= point_bound)) (PreH5 : ((-point_bound) <= b_x)) (PreH6 : (b_x <= point_bound)) (PreH7 : ((-point_bound) <= b_y)) (PreH8 : (b_y <= point_bound)) (PreH9 : ((-point_bound) <= c_x)) (PreH10 : (c_x <= point_bound)) (PreH11 : ((-point_bound) <= c_y)) (PreH12 : (c_y <= point_bound)),
  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
  **  ((( &( "c_x" ) )) # Int  |-> c_x)
  **  ((( &( "c_y" ) )) # Int  |-> c_y)
|--
  “ ((b_y - a_y ) <= INT_MAX) ”
.

Definition dot_prod_safety_wit_4_split_goal_2 :=
forall (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (c_x: Z) (c_y: Z)  (PreH1 : ((-point_bound) <= a_x)) (PreH2 : (a_x <= point_bound)) (PreH3 : ((-point_bound) <= a_y)) (PreH4 : (a_y <= point_bound)) (PreH5 : ((-point_bound) <= b_x)) (PreH6 : (b_x <= point_bound)) (PreH7 : ((-point_bound) <= b_y)) (PreH8 : (b_y <= point_bound)) (PreH9 : ((-point_bound) <= c_x)) (PreH10 : (c_x <= point_bound)) (PreH11 : ((-point_bound) <= c_y)) (PreH12 : (c_y <= point_bound)),
  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
  **  ((( &( "c_x" ) )) # Int  |-> c_x)
  **  ((( &( "c_y" ) )) # Int  |-> c_y)
|--
  “ ((INT_MIN) <= (b_y - a_y )) ”
.

Definition dot_prod_safety_wit_5 :=
(
forall (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (c_x: Z) (c_y: Z)  (PreH1 : ((-point_bound) <= a_x)) (PreH2 : (a_x <= point_bound)) (PreH3 : ((-point_bound) <= a_y)) (PreH4 : (a_y <= point_bound)) (PreH5 : ((-point_bound) <= b_x)) (PreH6 : (b_x <= point_bound)) (PreH7 : ((-point_bound) <= b_y)) (PreH8 : (b_y <= point_bound)) (PreH9 : ((-point_bound) <= c_x)) (PreH10 : (c_x <= point_bound)) (PreH11 : ((-point_bound) <= c_y)) (PreH12 : (c_y <= point_bound)),
  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
  **  ((( &( "c_x" ) )) # Int  |-> c_x)
  **  ((( &( "c_y" ) )) # Int  |-> c_y)
|--
  “ (((b_x - a_x ) * (c_x - a_x ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((b_x - a_x ) * (c_x - a_x ) )) ”
) \/
(
forall (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (c_x: Z) (c_y: Z)  (PreH1 : ((-point_bound) <= a_x)) (PreH2 : (a_x <= point_bound)) (PreH3 : ((-point_bound) <= a_y)) (PreH4 : (a_y <= point_bound)) (PreH5 : ((-point_bound) <= b_x)) (PreH6 : (b_x <= point_bound)) (PreH7 : ((-point_bound) <= b_y)) (PreH8 : (b_y <= point_bound)) (PreH9 : ((-point_bound) <= c_x)) (PreH10 : (c_x <= point_bound)) (PreH11 : ((-point_bound) <= c_y)) (PreH12 : (c_y <= point_bound)),
  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
  **  ((( &( "c_x" ) )) # Int  |-> c_x)
  **  ((( &( "c_y" ) )) # Int  |-> c_y)
|--
  “ (((b_x - a_x ) * (c_x - a_x ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((b_x - a_x ) * (c_x - a_x ) )) ”
).

Definition dot_prod_safety_wit_5_split_goal_1 :=
forall (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (c_x: Z) (c_y: Z)  (PreH1 : ((-point_bound) <= a_x)) (PreH2 : (a_x <= point_bound)) (PreH3 : ((-point_bound) <= a_y)) (PreH4 : (a_y <= point_bound)) (PreH5 : ((-point_bound) <= b_x)) (PreH6 : (b_x <= point_bound)) (PreH7 : ((-point_bound) <= b_y)) (PreH8 : (b_y <= point_bound)) (PreH9 : ((-point_bound) <= c_x)) (PreH10 : (c_x <= point_bound)) (PreH11 : ((-point_bound) <= c_y)) (PreH12 : (c_y <= point_bound)),
  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
  **  ((( &( "c_x" ) )) # Int  |-> c_x)
  **  ((( &( "c_y" ) )) # Int  |-> c_y)
|--
  “ (((b_x - a_x ) * (c_x - a_x ) ) <= INT_MAX) ”
.

Definition dot_prod_safety_wit_5_split_goal_2 :=
forall (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (c_x: Z) (c_y: Z)  (PreH1 : ((-point_bound) <= a_x)) (PreH2 : (a_x <= point_bound)) (PreH3 : ((-point_bound) <= a_y)) (PreH4 : (a_y <= point_bound)) (PreH5 : ((-point_bound) <= b_x)) (PreH6 : (b_x <= point_bound)) (PreH7 : ((-point_bound) <= b_y)) (PreH8 : (b_y <= point_bound)) (PreH9 : ((-point_bound) <= c_x)) (PreH10 : (c_x <= point_bound)) (PreH11 : ((-point_bound) <= c_y)) (PreH12 : (c_y <= point_bound)),
  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
  **  ((( &( "c_x" ) )) # Int  |-> c_x)
  **  ((( &( "c_y" ) )) # Int  |-> c_y)
|--
  “ ((INT_MIN) <= ((b_x - a_x ) * (c_x - a_x ) )) ”
.

Definition dot_prod_safety_wit_6 :=
(
forall (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (c_x: Z) (c_y: Z)  (PreH1 : ((-point_bound) <= a_x)) (PreH2 : (a_x <= point_bound)) (PreH3 : ((-point_bound) <= a_y)) (PreH4 : (a_y <= point_bound)) (PreH5 : ((-point_bound) <= b_x)) (PreH6 : (b_x <= point_bound)) (PreH7 : ((-point_bound) <= b_y)) (PreH8 : (b_y <= point_bound)) (PreH9 : ((-point_bound) <= c_x)) (PreH10 : (c_x <= point_bound)) (PreH11 : ((-point_bound) <= c_y)) (PreH12 : (c_y <= point_bound)),
  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
  **  ((( &( "c_x" ) )) # Int  |-> c_x)
  **  ((( &( "c_y" ) )) # Int  |-> c_y)
|--
  “ ((c_x - a_x ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (c_x - a_x )) ”
) \/
(
forall (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (c_x: Z) (c_y: Z)  (PreH1 : ((-point_bound) <= a_x)) (PreH2 : (a_x <= point_bound)) (PreH3 : ((-point_bound) <= a_y)) (PreH4 : (a_y <= point_bound)) (PreH5 : ((-point_bound) <= b_x)) (PreH6 : (b_x <= point_bound)) (PreH7 : ((-point_bound) <= b_y)) (PreH8 : (b_y <= point_bound)) (PreH9 : ((-point_bound) <= c_x)) (PreH10 : (c_x <= point_bound)) (PreH11 : ((-point_bound) <= c_y)) (PreH12 : (c_y <= point_bound)),
  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
  **  ((( &( "c_x" ) )) # Int  |-> c_x)
  **  ((( &( "c_y" ) )) # Int  |-> c_y)
|--
  “ ((c_x - a_x ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (c_x - a_x )) ”
).

Definition dot_prod_safety_wit_6_split_goal_1 :=
forall (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (c_x: Z) (c_y: Z)  (PreH1 : ((-point_bound) <= a_x)) (PreH2 : (a_x <= point_bound)) (PreH3 : ((-point_bound) <= a_y)) (PreH4 : (a_y <= point_bound)) (PreH5 : ((-point_bound) <= b_x)) (PreH6 : (b_x <= point_bound)) (PreH7 : ((-point_bound) <= b_y)) (PreH8 : (b_y <= point_bound)) (PreH9 : ((-point_bound) <= c_x)) (PreH10 : (c_x <= point_bound)) (PreH11 : ((-point_bound) <= c_y)) (PreH12 : (c_y <= point_bound)),
  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
  **  ((( &( "c_x" ) )) # Int  |-> c_x)
  **  ((( &( "c_y" ) )) # Int  |-> c_y)
|--
  “ ((c_x - a_x ) <= INT_MAX) ”
.

Definition dot_prod_safety_wit_6_split_goal_2 :=
forall (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (c_x: Z) (c_y: Z)  (PreH1 : ((-point_bound) <= a_x)) (PreH2 : (a_x <= point_bound)) (PreH3 : ((-point_bound) <= a_y)) (PreH4 : (a_y <= point_bound)) (PreH5 : ((-point_bound) <= b_x)) (PreH6 : (b_x <= point_bound)) (PreH7 : ((-point_bound) <= b_y)) (PreH8 : (b_y <= point_bound)) (PreH9 : ((-point_bound) <= c_x)) (PreH10 : (c_x <= point_bound)) (PreH11 : ((-point_bound) <= c_y)) (PreH12 : (c_y <= point_bound)),
  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
  **  ((( &( "c_x" ) )) # Int  |-> c_x)
  **  ((( &( "c_y" ) )) # Int  |-> c_y)
|--
  “ ((INT_MIN) <= (c_x - a_x )) ”
.

Definition dot_prod_safety_wit_7 :=
(
forall (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (c_x: Z) (c_y: Z)  (PreH1 : ((-point_bound) <= a_x)) (PreH2 : (a_x <= point_bound)) (PreH3 : ((-point_bound) <= a_y)) (PreH4 : (a_y <= point_bound)) (PreH5 : ((-point_bound) <= b_x)) (PreH6 : (b_x <= point_bound)) (PreH7 : ((-point_bound) <= b_y)) (PreH8 : (b_y <= point_bound)) (PreH9 : ((-point_bound) <= c_x)) (PreH10 : (c_x <= point_bound)) (PreH11 : ((-point_bound) <= c_y)) (PreH12 : (c_y <= point_bound)),
  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
  **  ((( &( "c_x" ) )) # Int  |-> c_x)
  **  ((( &( "c_y" ) )) # Int  |-> c_y)
|--
  “ ((b_x - a_x ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (b_x - a_x )) ”
) \/
(
forall (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (c_x: Z) (c_y: Z)  (PreH1 : ((-point_bound) <= a_x)) (PreH2 : (a_x <= point_bound)) (PreH3 : ((-point_bound) <= a_y)) (PreH4 : (a_y <= point_bound)) (PreH5 : ((-point_bound) <= b_x)) (PreH6 : (b_x <= point_bound)) (PreH7 : ((-point_bound) <= b_y)) (PreH8 : (b_y <= point_bound)) (PreH9 : ((-point_bound) <= c_x)) (PreH10 : (c_x <= point_bound)) (PreH11 : ((-point_bound) <= c_y)) (PreH12 : (c_y <= point_bound)),
  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
  **  ((( &( "c_x" ) )) # Int  |-> c_x)
  **  ((( &( "c_y" ) )) # Int  |-> c_y)
|--
  “ ((b_x - a_x ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (b_x - a_x )) ”
).

Definition dot_prod_safety_wit_7_split_goal_1 :=
forall (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (c_x: Z) (c_y: Z)  (PreH1 : ((-point_bound) <= a_x)) (PreH2 : (a_x <= point_bound)) (PreH3 : ((-point_bound) <= a_y)) (PreH4 : (a_y <= point_bound)) (PreH5 : ((-point_bound) <= b_x)) (PreH6 : (b_x <= point_bound)) (PreH7 : ((-point_bound) <= b_y)) (PreH8 : (b_y <= point_bound)) (PreH9 : ((-point_bound) <= c_x)) (PreH10 : (c_x <= point_bound)) (PreH11 : ((-point_bound) <= c_y)) (PreH12 : (c_y <= point_bound)),
  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
  **  ((( &( "c_x" ) )) # Int  |-> c_x)
  **  ((( &( "c_y" ) )) # Int  |-> c_y)
|--
  “ ((b_x - a_x ) <= INT_MAX) ”
.

Definition dot_prod_safety_wit_7_split_goal_2 :=
forall (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (c_x: Z) (c_y: Z)  (PreH1 : ((-point_bound) <= a_x)) (PreH2 : (a_x <= point_bound)) (PreH3 : ((-point_bound) <= a_y)) (PreH4 : (a_y <= point_bound)) (PreH5 : ((-point_bound) <= b_x)) (PreH6 : (b_x <= point_bound)) (PreH7 : ((-point_bound) <= b_y)) (PreH8 : (b_y <= point_bound)) (PreH9 : ((-point_bound) <= c_x)) (PreH10 : (c_x <= point_bound)) (PreH11 : ((-point_bound) <= c_y)) (PreH12 : (c_y <= point_bound)),
  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
  **  ((( &( "c_x" ) )) # Int  |-> c_x)
  **  ((( &( "c_y" ) )) # Int  |-> c_y)
|--
  “ ((INT_MIN) <= (b_x - a_x )) ”
.

Definition dot_prod_entail_wit_1 :=
forall (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (c_x: Z) (c_y: Z)  (PreH1 : ((-point_bound) <= a_x)) (PreH2 : (a_x <= point_bound)) (PreH3 : ((-point_bound) <= a_y)) (PreH4 : (a_y <= point_bound)) (PreH5 : ((-point_bound) <= b_x)) (PreH6 : (b_x <= point_bound)) (PreH7 : ((-point_bound) <= b_y)) (PreH8 : (b_y <= point_bound)) (PreH9 : ((-point_bound) <= c_x)) (PreH10 : (c_x <= point_bound)) (PreH11 : ((-point_bound) <= c_y)) (PreH12 : (c_y <= point_bound)),
  TT && emp 
|--
  “ ((-point_bound) <= a_x) ”
  &&  “ (a_x <= point_bound) ”
  &&  “ ((-point_bound) <= a_y) ”
  &&  “ (a_y <= point_bound) ”
  &&  “ ((-point_bound) <= b_x) ”
  &&  “ (b_x <= point_bound) ”
  &&  “ ((-point_bound) <= b_y) ”
  &&  “ (b_y <= point_bound) ”
  &&  “ ((-point_bound) <= c_x) ”
  &&  “ (c_x <= point_bound) ”
  &&  “ ((-point_bound) <= c_y) ”
  &&  “ (c_y <= point_bound) ”
  &&  emp
.

Definition dot_prod_return_wit_1 :=
(
forall (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (c_x: Z) (c_y: Z)  (PreH1 : ((-point_bound) <= a_x)) (PreH2 : (a_x <= point_bound)) (PreH3 : ((-point_bound) <= a_y)) (PreH4 : (a_y <= point_bound)) (PreH5 : ((-point_bound) <= b_x)) (PreH6 : (b_x <= point_bound)) (PreH7 : ((-point_bound) <= b_y)) (PreH8 : (b_y <= point_bound)) (PreH9 : ((-point_bound) <= c_x)) (PreH10 : (c_x <= point_bound)) (PreH11 : ((-point_bound) <= c_y)) (PreH12 : (c_y <= point_bound)),
  TT && emp 
|--
  “ ((((b_x - a_x ) * (c_x - a_x ) ) + ((b_y - a_y ) * (c_y - a_y ) ) ) = (point_dot_by_value (a_x) (a_y) (b_x) (b_y) (c_x) (c_y))) ”
  &&  emp
) \/
(
forall (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (c_x: Z) (c_y: Z)  (PreH1 : ((-point_bound) <= a_x)) (PreH2 : (a_x <= point_bound)) (PreH3 : ((-point_bound) <= a_y)) (PreH4 : (a_y <= point_bound)) (PreH5 : ((-point_bound) <= b_x)) (PreH6 : (b_x <= point_bound)) (PreH7 : ((-point_bound) <= b_y)) (PreH8 : (b_y <= point_bound)) (PreH9 : ((-point_bound) <= c_x)) (PreH10 : (c_x <= point_bound)) (PreH11 : ((-point_bound) <= c_y)) (PreH12 : (c_y <= point_bound)),
  TT && emp 
|--
  “ ((((b_x - a_x ) * (c_x - a_x ) ) + ((b_y - a_y ) * (c_y - a_y ) ) ) = (point_dot_by_value (a_x) (a_y) (b_x) (b_y) (c_x) (c_y))) ”
  &&  emp
).

Definition dot_prod_return_wit_1_split_goal_1 :=
forall (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (c_x: Z) (c_y: Z)  (PreH1 : ((-point_bound) <= a_x)) (PreH2 : (a_x <= point_bound)) (PreH3 : ((-point_bound) <= a_y)) (PreH4 : (a_y <= point_bound)) (PreH5 : ((-point_bound) <= b_x)) (PreH6 : (b_x <= point_bound)) (PreH7 : ((-point_bound) <= b_y)) (PreH8 : (b_y <= point_bound)) (PreH9 : ((-point_bound) <= c_x)) (PreH10 : (c_x <= point_bound)) (PreH11 : ((-point_bound) <= c_y)) (PreH12 : (c_y <= point_bound)),
  ((((b_x - a_x ) * (c_x - a_x ) ) + ((b_y - a_y ) * (c_y - a_y ) ) ) = (point_dot_by_value (a_x) (a_y) (b_x) (b_y) (c_x) (c_y)))
.

(*----- Function cmp_polar -----*)

Definition cmp_polar_safety_wit_1 :=
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (retval: Z)  (PreH1 : (retval = (point_cross_by_value (gp_x) (gp_y) (a_x) (a_y) (b_x) (b_y)))) (PreH2 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH3 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH4 : (point_in_bound (point_mk (b_x) (b_y)) )),
  ((( &( "cr" ) )) # Int  |-> retval)
  **  ((( &( "gp_x" ) )) # Int  |-> gp_x)
  **  ((( &( "gp_y" ) )) # Int  |-> gp_y)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition cmp_polar_safety_wit_2 :=
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (retval: Z)  (PreH1 : (retval > 0)) (PreH2 : (retval = (point_cross_by_value (gp_x) (gp_y) (a_x) (a_y) (b_x) (b_y)))) (PreH3 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH4 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH5 : (point_in_bound (point_mk (b_x) (b_y)) )),
  ((( &( "cr" ) )) # Int  |-> retval)
  **  ((( &( "gp_x" ) )) # Int  |-> gp_x)
  **  ((( &( "gp_y" ) )) # Int  |-> gp_y)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (1 <> (INT_MIN)) ”
.

Definition cmp_polar_safety_wit_3 :=
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (retval: Z)  (PreH1 : (retval > 0)) (PreH2 : (retval = (point_cross_by_value (gp_x) (gp_y) (a_x) (a_y) (b_x) (b_y)))) (PreH3 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH4 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH5 : (point_in_bound (point_mk (b_x) (b_y)) )),
  ((( &( "cr" ) )) # Int  |-> retval)
  **  ((( &( "gp_x" ) )) # Int  |-> gp_x)
  **  ((( &( "gp_y" ) )) # Int  |-> gp_y)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cmp_polar_safety_wit_4 :=
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (retval: Z)  (PreH1 : (retval <= 0)) (PreH2 : (retval = (point_cross_by_value (gp_x) (gp_y) (a_x) (a_y) (b_x) (b_y)))) (PreH3 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH4 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH5 : (point_in_bound (point_mk (b_x) (b_y)) )),
  ((( &( "cr" ) )) # Int  |-> retval)
  **  ((( &( "gp_x" ) )) # Int  |-> gp_x)
  **  ((( &( "gp_y" ) )) # Int  |-> gp_y)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition cmp_polar_safety_wit_5 :=
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (retval: Z)  (PreH1 : (retval < 0)) (PreH2 : (retval <= 0)) (PreH3 : (retval = (point_cross_by_value (gp_x) (gp_y) (a_x) (a_y) (b_x) (b_y)))) (PreH4 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH5 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH6 : (point_in_bound (point_mk (b_x) (b_y)) )),
  ((( &( "cr" ) )) # Int  |-> retval)
  **  ((( &( "gp_x" ) )) # Int  |-> gp_x)
  **  ((( &( "gp_y" ) )) # Int  |-> gp_y)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cmp_polar_safety_wit_6 :=
(
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (cr: Z)  (PreH1 : (cr = (point_cross ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y)))))) (PreH2 : (cr >= 0)) (PreH3 : (cr <= 0)) (PreH4 : (point_colinear (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )) (PreH5 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH6 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH7 : (point_in_bound (point_mk (b_x) (b_y)) )),
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "cr" ) )) # Int  |-> cr)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "gp_y" ) )) # Int  |-> gp_y)
  **  ((( &( "gp_x" ) )) # Int  |-> gp_x)
|--
  “ ((((b_x - a_x ) * (gp_x - a_x ) ) + ((b_y - a_y ) * (gp_y - a_y ) ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((b_x - a_x ) * (gp_x - a_x ) ) + ((b_y - a_y ) * (gp_y - a_y ) ) )) ”
) \/
(
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (cr: Z)  (PreH1 : (cr = (point_cross ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y)))))) (PreH2 : (cr >= 0)) (PreH3 : (cr <= 0)) (PreH4 : (point_colinear (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )) (PreH5 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH6 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH7 : (point_in_bound (point_mk (b_x) (b_y)) )),
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "cr" ) )) # Int  |-> cr)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "gp_y" ) )) # Int  |-> gp_y)
  **  ((( &( "gp_x" ) )) # Int  |-> gp_x)
|--
  “ ((((b_x - a_x ) * (gp_x - a_x ) ) + ((b_y - a_y ) * (gp_y - a_y ) ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((b_x - a_x ) * (gp_x - a_x ) ) + ((b_y - a_y ) * (gp_y - a_y ) ) )) ”
).

Definition cmp_polar_safety_wit_6_split_goal_1 :=
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (cr: Z)  (PreH1 : (cr = (point_cross ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y)))))) (PreH2 : (cr >= 0)) (PreH3 : (cr <= 0)) (PreH4 : (point_colinear (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )) (PreH5 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH6 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH7 : (point_in_bound (point_mk (b_x) (b_y)) )),
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "cr" ) )) # Int  |-> cr)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "gp_y" ) )) # Int  |-> gp_y)
  **  ((( &( "gp_x" ) )) # Int  |-> gp_x)
|--
  “ ((((b_x - a_x ) * (gp_x - a_x ) ) + ((b_y - a_y ) * (gp_y - a_y ) ) ) <= INT_MAX) ”
.

Definition cmp_polar_safety_wit_6_split_goal_2 :=
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (cr: Z)  (PreH1 : (cr = (point_cross ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y)))))) (PreH2 : (cr >= 0)) (PreH3 : (cr <= 0)) (PreH4 : (point_colinear (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )) (PreH5 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH6 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH7 : (point_in_bound (point_mk (b_x) (b_y)) )),
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "cr" ) )) # Int  |-> cr)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "gp_y" ) )) # Int  |-> gp_y)
  **  ((( &( "gp_x" ) )) # Int  |-> gp_x)
|--
  “ ((INT_MIN) <= (((b_x - a_x ) * (gp_x - a_x ) ) + ((b_y - a_y ) * (gp_y - a_y ) ) )) ”
.

Definition cmp_polar_safety_wit_7 :=
(
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (cr: Z)  (PreH1 : (cr = (point_cross ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y)))))) (PreH2 : (cr >= 0)) (PreH3 : (cr <= 0)) (PreH4 : (point_colinear (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )) (PreH5 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH6 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH7 : (point_in_bound (point_mk (b_x) (b_y)) )),
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "cr" ) )) # Int  |-> cr)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "gp_y" ) )) # Int  |-> gp_y)
  **  ((( &( "gp_x" ) )) # Int  |-> gp_x)
|--
  “ (((b_y - a_y ) * (gp_y - a_y ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((b_y - a_y ) * (gp_y - a_y ) )) ”
) \/
(
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (cr: Z)  (PreH1 : (cr = (point_cross ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y)))))) (PreH2 : (cr >= 0)) (PreH3 : (cr <= 0)) (PreH4 : (point_colinear (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )) (PreH5 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH6 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH7 : (point_in_bound (point_mk (b_x) (b_y)) )),
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "cr" ) )) # Int  |-> cr)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "gp_y" ) )) # Int  |-> gp_y)
  **  ((( &( "gp_x" ) )) # Int  |-> gp_x)
|--
  “ (((b_y - a_y ) * (gp_y - a_y ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((b_y - a_y ) * (gp_y - a_y ) )) ”
).

Definition cmp_polar_safety_wit_7_split_goal_1 :=
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (cr: Z)  (PreH1 : (cr = (point_cross ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y)))))) (PreH2 : (cr >= 0)) (PreH3 : (cr <= 0)) (PreH4 : (point_colinear (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )) (PreH5 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH6 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH7 : (point_in_bound (point_mk (b_x) (b_y)) )),
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "cr" ) )) # Int  |-> cr)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "gp_y" ) )) # Int  |-> gp_y)
  **  ((( &( "gp_x" ) )) # Int  |-> gp_x)
|--
  “ (((b_y - a_y ) * (gp_y - a_y ) ) <= INT_MAX) ”
.

Definition cmp_polar_safety_wit_7_split_goal_2 :=
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (cr: Z)  (PreH1 : (cr = (point_cross ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y)))))) (PreH2 : (cr >= 0)) (PreH3 : (cr <= 0)) (PreH4 : (point_colinear (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )) (PreH5 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH6 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH7 : (point_in_bound (point_mk (b_x) (b_y)) )),
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "cr" ) )) # Int  |-> cr)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "gp_y" ) )) # Int  |-> gp_y)
  **  ((( &( "gp_x" ) )) # Int  |-> gp_x)
|--
  “ ((INT_MIN) <= ((b_y - a_y ) * (gp_y - a_y ) )) ”
.

Definition cmp_polar_safety_wit_8 :=
(
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (cr: Z)  (PreH1 : (cr = (point_cross ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y)))))) (PreH2 : (cr >= 0)) (PreH3 : (cr <= 0)) (PreH4 : (point_colinear (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )) (PreH5 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH6 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH7 : (point_in_bound (point_mk (b_x) (b_y)) )),
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "cr" ) )) # Int  |-> cr)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "gp_y" ) )) # Int  |-> gp_y)
  **  ((( &( "gp_x" ) )) # Int  |-> gp_x)
|--
  “ ((gp_y - a_y ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (gp_y - a_y )) ”
) \/
(
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (cr: Z)  (PreH1 : (cr = (point_cross ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y)))))) (PreH2 : (cr >= 0)) (PreH3 : (cr <= 0)) (PreH4 : (point_colinear (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )) (PreH5 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH6 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH7 : (point_in_bound (point_mk (b_x) (b_y)) )),
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "cr" ) )) # Int  |-> cr)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "gp_y" ) )) # Int  |-> gp_y)
  **  ((( &( "gp_x" ) )) # Int  |-> gp_x)
|--
  “ ((gp_y - a_y ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (gp_y - a_y )) ”
).

Definition cmp_polar_safety_wit_8_split_goal_1 :=
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (cr: Z)  (PreH1 : (cr = (point_cross ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y)))))) (PreH2 : (cr >= 0)) (PreH3 : (cr <= 0)) (PreH4 : (point_colinear (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )) (PreH5 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH6 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH7 : (point_in_bound (point_mk (b_x) (b_y)) )),
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "cr" ) )) # Int  |-> cr)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "gp_y" ) )) # Int  |-> gp_y)
  **  ((( &( "gp_x" ) )) # Int  |-> gp_x)
|--
  “ ((gp_y - a_y ) <= INT_MAX) ”
.

Definition cmp_polar_safety_wit_8_split_goal_2 :=
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (cr: Z)  (PreH1 : (cr = (point_cross ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y)))))) (PreH2 : (cr >= 0)) (PreH3 : (cr <= 0)) (PreH4 : (point_colinear (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )) (PreH5 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH6 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH7 : (point_in_bound (point_mk (b_x) (b_y)) )),
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "cr" ) )) # Int  |-> cr)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "gp_y" ) )) # Int  |-> gp_y)
  **  ((( &( "gp_x" ) )) # Int  |-> gp_x)
|--
  “ ((INT_MIN) <= (gp_y - a_y )) ”
.

Definition cmp_polar_safety_wit_9 :=
(
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (cr: Z)  (PreH1 : (cr = (point_cross ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y)))))) (PreH2 : (cr >= 0)) (PreH3 : (cr <= 0)) (PreH4 : (point_colinear (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )) (PreH5 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH6 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH7 : (point_in_bound (point_mk (b_x) (b_y)) )),
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "cr" ) )) # Int  |-> cr)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "gp_y" ) )) # Int  |-> gp_y)
  **  ((( &( "gp_x" ) )) # Int  |-> gp_x)
|--
  “ ((b_y - a_y ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (b_y - a_y )) ”
) \/
(
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (cr: Z)  (PreH1 : (cr = (point_cross ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y)))))) (PreH2 : (cr >= 0)) (PreH3 : (cr <= 0)) (PreH4 : (point_colinear (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )) (PreH5 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH6 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH7 : (point_in_bound (point_mk (b_x) (b_y)) )),
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "cr" ) )) # Int  |-> cr)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "gp_y" ) )) # Int  |-> gp_y)
  **  ((( &( "gp_x" ) )) # Int  |-> gp_x)
|--
  “ ((b_y - a_y ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (b_y - a_y )) ”
).

Definition cmp_polar_safety_wit_9_split_goal_1 :=
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (cr: Z)  (PreH1 : (cr = (point_cross ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y)))))) (PreH2 : (cr >= 0)) (PreH3 : (cr <= 0)) (PreH4 : (point_colinear (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )) (PreH5 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH6 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH7 : (point_in_bound (point_mk (b_x) (b_y)) )),
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "cr" ) )) # Int  |-> cr)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "gp_y" ) )) # Int  |-> gp_y)
  **  ((( &( "gp_x" ) )) # Int  |-> gp_x)
|--
  “ ((b_y - a_y ) <= INT_MAX) ”
.

Definition cmp_polar_safety_wit_9_split_goal_2 :=
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (cr: Z)  (PreH1 : (cr = (point_cross ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y)))))) (PreH2 : (cr >= 0)) (PreH3 : (cr <= 0)) (PreH4 : (point_colinear (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )) (PreH5 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH6 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH7 : (point_in_bound (point_mk (b_x) (b_y)) )),
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "cr" ) )) # Int  |-> cr)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "gp_y" ) )) # Int  |-> gp_y)
  **  ((( &( "gp_x" ) )) # Int  |-> gp_x)
|--
  “ ((INT_MIN) <= (b_y - a_y )) ”
.

Definition cmp_polar_safety_wit_10 :=
(
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (cr: Z)  (PreH1 : (cr = (point_cross ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y)))))) (PreH2 : (cr >= 0)) (PreH3 : (cr <= 0)) (PreH4 : (point_colinear (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )) (PreH5 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH6 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH7 : (point_in_bound (point_mk (b_x) (b_y)) )),
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "cr" ) )) # Int  |-> cr)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "gp_y" ) )) # Int  |-> gp_y)
  **  ((( &( "gp_x" ) )) # Int  |-> gp_x)
|--
  “ (((b_x - a_x ) * (gp_x - a_x ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((b_x - a_x ) * (gp_x - a_x ) )) ”
) \/
(
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (cr: Z)  (PreH1 : (cr = (point_cross ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y)))))) (PreH2 : (cr >= 0)) (PreH3 : (cr <= 0)) (PreH4 : (point_colinear (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )) (PreH5 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH6 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH7 : (point_in_bound (point_mk (b_x) (b_y)) )),
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "cr" ) )) # Int  |-> cr)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "gp_y" ) )) # Int  |-> gp_y)
  **  ((( &( "gp_x" ) )) # Int  |-> gp_x)
|--
  “ (((b_x - a_x ) * (gp_x - a_x ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((b_x - a_x ) * (gp_x - a_x ) )) ”
).

Definition cmp_polar_safety_wit_10_split_goal_1 :=
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (cr: Z)  (PreH1 : (cr = (point_cross ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y)))))) (PreH2 : (cr >= 0)) (PreH3 : (cr <= 0)) (PreH4 : (point_colinear (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )) (PreH5 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH6 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH7 : (point_in_bound (point_mk (b_x) (b_y)) )),
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "cr" ) )) # Int  |-> cr)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "gp_y" ) )) # Int  |-> gp_y)
  **  ((( &( "gp_x" ) )) # Int  |-> gp_x)
|--
  “ (((b_x - a_x ) * (gp_x - a_x ) ) <= INT_MAX) ”
.

Definition cmp_polar_safety_wit_10_split_goal_2 :=
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (cr: Z)  (PreH1 : (cr = (point_cross ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y)))))) (PreH2 : (cr >= 0)) (PreH3 : (cr <= 0)) (PreH4 : (point_colinear (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )) (PreH5 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH6 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH7 : (point_in_bound (point_mk (b_x) (b_y)) )),
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "cr" ) )) # Int  |-> cr)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "gp_y" ) )) # Int  |-> gp_y)
  **  ((( &( "gp_x" ) )) # Int  |-> gp_x)
|--
  “ ((INT_MIN) <= ((b_x - a_x ) * (gp_x - a_x ) )) ”
.

Definition cmp_polar_safety_wit_11 :=
(
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (cr: Z)  (PreH1 : (cr = (point_cross ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y)))))) (PreH2 : (cr >= 0)) (PreH3 : (cr <= 0)) (PreH4 : (point_colinear (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )) (PreH5 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH6 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH7 : (point_in_bound (point_mk (b_x) (b_y)) )),
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "cr" ) )) # Int  |-> cr)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "gp_y" ) )) # Int  |-> gp_y)
  **  ((( &( "gp_x" ) )) # Int  |-> gp_x)
|--
  “ ((gp_x - a_x ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (gp_x - a_x )) ”
) \/
(
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (cr: Z)  (PreH1 : (cr = (point_cross ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y)))))) (PreH2 : (cr >= 0)) (PreH3 : (cr <= 0)) (PreH4 : (point_colinear (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )) (PreH5 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH6 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH7 : (point_in_bound (point_mk (b_x) (b_y)) )),
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "cr" ) )) # Int  |-> cr)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "gp_y" ) )) # Int  |-> gp_y)
  **  ((( &( "gp_x" ) )) # Int  |-> gp_x)
|--
  “ ((gp_x - a_x ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (gp_x - a_x )) ”
).

Definition cmp_polar_safety_wit_11_split_goal_1 :=
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (cr: Z)  (PreH1 : (cr = (point_cross ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y)))))) (PreH2 : (cr >= 0)) (PreH3 : (cr <= 0)) (PreH4 : (point_colinear (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )) (PreH5 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH6 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH7 : (point_in_bound (point_mk (b_x) (b_y)) )),
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "cr" ) )) # Int  |-> cr)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "gp_y" ) )) # Int  |-> gp_y)
  **  ((( &( "gp_x" ) )) # Int  |-> gp_x)
|--
  “ ((gp_x - a_x ) <= INT_MAX) ”
.

Definition cmp_polar_safety_wit_11_split_goal_2 :=
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (cr: Z)  (PreH1 : (cr = (point_cross ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y)))))) (PreH2 : (cr >= 0)) (PreH3 : (cr <= 0)) (PreH4 : (point_colinear (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )) (PreH5 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH6 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH7 : (point_in_bound (point_mk (b_x) (b_y)) )),
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "cr" ) )) # Int  |-> cr)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "gp_y" ) )) # Int  |-> gp_y)
  **  ((( &( "gp_x" ) )) # Int  |-> gp_x)
|--
  “ ((INT_MIN) <= (gp_x - a_x )) ”
.

Definition cmp_polar_safety_wit_12 :=
(
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (cr: Z)  (PreH1 : (cr = (point_cross ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y)))))) (PreH2 : (cr >= 0)) (PreH3 : (cr <= 0)) (PreH4 : (point_colinear (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )) (PreH5 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH6 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH7 : (point_in_bound (point_mk (b_x) (b_y)) )),
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "cr" ) )) # Int  |-> cr)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "gp_y" ) )) # Int  |-> gp_y)
  **  ((( &( "gp_x" ) )) # Int  |-> gp_x)
|--
  “ ((b_x - a_x ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (b_x - a_x )) ”
) \/
(
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (cr: Z)  (PreH1 : (cr = (point_cross ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y)))))) (PreH2 : (cr >= 0)) (PreH3 : (cr <= 0)) (PreH4 : (point_colinear (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )) (PreH5 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH6 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH7 : (point_in_bound (point_mk (b_x) (b_y)) )),
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "cr" ) )) # Int  |-> cr)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "gp_y" ) )) # Int  |-> gp_y)
  **  ((( &( "gp_x" ) )) # Int  |-> gp_x)
|--
  “ ((b_x - a_x ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (b_x - a_x )) ”
).

Definition cmp_polar_safety_wit_12_split_goal_1 :=
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (cr: Z)  (PreH1 : (cr = (point_cross ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y)))))) (PreH2 : (cr >= 0)) (PreH3 : (cr <= 0)) (PreH4 : (point_colinear (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )) (PreH5 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH6 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH7 : (point_in_bound (point_mk (b_x) (b_y)) )),
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "cr" ) )) # Int  |-> cr)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "gp_y" ) )) # Int  |-> gp_y)
  **  ((( &( "gp_x" ) )) # Int  |-> gp_x)
|--
  “ ((b_x - a_x ) <= INT_MAX) ”
.

Definition cmp_polar_safety_wit_12_split_goal_2 :=
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (cr: Z)  (PreH1 : (cr = (point_cross ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y)))))) (PreH2 : (cr >= 0)) (PreH3 : (cr <= 0)) (PreH4 : (point_colinear (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )) (PreH5 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH6 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH7 : (point_in_bound (point_mk (b_x) (b_y)) )),
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "cr" ) )) # Int  |-> cr)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "gp_y" ) )) # Int  |-> gp_y)
  **  ((( &( "gp_x" ) )) # Int  |-> gp_x)
|--
  “ ((INT_MIN) <= (b_x - a_x )) ”
.

Definition cmp_polar_safety_wit_13 :=
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (mid: Z) (cr: Z)  (PreH1 : (mid = (point_at_mid ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y)))))) (PreH2 : (cr = (point_cross ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y)))))) (PreH3 : (cr >= 0)) (PreH4 : (cr <= 0)) (PreH5 : (point_colinear (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )) (PreH6 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH7 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH8 : (point_in_bound (point_mk (b_x) (b_y)) )),
  ((( &( "mid" ) )) # Int  |-> mid)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "gp_y" ) )) # Int  |-> gp_y)
  **  ((( &( "gp_x" ) )) # Int  |-> gp_x)
  **  ((( &( "cr" ) )) # Int  |-> cr)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition cmp_polar_safety_wit_14 :=
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (mid: Z) (cr: Z)  (PreH1 : (mid > 0)) (PreH2 : (mid = (point_at_mid ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y)))))) (PreH3 : (cr = (point_cross ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y)))))) (PreH4 : (cr >= 0)) (PreH5 : (cr <= 0)) (PreH6 : (point_colinear (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )) (PreH7 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH8 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH9 : (point_in_bound (point_mk (b_x) (b_y)) )),
  ((( &( "mid" ) )) # Int  |-> mid)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "gp_y" ) )) # Int  |-> gp_y)
  **  ((( &( "gp_x" ) )) # Int  |-> gp_x)
  **  ((( &( "cr" ) )) # Int  |-> cr)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cmp_polar_safety_wit_15 :=
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (mid: Z) (cr: Z)  (PreH1 : (mid <= 0)) (PreH2 : (mid = (point_at_mid ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y)))))) (PreH3 : (cr = (point_cross ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y)))))) (PreH4 : (cr >= 0)) (PreH5 : (cr <= 0)) (PreH6 : (point_colinear (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )) (PreH7 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH8 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH9 : (point_in_bound (point_mk (b_x) (b_y)) )),
  ((( &( "mid" ) )) # Int  |-> mid)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "gp_y" ) )) # Int  |-> gp_y)
  **  ((( &( "gp_x" ) )) # Int  |-> gp_x)
  **  ((( &( "cr" ) )) # Int  |-> cr)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition cmp_polar_safety_wit_16 :=
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (mid: Z) (cr: Z)  (PreH1 : (mid < 0)) (PreH2 : (mid <= 0)) (PreH3 : (mid = (point_at_mid ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y)))))) (PreH4 : (cr = (point_cross ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y)))))) (PreH5 : (cr >= 0)) (PreH6 : (cr <= 0)) (PreH7 : (point_colinear (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )) (PreH8 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH9 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH10 : (point_in_bound (point_mk (b_x) (b_y)) )),
  ((( &( "mid" ) )) # Int  |-> mid)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "gp_y" ) )) # Int  |-> gp_y)
  **  ((( &( "gp_x" ) )) # Int  |-> gp_x)
  **  ((( &( "cr" ) )) # Int  |-> cr)
|--
  “ (1 <> (INT_MIN)) ”
.

Definition cmp_polar_safety_wit_17 :=
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (mid: Z) (cr: Z)  (PreH1 : (mid < 0)) (PreH2 : (mid <= 0)) (PreH3 : (mid = (point_at_mid ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y)))))) (PreH4 : (cr = (point_cross ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y)))))) (PreH5 : (cr >= 0)) (PreH6 : (cr <= 0)) (PreH7 : (point_colinear (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )) (PreH8 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH9 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH10 : (point_in_bound (point_mk (b_x) (b_y)) )),
  ((( &( "mid" ) )) # Int  |-> mid)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "gp_y" ) )) # Int  |-> gp_y)
  **  ((( &( "gp_x" ) )) # Int  |-> gp_x)
  **  ((( &( "cr" ) )) # Int  |-> cr)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cmp_polar_entail_wit_1 :=
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH2 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH3 : (point_in_bound (point_mk (b_x) (b_y)) )),
  TT && emp 
|--
  “ (point_in_bound (point_mk (gp_x) (gp_y)) ) ”
  &&  “ (point_in_bound (point_mk (a_x) (a_y)) ) ”
  &&  “ (point_in_bound (point_mk (b_x) (b_y)) ) ”
  &&  emp
.

Definition cmp_polar_entail_wit_2 :=
(
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (retval: Z)  (PreH1 : (retval >= 0)) (PreH2 : (retval <= 0)) (PreH3 : (retval = (point_cross_by_value (gp_x) (gp_y) (a_x) (a_y) (b_x) (b_y)))) (PreH4 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH5 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH6 : (point_in_bound (point_mk (b_x) (b_y)) )),
  TT && emp 
|--
  “ (retval = (point_cross ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y))))) ”
  &&  “ (retval >= 0) ”
  &&  “ (retval <= 0) ”
  &&  “ (point_colinear (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) ) ”
  &&  “ (point_in_bound (point_mk (gp_x) (gp_y)) ) ”
  &&  “ (point_in_bound (point_mk (a_x) (a_y)) ) ”
  &&  “ (point_in_bound (point_mk (b_x) (b_y)) ) ”
  &&  emp
) \/
(
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (retval: Z)  (PreH1 : (retval >= 0)) (PreH2 : (retval <= 0)) (PreH3 : (retval = (point_cross_by_value (gp_x) (gp_y) (a_x) (a_y) (b_x) (b_y)))) (PreH4 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH5 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH6 : (point_in_bound (point_mk (b_x) (b_y)) )),
  TT && emp 
|--
  “ (point_colinear (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) ) ”
  &&  “ (retval = (point_cross ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y))))) ”
  &&  emp
).

Definition cmp_polar_entail_wit_2_split_goal_1 :=
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (retval: Z)  (PreH1 : (retval >= 0)) (PreH2 : (retval <= 0)) (PreH3 : (retval = (point_cross_by_value (gp_x) (gp_y) (a_x) (a_y) (b_x) (b_y)))) (PreH4 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH5 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH6 : (point_in_bound (point_mk (b_x) (b_y)) )),
  (point_colinear (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )
.

Definition cmp_polar_entail_wit_2_split_goal_2 :=
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (retval: Z)  (PreH1 : (retval >= 0)) (PreH2 : (retval <= 0)) (PreH3 : (retval = (point_cross_by_value (gp_x) (gp_y) (a_x) (a_y) (b_x) (b_y)))) (PreH4 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH5 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH6 : (point_in_bound (point_mk (b_x) (b_y)) )),
  (retval = (point_cross ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y)))))
.

Definition cmp_polar_entail_wit_3 :=
(
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (cr: Z)  (PreH1 : (cr = (point_cross ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y)))))) (PreH2 : (cr >= 0)) (PreH3 : (cr <= 0)) (PreH4 : (point_colinear (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )) (PreH5 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH6 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH7 : (point_in_bound (point_mk (b_x) (b_y)) )),
  TT && emp 
|--
  “ ((((b_x - a_x ) * (gp_x - a_x ) ) + ((b_y - a_y ) * (gp_y - a_y ) ) ) = (point_at_mid ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y))))) ”
  &&  “ (cr = (point_cross ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y))))) ”
  &&  “ (cr >= 0) ”
  &&  “ (cr <= 0) ”
  &&  “ (point_colinear (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) ) ”
  &&  “ (point_in_bound (point_mk (gp_x) (gp_y)) ) ”
  &&  “ (point_in_bound (point_mk (a_x) (a_y)) ) ”
  &&  “ (point_in_bound (point_mk (b_x) (b_y)) ) ”
  &&  emp
) \/
(
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (cr: Z)  (PreH1 : (cr = (point_cross ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y)))))) (PreH2 : (cr >= 0)) (PreH3 : (cr <= 0)) (PreH4 : (point_colinear (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )) (PreH5 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH6 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH7 : (point_in_bound (point_mk (b_x) (b_y)) )),
  TT && emp 
|--
  “ ((((b_x - a_x ) * (gp_x - a_x ) ) + ((b_y - a_y ) * (gp_y - a_y ) ) ) = (point_at_mid ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y))))) ”
  &&  emp
).

Definition cmp_polar_entail_wit_3_split_goal_1 :=
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (cr: Z)  (PreH1 : (cr = (point_cross ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y)))))) (PreH2 : (cr >= 0)) (PreH3 : (cr <= 0)) (PreH4 : (point_colinear (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )) (PreH5 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH6 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH7 : (point_in_bound (point_mk (b_x) (b_y)) )),
  ((((b_x - a_x ) * (gp_x - a_x ) ) + ((b_y - a_y ) * (gp_y - a_y ) ) ) = (point_at_mid ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y)))))
.

Definition cmp_polar_return_wit_1 :=
(
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (mid: Z) (cr: Z) (retval: Z)  (PreH1 : (retval = (point_cmp_leftdown ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y)))))) (PreH2 : (mid >= 0)) (PreH3 : (mid <= 0)) (PreH4 : (mid = (point_at_mid ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y)))))) (PreH5 : (cr = (point_cross ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y)))))) (PreH6 : (cr >= 0)) (PreH7 : (cr <= 0)) (PreH8 : (point_colinear (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )) (PreH9 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH10 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH11 : (point_in_bound (point_mk (b_x) (b_y)) )),
  TT && emp 
|--
  “ (retval = (point_cmp_polar ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y))))) ”
  &&  emp
) \/
(
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (mid: Z) (cr: Z) (retval: Z)  (PreH1 : (retval = (point_cmp_leftdown ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y)))))) (PreH2 : (mid >= 0)) (PreH3 : (mid <= 0)) (PreH4 : (mid = (point_at_mid ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y)))))) (PreH5 : (cr = (point_cross ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y)))))) (PreH6 : (cr >= 0)) (PreH7 : (cr <= 0)) (PreH8 : (point_colinear (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )) (PreH9 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH10 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH11 : (point_in_bound (point_mk (b_x) (b_y)) )),
  TT && emp 
|--
  “ (retval = (point_cmp_polar ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y))))) ”
  &&  emp
).

Definition cmp_polar_return_wit_1_split_goal_1 :=
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (mid: Z) (cr: Z) (retval: Z)  (PreH1 : (retval = (point_cmp_leftdown ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y)))))) (PreH2 : (mid >= 0)) (PreH3 : (mid <= 0)) (PreH4 : (mid = (point_at_mid ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y)))))) (PreH5 : (cr = (point_cross ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y)))))) (PreH6 : (cr >= 0)) (PreH7 : (cr <= 0)) (PreH8 : (point_colinear (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )) (PreH9 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH10 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH11 : (point_in_bound (point_mk (b_x) (b_y)) )),
  (retval = (point_cmp_polar ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y)))))
.

Definition cmp_polar_return_wit_2 :=
(
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (mid: Z) (cr: Z)  (PreH1 : (mid < 0)) (PreH2 : (mid <= 0)) (PreH3 : (mid = (point_at_mid ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y)))))) (PreH4 : (cr = (point_cross ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y)))))) (PreH5 : (cr >= 0)) (PreH6 : (cr <= 0)) (PreH7 : (point_colinear (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )) (PreH8 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH9 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH10 : (point_in_bound (point_mk (b_x) (b_y)) )),
  TT && emp 
|--
  “ ((-1) = (point_cmp_polar ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y))))) ”
  &&  emp
) \/
(
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (mid: Z) (cr: Z)  (PreH1 : (mid < 0)) (PreH2 : (mid <= 0)) (PreH3 : (mid = (point_at_mid ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y)))))) (PreH4 : (cr = (point_cross ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y)))))) (PreH5 : (cr >= 0)) (PreH6 : (cr <= 0)) (PreH7 : (point_colinear (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )) (PreH8 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH9 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH10 : (point_in_bound (point_mk (b_x) (b_y)) )),
  TT && emp 
|--
  “ ((-1) = (point_cmp_polar ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y))))) ”
  &&  emp
).

Definition cmp_polar_return_wit_2_split_goal_1 :=
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (mid: Z) (cr: Z)  (PreH1 : (mid < 0)) (PreH2 : (mid <= 0)) (PreH3 : (mid = (point_at_mid ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y)))))) (PreH4 : (cr = (point_cross ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y)))))) (PreH5 : (cr >= 0)) (PreH6 : (cr <= 0)) (PreH7 : (point_colinear (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )) (PreH8 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH9 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH10 : (point_in_bound (point_mk (b_x) (b_y)) )),
  ((-1) = (point_cmp_polar ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y)))))
.

Definition cmp_polar_return_wit_3 :=
(
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (mid: Z) (cr: Z)  (PreH1 : (mid > 0)) (PreH2 : (mid = (point_at_mid ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y)))))) (PreH3 : (cr = (point_cross ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y)))))) (PreH4 : (cr >= 0)) (PreH5 : (cr <= 0)) (PreH6 : (point_colinear (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )) (PreH7 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH8 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH9 : (point_in_bound (point_mk (b_x) (b_y)) )),
  TT && emp 
|--
  “ (1 = (point_cmp_polar ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y))))) ”
  &&  emp
) \/
(
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (mid: Z) (cr: Z)  (PreH1 : (mid > 0)) (PreH2 : (mid = (point_at_mid ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y)))))) (PreH3 : (cr = (point_cross ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y)))))) (PreH4 : (cr >= 0)) (PreH5 : (cr <= 0)) (PreH6 : (point_colinear (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )) (PreH7 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH8 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH9 : (point_in_bound (point_mk (b_x) (b_y)) )),
  TT && emp 
|--
  “ (1 = (point_cmp_polar ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y))))) ”
  &&  emp
).

Definition cmp_polar_return_wit_3_split_goal_1 :=
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (mid: Z) (cr: Z)  (PreH1 : (mid > 0)) (PreH2 : (mid = (point_at_mid ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y)))))) (PreH3 : (cr = (point_cross ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y)))))) (PreH4 : (cr >= 0)) (PreH5 : (cr <= 0)) (PreH6 : (point_colinear (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )) (PreH7 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH8 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH9 : (point_in_bound (point_mk (b_x) (b_y)) )),
  (1 = (point_cmp_polar ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y)))))
.

Definition cmp_polar_return_wit_4 :=
(
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (retval: Z)  (PreH1 : (retval < 0)) (PreH2 : (retval <= 0)) (PreH3 : (retval = (point_cross_by_value (gp_x) (gp_y) (a_x) (a_y) (b_x) (b_y)))) (PreH4 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH5 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH6 : (point_in_bound (point_mk (b_x) (b_y)) )),
  TT && emp 
|--
  “ (1 = (point_cmp_polar ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y))))) ”
  &&  emp
) \/
(
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (retval: Z)  (PreH1 : (retval < 0)) (PreH2 : (retval <= 0)) (PreH3 : (retval = (point_cross_by_value (gp_x) (gp_y) (a_x) (a_y) (b_x) (b_y)))) (PreH4 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH5 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH6 : (point_in_bound (point_mk (b_x) (b_y)) )),
  TT && emp 
|--
  “ (1 = (point_cmp_polar ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y))))) ”
  &&  emp
).

Definition cmp_polar_return_wit_4_split_goal_1 :=
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (retval: Z)  (PreH1 : (retval < 0)) (PreH2 : (retval <= 0)) (PreH3 : (retval = (point_cross_by_value (gp_x) (gp_y) (a_x) (a_y) (b_x) (b_y)))) (PreH4 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH5 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH6 : (point_in_bound (point_mk (b_x) (b_y)) )),
  (1 = (point_cmp_polar ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y)))))
.

Definition cmp_polar_return_wit_5 :=
(
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (retval: Z)  (PreH1 : (retval > 0)) (PreH2 : (retval = (point_cross_by_value (gp_x) (gp_y) (a_x) (a_y) (b_x) (b_y)))) (PreH3 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH4 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH5 : (point_in_bound (point_mk (b_x) (b_y)) )),
  TT && emp 
|--
  “ ((-1) = (point_cmp_polar ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y))))) ”
  &&  emp
) \/
(
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (retval: Z)  (PreH1 : (retval > 0)) (PreH2 : (retval = (point_cross_by_value (gp_x) (gp_y) (a_x) (a_y) (b_x) (b_y)))) (PreH3 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH4 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH5 : (point_in_bound (point_mk (b_x) (b_y)) )),
  TT && emp 
|--
  “ ((-1) = (point_cmp_polar ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y))))) ”
  &&  emp
).

Definition cmp_polar_return_wit_5_split_goal_1 :=
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (retval: Z)  (PreH1 : (retval > 0)) (PreH2 : (retval = (point_cross_by_value (gp_x) (gp_y) (a_x) (a_y) (b_x) (b_y)))) (PreH3 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH4 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH5 : (point_in_bound (point_mk (b_x) (b_y)) )),
  ((-1) = (point_cmp_polar ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y)))))
.

Definition cmp_polar_partial_solve_wit_1_pure :=
(
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH2 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH3 : (point_in_bound (point_mk (b_x) (b_y)) )),
  ((( &( "cr" ) )) # Int  |->_)
  **  ((( &( "gp_x" ) )) # Int  |-> gp_x)
  **  ((( &( "gp_y" ) )) # Int  |-> gp_y)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (b_y <= point_bound) ”
  &&  “ ((-point_bound) <= b_y) ”
  &&  “ (b_x <= point_bound) ”
  &&  “ ((-point_bound) <= b_x) ”
  &&  “ (a_y <= point_bound) ”
  &&  “ ((-point_bound) <= a_y) ”
  &&  “ (a_x <= point_bound) ”
  &&  “ ((-point_bound) <= a_x) ”
  &&  “ (gp_y <= point_bound) ”
  &&  “ ((-point_bound) <= gp_y) ”
  &&  “ (gp_x <= point_bound) ”
  &&  “ ((-point_bound) <= gp_x) ”
) \/
(
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (b_y <= INT_MAX)) (PreH2 : (b_x <= INT_MAX)) (PreH3 : (a_y <= INT_MAX)) (PreH4 : (a_x <= INT_MAX)) (PreH5 : (gp_y <= INT_MAX)) (PreH6 : (gp_x <= INT_MAX)) (PreH7 : (b_y >= INT_MIN)) (PreH8 : (b_x >= INT_MIN)) (PreH9 : (a_y >= INT_MIN)) (PreH10 : (a_x >= INT_MIN)) (PreH11 : (gp_y >= INT_MIN)) (PreH12 : (gp_x >= INT_MIN)) (PreH13 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH14 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH15 : (point_in_bound (point_mk (b_x) (b_y)) )),
  ((( &( "cr" ) )) # Int  |->_)
  **  ((( &( "gp_x" ) )) # Int  |-> gp_x)
  **  ((( &( "gp_y" ) )) # Int  |-> gp_y)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ ((-point_bound) <= gp_x) ”
  &&  “ (gp_x <= point_bound) ”
  &&  “ ((-point_bound) <= gp_y) ”
  &&  “ (gp_y <= point_bound) ”
  &&  “ ((-point_bound) <= a_x) ”
  &&  “ (a_x <= point_bound) ”
  &&  “ ((-point_bound) <= a_y) ”
  &&  “ (a_y <= point_bound) ”
  &&  “ ((-point_bound) <= b_x) ”
  &&  “ (b_x <= point_bound) ”
  &&  “ ((-point_bound) <= b_y) ”
  &&  “ (b_y <= point_bound) ”
).

Definition cmp_polar_partial_solve_wit_1_pure_split_goal_1 :=
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (b_y <= INT_MAX)) (PreH2 : (b_x <= INT_MAX)) (PreH3 : (a_y <= INT_MAX)) (PreH4 : (a_x <= INT_MAX)) (PreH5 : (gp_y <= INT_MAX)) (PreH6 : (gp_x <= INT_MAX)) (PreH7 : (b_y >= INT_MIN)) (PreH8 : (b_x >= INT_MIN)) (PreH9 : (a_y >= INT_MIN)) (PreH10 : (a_x >= INT_MIN)) (PreH11 : (gp_y >= INT_MIN)) (PreH12 : (gp_x >= INT_MIN)) (PreH13 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH14 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH15 : (point_in_bound (point_mk (b_x) (b_y)) )),
  ((( &( "cr" ) )) # Int  |->_)
  **  ((( &( "gp_x" ) )) # Int  |-> gp_x)
  **  ((( &( "gp_y" ) )) # Int  |-> gp_y)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ ((-point_bound) <= gp_x) ”
.

Definition cmp_polar_partial_solve_wit_1_pure_split_goal_2 :=
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (b_y <= INT_MAX)) (PreH2 : (b_x <= INT_MAX)) (PreH3 : (a_y <= INT_MAX)) (PreH4 : (a_x <= INT_MAX)) (PreH5 : (gp_y <= INT_MAX)) (PreH6 : (gp_x <= INT_MAX)) (PreH7 : (b_y >= INT_MIN)) (PreH8 : (b_x >= INT_MIN)) (PreH9 : (a_y >= INT_MIN)) (PreH10 : (a_x >= INT_MIN)) (PreH11 : (gp_y >= INT_MIN)) (PreH12 : (gp_x >= INT_MIN)) (PreH13 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH14 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH15 : (point_in_bound (point_mk (b_x) (b_y)) )),
  ((( &( "cr" ) )) # Int  |->_)
  **  ((( &( "gp_x" ) )) # Int  |-> gp_x)
  **  ((( &( "gp_y" ) )) # Int  |-> gp_y)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (gp_x <= point_bound) ”
.

Definition cmp_polar_partial_solve_wit_1_pure_split_goal_3 :=
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (b_y <= INT_MAX)) (PreH2 : (b_x <= INT_MAX)) (PreH3 : (a_y <= INT_MAX)) (PreH4 : (a_x <= INT_MAX)) (PreH5 : (gp_y <= INT_MAX)) (PreH6 : (gp_x <= INT_MAX)) (PreH7 : (b_y >= INT_MIN)) (PreH8 : (b_x >= INT_MIN)) (PreH9 : (a_y >= INT_MIN)) (PreH10 : (a_x >= INT_MIN)) (PreH11 : (gp_y >= INT_MIN)) (PreH12 : (gp_x >= INT_MIN)) (PreH13 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH14 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH15 : (point_in_bound (point_mk (b_x) (b_y)) )),
  ((( &( "cr" ) )) # Int  |->_)
  **  ((( &( "gp_x" ) )) # Int  |-> gp_x)
  **  ((( &( "gp_y" ) )) # Int  |-> gp_y)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ ((-point_bound) <= gp_y) ”
.

Definition cmp_polar_partial_solve_wit_1_pure_split_goal_4 :=
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (b_y <= INT_MAX)) (PreH2 : (b_x <= INT_MAX)) (PreH3 : (a_y <= INT_MAX)) (PreH4 : (a_x <= INT_MAX)) (PreH5 : (gp_y <= INT_MAX)) (PreH6 : (gp_x <= INT_MAX)) (PreH7 : (b_y >= INT_MIN)) (PreH8 : (b_x >= INT_MIN)) (PreH9 : (a_y >= INT_MIN)) (PreH10 : (a_x >= INT_MIN)) (PreH11 : (gp_y >= INT_MIN)) (PreH12 : (gp_x >= INT_MIN)) (PreH13 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH14 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH15 : (point_in_bound (point_mk (b_x) (b_y)) )),
  ((( &( "cr" ) )) # Int  |->_)
  **  ((( &( "gp_x" ) )) # Int  |-> gp_x)
  **  ((( &( "gp_y" ) )) # Int  |-> gp_y)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (gp_y <= point_bound) ”
.

Definition cmp_polar_partial_solve_wit_1_pure_split_goal_5 :=
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (b_y <= INT_MAX)) (PreH2 : (b_x <= INT_MAX)) (PreH3 : (a_y <= INT_MAX)) (PreH4 : (a_x <= INT_MAX)) (PreH5 : (gp_y <= INT_MAX)) (PreH6 : (gp_x <= INT_MAX)) (PreH7 : (b_y >= INT_MIN)) (PreH8 : (b_x >= INT_MIN)) (PreH9 : (a_y >= INT_MIN)) (PreH10 : (a_x >= INT_MIN)) (PreH11 : (gp_y >= INT_MIN)) (PreH12 : (gp_x >= INT_MIN)) (PreH13 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH14 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH15 : (point_in_bound (point_mk (b_x) (b_y)) )),
  ((( &( "cr" ) )) # Int  |->_)
  **  ((( &( "gp_x" ) )) # Int  |-> gp_x)
  **  ((( &( "gp_y" ) )) # Int  |-> gp_y)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ ((-point_bound) <= a_x) ”
.

Definition cmp_polar_partial_solve_wit_1_pure_split_goal_6 :=
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (b_y <= INT_MAX)) (PreH2 : (b_x <= INT_MAX)) (PreH3 : (a_y <= INT_MAX)) (PreH4 : (a_x <= INT_MAX)) (PreH5 : (gp_y <= INT_MAX)) (PreH6 : (gp_x <= INT_MAX)) (PreH7 : (b_y >= INT_MIN)) (PreH8 : (b_x >= INT_MIN)) (PreH9 : (a_y >= INT_MIN)) (PreH10 : (a_x >= INT_MIN)) (PreH11 : (gp_y >= INT_MIN)) (PreH12 : (gp_x >= INT_MIN)) (PreH13 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH14 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH15 : (point_in_bound (point_mk (b_x) (b_y)) )),
  ((( &( "cr" ) )) # Int  |->_)
  **  ((( &( "gp_x" ) )) # Int  |-> gp_x)
  **  ((( &( "gp_y" ) )) # Int  |-> gp_y)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (a_x <= point_bound) ”
.

Definition cmp_polar_partial_solve_wit_1_pure_split_goal_7 :=
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (b_y <= INT_MAX)) (PreH2 : (b_x <= INT_MAX)) (PreH3 : (a_y <= INT_MAX)) (PreH4 : (a_x <= INT_MAX)) (PreH5 : (gp_y <= INT_MAX)) (PreH6 : (gp_x <= INT_MAX)) (PreH7 : (b_y >= INT_MIN)) (PreH8 : (b_x >= INT_MIN)) (PreH9 : (a_y >= INT_MIN)) (PreH10 : (a_x >= INT_MIN)) (PreH11 : (gp_y >= INT_MIN)) (PreH12 : (gp_x >= INT_MIN)) (PreH13 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH14 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH15 : (point_in_bound (point_mk (b_x) (b_y)) )),
  ((( &( "cr" ) )) # Int  |->_)
  **  ((( &( "gp_x" ) )) # Int  |-> gp_x)
  **  ((( &( "gp_y" ) )) # Int  |-> gp_y)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ ((-point_bound) <= a_y) ”
.

Definition cmp_polar_partial_solve_wit_1_pure_split_goal_8 :=
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (b_y <= INT_MAX)) (PreH2 : (b_x <= INT_MAX)) (PreH3 : (a_y <= INT_MAX)) (PreH4 : (a_x <= INT_MAX)) (PreH5 : (gp_y <= INT_MAX)) (PreH6 : (gp_x <= INT_MAX)) (PreH7 : (b_y >= INT_MIN)) (PreH8 : (b_x >= INT_MIN)) (PreH9 : (a_y >= INT_MIN)) (PreH10 : (a_x >= INT_MIN)) (PreH11 : (gp_y >= INT_MIN)) (PreH12 : (gp_x >= INT_MIN)) (PreH13 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH14 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH15 : (point_in_bound (point_mk (b_x) (b_y)) )),
  ((( &( "cr" ) )) # Int  |->_)
  **  ((( &( "gp_x" ) )) # Int  |-> gp_x)
  **  ((( &( "gp_y" ) )) # Int  |-> gp_y)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (a_y <= point_bound) ”
.

Definition cmp_polar_partial_solve_wit_1_pure_split_goal_9 :=
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (b_y <= INT_MAX)) (PreH2 : (b_x <= INT_MAX)) (PreH3 : (a_y <= INT_MAX)) (PreH4 : (a_x <= INT_MAX)) (PreH5 : (gp_y <= INT_MAX)) (PreH6 : (gp_x <= INT_MAX)) (PreH7 : (b_y >= INT_MIN)) (PreH8 : (b_x >= INT_MIN)) (PreH9 : (a_y >= INT_MIN)) (PreH10 : (a_x >= INT_MIN)) (PreH11 : (gp_y >= INT_MIN)) (PreH12 : (gp_x >= INT_MIN)) (PreH13 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH14 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH15 : (point_in_bound (point_mk (b_x) (b_y)) )),
  ((( &( "cr" ) )) # Int  |->_)
  **  ((( &( "gp_x" ) )) # Int  |-> gp_x)
  **  ((( &( "gp_y" ) )) # Int  |-> gp_y)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ ((-point_bound) <= b_x) ”
.

Definition cmp_polar_partial_solve_wit_1_pure_split_goal_10 :=
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (b_y <= INT_MAX)) (PreH2 : (b_x <= INT_MAX)) (PreH3 : (a_y <= INT_MAX)) (PreH4 : (a_x <= INT_MAX)) (PreH5 : (gp_y <= INT_MAX)) (PreH6 : (gp_x <= INT_MAX)) (PreH7 : (b_y >= INT_MIN)) (PreH8 : (b_x >= INT_MIN)) (PreH9 : (a_y >= INT_MIN)) (PreH10 : (a_x >= INT_MIN)) (PreH11 : (gp_y >= INT_MIN)) (PreH12 : (gp_x >= INT_MIN)) (PreH13 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH14 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH15 : (point_in_bound (point_mk (b_x) (b_y)) )),
  ((( &( "cr" ) )) # Int  |->_)
  **  ((( &( "gp_x" ) )) # Int  |-> gp_x)
  **  ((( &( "gp_y" ) )) # Int  |-> gp_y)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (b_x <= point_bound) ”
.

Definition cmp_polar_partial_solve_wit_1_pure_split_goal_11 :=
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (b_y <= INT_MAX)) (PreH2 : (b_x <= INT_MAX)) (PreH3 : (a_y <= INT_MAX)) (PreH4 : (a_x <= INT_MAX)) (PreH5 : (gp_y <= INT_MAX)) (PreH6 : (gp_x <= INT_MAX)) (PreH7 : (b_y >= INT_MIN)) (PreH8 : (b_x >= INT_MIN)) (PreH9 : (a_y >= INT_MIN)) (PreH10 : (a_x >= INT_MIN)) (PreH11 : (gp_y >= INT_MIN)) (PreH12 : (gp_x >= INT_MIN)) (PreH13 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH14 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH15 : (point_in_bound (point_mk (b_x) (b_y)) )),
  ((( &( "cr" ) )) # Int  |->_)
  **  ((( &( "gp_x" ) )) # Int  |-> gp_x)
  **  ((( &( "gp_y" ) )) # Int  |-> gp_y)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ ((-point_bound) <= b_y) ”
.

Definition cmp_polar_partial_solve_wit_1_pure_split_goal_12 :=
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (b_y <= INT_MAX)) (PreH2 : (b_x <= INT_MAX)) (PreH3 : (a_y <= INT_MAX)) (PreH4 : (a_x <= INT_MAX)) (PreH5 : (gp_y <= INT_MAX)) (PreH6 : (gp_x <= INT_MAX)) (PreH7 : (b_y >= INT_MIN)) (PreH8 : (b_x >= INT_MIN)) (PreH9 : (a_y >= INT_MIN)) (PreH10 : (a_x >= INT_MIN)) (PreH11 : (gp_y >= INT_MIN)) (PreH12 : (gp_x >= INT_MIN)) (PreH13 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH14 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH15 : (point_in_bound (point_mk (b_x) (b_y)) )),
  ((( &( "cr" ) )) # Int  |->_)
  **  ((( &( "gp_x" ) )) # Int  |-> gp_x)
  **  ((( &( "gp_y" ) )) # Int  |-> gp_y)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (b_y <= point_bound) ”
.

Definition cmp_polar_partial_solve_wit_1_aux :=
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH2 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH3 : (point_in_bound (point_mk (b_x) (b_y)) )),
  TT && emp 
|--
  “ ((-point_bound) <= gp_x) ”
  &&  “ (gp_x <= point_bound) ”
  &&  “ ((-point_bound) <= gp_y) ”
  &&  “ (gp_y <= point_bound) ”
  &&  “ ((-point_bound) <= a_x) ”
  &&  “ (a_x <= point_bound) ”
  &&  “ ((-point_bound) <= a_y) ”
  &&  “ (a_y <= point_bound) ”
  &&  “ ((-point_bound) <= b_x) ”
  &&  “ (b_x <= point_bound) ”
  &&  “ ((-point_bound) <= b_y) ”
  &&  “ (b_y <= point_bound) ”
  &&  “ (point_in_bound (point_mk (gp_x) (gp_y)) ) ”
  &&  “ (point_in_bound (point_mk (a_x) (a_y)) ) ”
  &&  “ (point_in_bound (point_mk (b_x) (b_y)) ) ”
  &&  emp
.

Definition cmp_polar_partial_solve_wit_1 := cmp_polar_partial_solve_wit_1_pure -> cmp_polar_partial_solve_wit_1_aux.

Definition cmp_polar_partial_solve_wit_2 :=
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (mid: Z) (cr: Z)  (PreH1 : (mid >= 0)) (PreH2 : (mid <= 0)) (PreH3 : (mid = (point_at_mid ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y)))))) (PreH4 : (cr = (point_cross ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y)))))) (PreH5 : (cr >= 0)) (PreH6 : (cr <= 0)) (PreH7 : (point_colinear (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )) (PreH8 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH9 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH10 : (point_in_bound (point_mk (b_x) (b_y)) )),
  TT && emp 
|--
  “ (mid >= 0) ”
  &&  “ (mid <= 0) ”
  &&  “ (mid = (point_at_mid ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y))))) ”
  &&  “ (cr = (point_cross ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y))))) ”
  &&  “ (cr >= 0) ”
  &&  “ (cr <= 0) ”
  &&  “ (point_colinear (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) ) ”
  &&  “ (point_in_bound (point_mk (gp_x) (gp_y)) ) ”
  &&  “ (point_in_bound (point_mk (a_x) (a_y)) ) ”
  &&  “ (point_in_bound (point_mk (b_x) (b_y)) ) ”
  &&  emp
.

(*----- Function build_hull_from_sorted_tail -----*)

Definition build_hull_from_sorted_tail_safety_wit_1 :=
forall (pivot0: Point) (l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pivot: Z) (sorted_tail: Z) (tail_n: Z) (hull: Z)  (PreH1 : (1 <= tail_n)) (PreH2 : (tail_n < INT_MAX)) (PreH3 : (tail_n = ((@Zlength Point) (l)))) (PreH4 : (point_polar_sorted pivot0 l )) (PreH5 : (leftmost pivot0 ((@rev Point) (l)) )) (PreH6 : (point_in_bound pivot0 )) (PreH7 : (points_in_bound l )) (PreH8 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (empty_point_stack)) (build_hull (pivot0) (l)) X )),
  ((( &( "pivot" ) )) # Ptr  |-> pivot)
  **  ((( &( "sorted_tail" ) )) # Ptr  |-> sorted_tail)
  **  ((( &( "tail_n" ) )) # Int  |-> tail_n)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  (store_point pivot pivot0 )
  **  (PointArray.full sorted_tail tail_n l )
  **  (PointArray.undef_full hull (tail_n + 1 ) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition build_hull_from_sorted_tail_safety_wit_2 :=
forall (pivot0: Point) (l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pivot: Z) (sorted_tail: Z) (tail_n: Z) (hull: Z)  (PreH1 : (1 <= tail_n)) (PreH2 : (tail_n < INT_MAX)) (PreH3 : (tail_n = ((@Zlength Point) (l)))) (PreH4 : (point_polar_sorted pivot0 l )) (PreH5 : (leftmost pivot0 ((@rev Point) (l)) )) (PreH6 : (point_in_bound pivot0 )) (PreH7 : (points_in_bound l )) (PreH8 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (empty_point_stack)) (build_hull (pivot0) (l)) X )),
  ((&(((hull + (0 * sizeof( "Point" ))))  # "Point" ->ₛ "x")) # Int  |-> (point_x (pivot0)))
  **  (PointArray.undef_seg hull 1 (tail_n + 1 ) )
  **  ((&(((hull + (0 * sizeof( "Point" ))))  # "Point" ->ₛ "y")) # Int  |->_)
  **  ((&((pivot)  # "Point" ->ₛ "x")) # Int  |-> (point_x (pivot0)))
  **  ((&((pivot)  # "Point" ->ₛ "y")) # Int  |-> (point_y (pivot0)))
  **  ((( &( "pivot" ) )) # Ptr  |-> pivot)
  **  ((( &( "sorted_tail" ) )) # Ptr  |-> sorted_tail)
  **  ((( &( "tail_n" ) )) # Int  |-> tail_n)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  (PointArray.full sorted_tail tail_n l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition build_hull_from_sorted_tail_safety_wit_3 :=
forall (pivot0: Point) (l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pivot: Z) (sorted_tail: Z) (tail_n: Z) (hull: Z)  (PreH1 : (1 <= tail_n)) (PreH2 : (tail_n < INT_MAX)) (PreH3 : (tail_n = ((@Zlength Point) (l)))) (PreH4 : (point_polar_sorted pivot0 l )) (PreH5 : (leftmost pivot0 ((@rev Point) (l)) )) (PreH6 : (point_in_bound pivot0 )) (PreH7 : (points_in_bound l )) (PreH8 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (empty_point_stack)) (build_hull (pivot0) (l)) X )),
  ((( &( "top" ) )) # Int  |->_)
  **  ((&(((hull + (0 * sizeof( "Point" ))))  # "Point" ->ₛ "x")) # Int  |-> (point_x (pivot0)))
  **  (PointArray.undef_seg hull 1 (tail_n + 1 ) )
  **  ((&(((hull + (0 * sizeof( "Point" ))))  # "Point" ->ₛ "y")) # Int  |-> (point_y (pivot0)))
  **  ((&((pivot)  # "Point" ->ₛ "x")) # Int  |-> (point_x (pivot0)))
  **  ((&((pivot)  # "Point" ->ₛ "y")) # Int  |-> (point_y (pivot0)))
  **  ((( &( "pivot" ) )) # Ptr  |-> pivot)
  **  ((( &( "sorted_tail" ) )) # Ptr  |-> sorted_tail)
  **  ((( &( "tail_n" ) )) # Int  |-> tail_n)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  (PointArray.full sorted_tail tail_n l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition build_hull_from_sorted_tail_safety_wit_4 :=
forall (pivot0: Point) (l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pivot: Z) (sorted_tail: Z) (tail_n: Z) (hull: Z)  (PreH1 : (1 <= tail_n)) (PreH2 : (tail_n < INT_MAX)) (PreH3 : (tail_n = ((@Zlength Point) (l)))) (PreH4 : (point_polar_sorted pivot0 l )) (PreH5 : (leftmost pivot0 ((@rev Point) (l)) )) (PreH6 : (point_in_bound pivot0 )) (PreH7 : (points_in_bound l )) (PreH8 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (empty_point_stack)) (build_hull (pivot0) (l)) X )),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "top" ) )) # Int  |-> 0)
  **  ((&(((hull + (0 * sizeof( "Point" ))))  # "Point" ->ₛ "x")) # Int  |-> (point_x (pivot0)))
  **  (PointArray.undef_seg hull 1 (tail_n + 1 ) )
  **  ((&(((hull + (0 * sizeof( "Point" ))))  # "Point" ->ₛ "y")) # Int  |-> (point_y (pivot0)))
  **  ((&((pivot)  # "Point" ->ₛ "x")) # Int  |-> (point_x (pivot0)))
  **  ((&((pivot)  # "Point" ->ₛ "y")) # Int  |-> (point_y (pivot0)))
  **  ((( &( "pivot" ) )) # Ptr  |-> pivot)
  **  ((( &( "sorted_tail" ) )) # Ptr  |-> sorted_tail)
  **  ((( &( "tail_n" ) )) # Int  |-> tail_n)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  (PointArray.full sorted_tail tail_n l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition build_hull_from_sorted_tail_safety_wit_5 :=
forall (pivot0: Point) (l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pivot: Z) (sorted_tail: Z) (tail_n: Z) (hull: Z) (stk: (@list Point)) (i: Z) (top: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < tail_n)) (PreH3 : (top <= i)) (PreH4 : (0 <= tail_n)) (PreH5 : (tail_n < INT_MAX)) (PreH6 : (tail_n = ((@Zlength Point) (l)))) (PreH7 : ((top + 1 ) = ((@Zlength Point) (((@rev Point) (stk)))))) (PreH8 : (point_polar_sorted pivot0 l )) (PreH9 : (point_in_bound pivot0 )) (PreH10 : (points_in_bound l )) (PreH11 : (points_in_bound ((@rev Point) (stk)) )) (PreH12 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) (build_hull_c_step (l) (i)) X )),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "tail_n" ) )) # Int  |-> tail_n)
  **  ((( &( "top" ) )) # Int  |-> top)
  **  ((( &( "pivot" ) )) # Ptr  |-> pivot)
  **  ((( &( "sorted_tail" ) )) # Ptr  |-> sorted_tail)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  (store_point pivot pivot0 )
  **  (PointArray.full sorted_tail tail_n l )
  **  (PointArray.seg hull 0 (top + 1 ) ((@rev Point) (stk)) )
  **  (PointArray.undef_seg hull (top + 1 ) (tail_n + 1 ) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition build_hull_from_sorted_tail_safety_wit_6 :=
forall (pivot0: Point) (l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pivot: Z) (sorted_tail: Z) (tail_n: Z) (hull: Z) (stk: (@list Point)) (i: Z) (top: Z)  (PreH1 : (top >= 1)) (PreH2 : (0 <= i)) (PreH3 : (i < tail_n)) (PreH4 : (top <= i)) (PreH5 : (0 <= tail_n)) (PreH6 : (tail_n < INT_MAX)) (PreH7 : (tail_n = ((@Zlength Point) (l)))) (PreH8 : ((top + 1 ) = ((@Zlength Point) (((@rev Point) (stk)))))) (PreH9 : (point_polar_sorted pivot0 l )) (PreH10 : (point_in_bound pivot0 )) (PreH11 : (points_in_bound l )) (PreH12 : (points_in_bound ((@rev Point) (stk)) )) (PreH13 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) (build_hull_c_step (l) (i)) X )),
  (PointArray.seg hull 0 (top + 1 ) ((@rev Point) (stk)) )
  **  ((&((pivot)  # "Point" ->ₛ "y")) # Int  |-> (point_y (pivot0)))
  **  ((&((pivot)  # "Point" ->ₛ "x")) # Int  |-> (point_x (pivot0)))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "tail_n" ) )) # Int  |-> tail_n)
  **  ((( &( "top" ) )) # Int  |-> top)
  **  ((( &( "pivot" ) )) # Ptr  |-> pivot)
  **  ((( &( "sorted_tail" ) )) # Ptr  |-> sorted_tail)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  (PointArray.full sorted_tail tail_n l )
  **  (PointArray.undef_seg hull (top + 1 ) (tail_n + 1 ) )
|--
  “ ((top - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (top - 1 )) ”
.

Definition build_hull_from_sorted_tail_safety_wit_7 :=
forall (pivot0: Point) (l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pivot: Z) (sorted_tail: Z) (tail_n: Z) (hull: Z) (stk: (@list Point)) (i: Z) (top: Z)  (PreH1 : (top >= 1)) (PreH2 : (0 <= i)) (PreH3 : (i < tail_n)) (PreH4 : (top <= i)) (PreH5 : (0 <= tail_n)) (PreH6 : (tail_n < INT_MAX)) (PreH7 : (tail_n = ((@Zlength Point) (l)))) (PreH8 : ((top + 1 ) = ((@Zlength Point) (((@rev Point) (stk)))))) (PreH9 : (point_polar_sorted pivot0 l )) (PreH10 : (point_in_bound pivot0 )) (PreH11 : (points_in_bound l )) (PreH12 : (points_in_bound ((@rev Point) (stk)) )) (PreH13 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) (build_hull_c_step (l) (i)) X )),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "tail_n" ) )) # Int  |-> tail_n)
  **  ((( &( "top" ) )) # Int  |-> top)
  **  ((( &( "pivot" ) )) # Ptr  |-> pivot)
  **  ((( &( "sorted_tail" ) )) # Ptr  |-> sorted_tail)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  (store_point pivot pivot0 )
  **  (PointArray.full sorted_tail tail_n l )
  **  (PointArray.seg hull 0 (top + 1 ) ((@rev Point) (stk)) )
  **  (PointArray.undef_seg hull (top + 1 ) (tail_n + 1 ) )
|--
  “ ((top - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (top - 1 )) ”
.

Definition build_hull_from_sorted_tail_safety_wit_8 :=
forall (pivot0: Point) (l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pivot: Z) (sorted_tail: Z) (tail_n: Z) (hull: Z) (stk: (@list Point)) (i: Z) (top: Z)  (PreH1 : (top >= 1)) (PreH2 : (0 <= i)) (PreH3 : (i < tail_n)) (PreH4 : (top <= i)) (PreH5 : (0 <= tail_n)) (PreH6 : (tail_n < INT_MAX)) (PreH7 : (tail_n = ((@Zlength Point) (l)))) (PreH8 : ((top + 1 ) = ((@Zlength Point) (((@rev Point) (stk)))))) (PreH9 : (point_polar_sorted pivot0 l )) (PreH10 : (point_in_bound pivot0 )) (PreH11 : (points_in_bound l )) (PreH12 : (points_in_bound ((@rev Point) (stk)) )) (PreH13 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) (build_hull_c_step (l) (i)) X )),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "tail_n" ) )) # Int  |-> tail_n)
  **  ((( &( "top" ) )) # Int  |-> top)
  **  ((( &( "pivot" ) )) # Ptr  |-> pivot)
  **  ((( &( "sorted_tail" ) )) # Ptr  |-> sorted_tail)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  (store_point pivot pivot0 )
  **  (PointArray.full sorted_tail tail_n l )
  **  (PointArray.seg hull 0 (top + 1 ) ((@rev Point) (stk)) )
  **  (PointArray.undef_seg hull (top + 1 ) (tail_n + 1 ) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition build_hull_from_sorted_tail_safety_wit_9 :=
forall (pivot0: Point) (l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pivot: Z) (sorted_tail: Z) (tail_n: Z) (hull: Z) (stk: (@list Point)) (i: Z) (top: Z)  (PreH1 : (top >= 1)) (PreH2 : (0 <= i)) (PreH3 : (i < tail_n)) (PreH4 : (top <= i)) (PreH5 : (0 <= tail_n)) (PreH6 : (tail_n < INT_MAX)) (PreH7 : (tail_n = ((@Zlength Point) (l)))) (PreH8 : ((top + 1 ) = ((@Zlength Point) (((@rev Point) (stk)))))) (PreH9 : (point_polar_sorted pivot0 l )) (PreH10 : (point_in_bound pivot0 )) (PreH11 : (points_in_bound l )) (PreH12 : (points_in_bound ((@rev Point) (stk)) )) (PreH13 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) (build_hull_c_step (l) (i)) X )),
  (PointArray.seg hull 0 (top + 1 ) ((@rev Point) (stk)) )
  **  ((&((pivot)  # "Point" ->ₛ "y")) # Int  |-> (point_y (pivot0)))
  **  ((&((pivot)  # "Point" ->ₛ "x")) # Int  |-> (point_x (pivot0)))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "tail_n" ) )) # Int  |-> tail_n)
  **  ((( &( "top" ) )) # Int  |-> top)
  **  ((( &( "pivot" ) )) # Ptr  |-> pivot)
  **  ((( &( "sorted_tail" ) )) # Ptr  |-> sorted_tail)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  (PointArray.full sorted_tail tail_n l )
  **  (PointArray.undef_seg hull (top + 1 ) (tail_n + 1 ) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition build_hull_from_sorted_tail_safety_wit_10 :=
forall (pivot0: Point) (l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pivot: Z) (sorted_tail: Z) (tail_n: Z) (hull: Z) (stk: (@list Point)) (i: Z) (top: Z) (retval: Z)  `(Inhabited Point) (PreH1 : (retval = (point_cross_by_value ((point_x ((Znth ((top - 1 ) - 0 ) ((@rev Point) (stk)) inhabitant)))) ((point_y ((Znth ((top - 1 ) - 0 ) ((@rev Point) (stk)) inhabitant)))) ((point_x ((Znth (top - 0 ) ((@rev Point) (stk)) inhabitant)))) ((point_y ((Znth (top - 0 ) ((@rev Point) (stk)) inhabitant)))) ((point_x ((Znth i l inhabitant)))) ((point_y ((Znth i l inhabitant))))))) (PreH2 : (top >= 1)) (PreH3 : (0 <= i)) (PreH4 : (i < tail_n)) (PreH5 : (top <= i)) (PreH6 : (0 <= tail_n)) (PreH7 : (tail_n < INT_MAX)) (PreH8 : (tail_n = ((@Zlength Point) (l)))) (PreH9 : ((top + 1 ) = ((@Zlength Point) (((@rev Point) (stk)))))) (PreH10 : (point_polar_sorted pivot0 l )) (PreH11 : (point_in_bound pivot0 )) (PreH12 : (points_in_bound l )) (PreH13 : (points_in_bound ((@rev Point) (stk)) )) (PreH14 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) (build_hull_c_step (l) (i)) X )),
  (PointArray.full sorted_tail tail_n l )
  **  (PointArray.seg hull 0 (top + 1 ) ((@rev Point) (stk)) )
  **  ((&((pivot)  # "Point" ->ₛ "y")) # Int  |-> (point_y (pivot0)))
  **  ((&((pivot)  # "Point" ->ₛ "x")) # Int  |-> (point_x (pivot0)))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "tail_n" ) )) # Int  |-> tail_n)
  **  ((( &( "top" ) )) # Int  |-> top)
  **  ((( &( "pivot" ) )) # Ptr  |-> pivot)
  **  ((( &( "sorted_tail" ) )) # Ptr  |-> sorted_tail)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  (PointArray.undef_seg hull (top + 1 ) (tail_n + 1 ) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition build_hull_from_sorted_tail_safety_wit_11 :=
forall (pivot0: Point) (l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pivot: Z) (sorted_tail: Z) (tail_n: Z) (hull: Z) (stk: (@list Point)) (i: Z) (top: Z) (retval: Z)  `(Inhabited Point) (PreH1 : (retval <= 0)) (PreH2 : (retval = (point_cross_by_value ((point_x ((Znth ((top - 1 ) - 0 ) ((@rev Point) (stk)) inhabitant)))) ((point_y ((Znth ((top - 1 ) - 0 ) ((@rev Point) (stk)) inhabitant)))) ((point_x ((Znth (top - 0 ) ((@rev Point) (stk)) inhabitant)))) ((point_y ((Znth (top - 0 ) ((@rev Point) (stk)) inhabitant)))) ((point_x ((Znth i l inhabitant)))) ((point_y ((Znth i l inhabitant))))))) (PreH3 : (top >= 1)) (PreH4 : (0 <= i)) (PreH5 : (i < tail_n)) (PreH6 : (top <= i)) (PreH7 : (0 <= tail_n)) (PreH8 : (tail_n < INT_MAX)) (PreH9 : (tail_n = ((@Zlength Point) (l)))) (PreH10 : ((top + 1 ) = ((@Zlength Point) (((@rev Point) (stk)))))) (PreH11 : (point_polar_sorted pivot0 l )) (PreH12 : (point_in_bound pivot0 )) (PreH13 : (points_in_bound l )) (PreH14 : (points_in_bound ((@rev Point) (stk)) )) (PreH15 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) (build_hull_c_step (l) (i)) X )),
  (PointArray.full sorted_tail tail_n l )
  **  (PointArray.seg hull 0 (top + 1 ) ((@rev Point) (stk)) )
  **  ((&((pivot)  # "Point" ->ₛ "y")) # Int  |-> (point_y (pivot0)))
  **  ((&((pivot)  # "Point" ->ₛ "x")) # Int  |-> (point_x (pivot0)))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "tail_n" ) )) # Int  |-> tail_n)
  **  ((( &( "top" ) )) # Int  |-> top)
  **  ((( &( "pivot" ) )) # Ptr  |-> pivot)
  **  ((( &( "sorted_tail" ) )) # Ptr  |-> sorted_tail)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  (PointArray.undef_seg hull (top + 1 ) (tail_n + 1 ) )
|--
  “ ((top - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (top - 1 )) ”
.

Definition build_hull_from_sorted_tail_safety_wit_12 :=
forall (pivot0: Point) (l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pivot: Z) (sorted_tail: Z) (tail_n: Z) (hull: Z) (stk: (@list Point)) (i: Z) (top: Z) (retval: Z)  `(Inhabited Point) (PreH1 : (retval <= 0)) (PreH2 : (retval = (point_cross_by_value ((point_x ((Znth ((top - 1 ) - 0 ) ((@rev Point) (stk)) inhabitant)))) ((point_y ((Znth ((top - 1 ) - 0 ) ((@rev Point) (stk)) inhabitant)))) ((point_x ((Znth (top - 0 ) ((@rev Point) (stk)) inhabitant)))) ((point_y ((Znth (top - 0 ) ((@rev Point) (stk)) inhabitant)))) ((point_x ((Znth i l inhabitant)))) ((point_y ((Znth i l inhabitant))))))) (PreH3 : (top >= 1)) (PreH4 : (0 <= i)) (PreH5 : (i < tail_n)) (PreH6 : (top <= i)) (PreH7 : (0 <= tail_n)) (PreH8 : (tail_n < INT_MAX)) (PreH9 : (tail_n = ((@Zlength Point) (l)))) (PreH10 : ((top + 1 ) = ((@Zlength Point) (((@rev Point) (stk)))))) (PreH11 : (point_polar_sorted pivot0 l )) (PreH12 : (point_in_bound pivot0 )) (PreH13 : (points_in_bound l )) (PreH14 : (points_in_bound ((@rev Point) (stk)) )) (PreH15 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) (build_hull_c_step (l) (i)) X )),
  (PointArray.full sorted_tail tail_n l )
  **  (PointArray.seg hull 0 (top + 1 ) ((@rev Point) (stk)) )
  **  ((&((pivot)  # "Point" ->ₛ "y")) # Int  |-> (point_y (pivot0)))
  **  ((&((pivot)  # "Point" ->ₛ "x")) # Int  |-> (point_x (pivot0)))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "tail_n" ) )) # Int  |-> tail_n)
  **  ((( &( "top" ) )) # Int  |-> top)
  **  ((( &( "pivot" ) )) # Ptr  |-> pivot)
  **  ((( &( "sorted_tail" ) )) # Ptr  |-> sorted_tail)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  (PointArray.undef_seg hull (top + 1 ) (tail_n + 1 ) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition build_hull_from_sorted_tail_safety_wit_13 :=
forall (pivot0: Point) (l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pivot: Z) (sorted_tail: Z) (tail_n: Z) (hull: Z) (stk: (@list Point)) (i: Z) (top: Z)  (PreH1 : (top < 1)) (PreH2 : (0 <= i)) (PreH3 : (i < tail_n)) (PreH4 : (top <= i)) (PreH5 : (0 <= tail_n)) (PreH6 : (tail_n < INT_MAX)) (PreH7 : (tail_n = ((@Zlength Point) (l)))) (PreH8 : ((top + 1 ) = ((@Zlength Point) (((@rev Point) (stk)))))) (PreH9 : (point_polar_sorted pivot0 l )) (PreH10 : (point_in_bound pivot0 )) (PreH11 : (points_in_bound l )) (PreH12 : (points_in_bound ((@rev Point) (stk)) )) (PreH13 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) (build_hull_c_step (l) (i)) X )),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "tail_n" ) )) # Int  |-> tail_n)
  **  ((( &( "top" ) )) # Int  |-> top)
  **  ((( &( "pivot" ) )) # Ptr  |-> pivot)
  **  ((( &( "sorted_tail" ) )) # Ptr  |-> sorted_tail)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  (store_point pivot pivot0 )
  **  (PointArray.full sorted_tail tail_n l )
  **  (PointArray.seg hull 0 (top + 1 ) ((@rev Point) (stk)) )
  **  (PointArray.undef_seg hull (top + 1 ) (tail_n + 1 ) )
|--
  “ ((top + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (top + 1 )) ”
.

Definition build_hull_from_sorted_tail_safety_wit_14 :=
forall (pivot0: Point) (l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pivot: Z) (sorted_tail: Z) (tail_n: Z) (hull: Z) (stk: (@list Point)) (i: Z) (top: Z)  (PreH1 : (top < 1)) (PreH2 : (0 <= i)) (PreH3 : (i < tail_n)) (PreH4 : (top <= i)) (PreH5 : (0 <= tail_n)) (PreH6 : (tail_n < INT_MAX)) (PreH7 : (tail_n = ((@Zlength Point) (l)))) (PreH8 : ((top + 1 ) = ((@Zlength Point) (((@rev Point) (stk)))))) (PreH9 : (point_polar_sorted pivot0 l )) (PreH10 : (point_in_bound pivot0 )) (PreH11 : (points_in_bound l )) (PreH12 : (points_in_bound ((@rev Point) (stk)) )) (PreH13 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) (build_hull_c_step (l) (i)) X )),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "tail_n" ) )) # Int  |-> tail_n)
  **  ((( &( "top" ) )) # Int  |-> top)
  **  ((( &( "pivot" ) )) # Ptr  |-> pivot)
  **  ((( &( "sorted_tail" ) )) # Ptr  |-> sorted_tail)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  (store_point pivot pivot0 )
  **  (PointArray.full sorted_tail tail_n l )
  **  (PointArray.seg hull 0 (top + 1 ) ((@rev Point) (stk)) )
  **  (PointArray.undef_seg hull (top + 1 ) (tail_n + 1 ) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition build_hull_from_sorted_tail_safety_wit_15 :=
forall (pivot0: Point) (l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pivot: Z) (sorted_tail: Z) (tail_n: Z) (hull: Z) (stk: (@list Point)) (i: Z) (top: Z) (retval: Z)  `(Inhabited Point) (PreH1 : (retval > 0)) (PreH2 : (retval = (point_cross_by_value ((point_x ((Znth ((top - 1 ) - 0 ) ((@rev Point) (stk)) inhabitant)))) ((point_y ((Znth ((top - 1 ) - 0 ) ((@rev Point) (stk)) inhabitant)))) ((point_x ((Znth (top - 0 ) ((@rev Point) (stk)) inhabitant)))) ((point_y ((Znth (top - 0 ) ((@rev Point) (stk)) inhabitant)))) ((point_x ((Znth i l inhabitant)))) ((point_y ((Znth i l inhabitant))))))) (PreH3 : (top >= 1)) (PreH4 : (0 <= i)) (PreH5 : (i < tail_n)) (PreH6 : (top <= i)) (PreH7 : (0 <= tail_n)) (PreH8 : (tail_n < INT_MAX)) (PreH9 : (tail_n = ((@Zlength Point) (l)))) (PreH10 : ((top + 1 ) = ((@Zlength Point) (((@rev Point) (stk)))))) (PreH11 : (point_polar_sorted pivot0 l )) (PreH12 : (point_in_bound pivot0 )) (PreH13 : (points_in_bound l )) (PreH14 : (points_in_bound ((@rev Point) (stk)) )) (PreH15 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) (build_hull_c_step (l) (i)) X )),
  (PointArray.full sorted_tail tail_n l )
  **  (PointArray.seg hull 0 (top + 1 ) ((@rev Point) (stk)) )
  **  ((&((pivot)  # "Point" ->ₛ "y")) # Int  |-> (point_y (pivot0)))
  **  ((&((pivot)  # "Point" ->ₛ "x")) # Int  |-> (point_x (pivot0)))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "tail_n" ) )) # Int  |-> tail_n)
  **  ((( &( "top" ) )) # Int  |-> top)
  **  ((( &( "pivot" ) )) # Ptr  |-> pivot)
  **  ((( &( "sorted_tail" ) )) # Ptr  |-> sorted_tail)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  (PointArray.undef_seg hull (top + 1 ) (tail_n + 1 ) )
|--
  “ ((top + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (top + 1 )) ”
.

Definition build_hull_from_sorted_tail_safety_wit_16 :=
forall (pivot0: Point) (l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pivot: Z) (sorted_tail: Z) (tail_n: Z) (hull: Z) (stk: (@list Point)) (i: Z) (top: Z) (retval: Z)  `(Inhabited Point) (PreH1 : (retval > 0)) (PreH2 : (retval = (point_cross_by_value ((point_x ((Znth ((top - 1 ) - 0 ) ((@rev Point) (stk)) inhabitant)))) ((point_y ((Znth ((top - 1 ) - 0 ) ((@rev Point) (stk)) inhabitant)))) ((point_x ((Znth (top - 0 ) ((@rev Point) (stk)) inhabitant)))) ((point_y ((Znth (top - 0 ) ((@rev Point) (stk)) inhabitant)))) ((point_x ((Znth i l inhabitant)))) ((point_y ((Znth i l inhabitant))))))) (PreH3 : (top >= 1)) (PreH4 : (0 <= i)) (PreH5 : (i < tail_n)) (PreH6 : (top <= i)) (PreH7 : (0 <= tail_n)) (PreH8 : (tail_n < INT_MAX)) (PreH9 : (tail_n = ((@Zlength Point) (l)))) (PreH10 : ((top + 1 ) = ((@Zlength Point) (((@rev Point) (stk)))))) (PreH11 : (point_polar_sorted pivot0 l )) (PreH12 : (point_in_bound pivot0 )) (PreH13 : (points_in_bound l )) (PreH14 : (points_in_bound ((@rev Point) (stk)) )) (PreH15 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) (build_hull_c_step (l) (i)) X )),
  (PointArray.full sorted_tail tail_n l )
  **  (PointArray.seg hull 0 (top + 1 ) ((@rev Point) (stk)) )
  **  ((&((pivot)  # "Point" ->ₛ "y")) # Int  |-> (point_y (pivot0)))
  **  ((&((pivot)  # "Point" ->ₛ "x")) # Int  |-> (point_x (pivot0)))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "tail_n" ) )) # Int  |-> tail_n)
  **  ((( &( "top" ) )) # Int  |-> top)
  **  ((( &( "pivot" ) )) # Ptr  |-> pivot)
  **  ((( &( "sorted_tail" ) )) # Ptr  |-> sorted_tail)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  (PointArray.undef_seg hull (top + 1 ) (tail_n + 1 ) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition build_hull_from_sorted_tail_safety_wit_17 :=
forall (pivot0: Point) (l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pivot: Z) (sorted_tail: Z) (tail_n: Z) (hull: Z) (stk: (@list Point)) (i: Z) (top: Z)  `(Inhabited Point) (PreH1 : (top < 1)) (PreH2 : (0 <= i)) (PreH3 : (i < tail_n)) (PreH4 : (top <= i)) (PreH5 : (0 <= tail_n)) (PreH6 : (tail_n < INT_MAX)) (PreH7 : (tail_n = ((@Zlength Point) (l)))) (PreH8 : ((top + 1 ) = ((@Zlength Point) (((@rev Point) (stk)))))) (PreH9 : (point_polar_sorted pivot0 l )) (PreH10 : (point_in_bound pivot0 )) (PreH11 : (points_in_bound l )) (PreH12 : (points_in_bound ((@rev Point) (stk)) )) (PreH13 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) (build_hull_c_step (l) (i)) X )),
  (PointArray.full sorted_tail tail_n l )
  **  ((&(((hull + ((top + 1 ) * sizeof( "Point" ))))  # "Point" ->ₛ "x")) # Int  |-> (point_x ((Znth i l inhabitant))))
  **  (PointArray.undef_seg hull ((top + 1 ) + 1 ) (tail_n + 1 ) )
  **  ((&(((hull + ((top + 1 ) * sizeof( "Point" ))))  # "Point" ->ₛ "y")) # Int  |-> (point_y ((Znth i l inhabitant))))
  **  ((&((pivot)  # "Point" ->ₛ "y")) # Int  |-> (point_y (pivot0)))
  **  ((&((pivot)  # "Point" ->ₛ "x")) # Int  |-> (point_x (pivot0)))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "tail_n" ) )) # Int  |-> tail_n)
  **  ((( &( "top" ) )) # Int  |-> (top + 1 ))
  **  ((( &( "pivot" ) )) # Ptr  |-> pivot)
  **  ((( &( "sorted_tail" ) )) # Ptr  |-> sorted_tail)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  (PointArray.seg hull 0 (top + 1 ) ((@rev Point) (stk)) )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition build_hull_from_sorted_tail_safety_wit_18 :=
forall (pivot0: Point) (l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pivot: Z) (sorted_tail: Z) (tail_n: Z) (hull: Z) (stk: (@list Point)) (i: Z) (top: Z)  `(Inhabited Point) (PreH1 : (top < 1)) (PreH2 : (0 <= i)) (PreH3 : (i < tail_n)) (PreH4 : (top <= i)) (PreH5 : (0 <= tail_n)) (PreH6 : (tail_n < INT_MAX)) (PreH7 : (tail_n = ((@Zlength Point) (l)))) (PreH8 : ((top + 1 ) = ((@Zlength Point) (((@rev Point) (stk)))))) (PreH9 : (point_polar_sorted pivot0 l )) (PreH10 : (point_in_bound pivot0 )) (PreH11 : (points_in_bound l )) (PreH12 : (points_in_bound ((@rev Point) (stk)) )) (PreH13 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) (build_hull_c_step (l) (i)) X )),
  (PointArray.full sorted_tail tail_n l )
  **  ((&(((hull + ((top + 1 ) * sizeof( "Point" ))))  # "Point" ->ₛ "x")) # Int  |-> (point_x ((Znth i l inhabitant))))
  **  (PointArray.undef_seg hull ((top + 1 ) + 1 ) (tail_n + 1 ) )
  **  ((&(((hull + ((top + 1 ) * sizeof( "Point" ))))  # "Point" ->ₛ "y")) # Int  |-> (point_y ((Znth i l inhabitant))))
  **  ((&((pivot)  # "Point" ->ₛ "y")) # Int  |-> (point_y (pivot0)))
  **  ((&((pivot)  # "Point" ->ₛ "x")) # Int  |-> (point_x (pivot0)))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "tail_n" ) )) # Int  |-> tail_n)
  **  ((( &( "top" ) )) # Int  |-> (top + 1 ))
  **  ((( &( "pivot" ) )) # Ptr  |-> pivot)
  **  ((( &( "sorted_tail" ) )) # Ptr  |-> sorted_tail)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  (PointArray.seg hull 0 (top + 1 ) ((@rev Point) (stk)) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition build_hull_from_sorted_tail_safety_wit_19 :=
forall (pivot0: Point) (l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pivot: Z) (sorted_tail: Z) (tail_n: Z) (hull: Z) (stk: (@list Point)) (i: Z) (top: Z) (retval: Z)  `(Inhabited Point) (PreH1 : (retval > 0)) (PreH2 : (retval = (point_cross_by_value ((point_x ((Znth ((top - 1 ) - 0 ) ((@rev Point) (stk)) inhabitant)))) ((point_y ((Znth ((top - 1 ) - 0 ) ((@rev Point) (stk)) inhabitant)))) ((point_x ((Znth (top - 0 ) ((@rev Point) (stk)) inhabitant)))) ((point_y ((Znth (top - 0 ) ((@rev Point) (stk)) inhabitant)))) ((point_x ((Znth i l inhabitant)))) ((point_y ((Znth i l inhabitant))))))) (PreH3 : (top >= 1)) (PreH4 : (0 <= i)) (PreH5 : (i < tail_n)) (PreH6 : (top <= i)) (PreH7 : (0 <= tail_n)) (PreH8 : (tail_n < INT_MAX)) (PreH9 : (tail_n = ((@Zlength Point) (l)))) (PreH10 : ((top + 1 ) = ((@Zlength Point) (((@rev Point) (stk)))))) (PreH11 : (point_polar_sorted pivot0 l )) (PreH12 : (point_in_bound pivot0 )) (PreH13 : (points_in_bound l )) (PreH14 : (points_in_bound ((@rev Point) (stk)) )) (PreH15 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) (build_hull_c_step (l) (i)) X )),
  (PointArray.full sorted_tail tail_n l )
  **  ((&(((hull + ((top + 1 ) * sizeof( "Point" ))))  # "Point" ->ₛ "x")) # Int  |-> (point_x ((Znth i l inhabitant))))
  **  (PointArray.undef_seg hull ((top + 1 ) + 1 ) (tail_n + 1 ) )
  **  ((&(((hull + ((top + 1 ) * sizeof( "Point" ))))  # "Point" ->ₛ "y")) # Int  |-> (point_y ((Znth i l inhabitant))))
  **  (PointArray.seg hull 0 (top + 1 ) ((@rev Point) (stk)) )
  **  ((&((pivot)  # "Point" ->ₛ "y")) # Int  |-> (point_y (pivot0)))
  **  ((&((pivot)  # "Point" ->ₛ "x")) # Int  |-> (point_x (pivot0)))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "tail_n" ) )) # Int  |-> tail_n)
  **  ((( &( "top" ) )) # Int  |-> (top + 1 ))
  **  ((( &( "pivot" ) )) # Ptr  |-> pivot)
  **  ((( &( "sorted_tail" ) )) # Ptr  |-> sorted_tail)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition build_hull_from_sorted_tail_safety_wit_20 :=
forall (pivot0: Point) (l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pivot: Z) (sorted_tail: Z) (tail_n: Z) (hull: Z) (stk: (@list Point)) (i: Z) (top: Z) (retval: Z)  `(Inhabited Point) (PreH1 : (retval > 0)) (PreH2 : (retval = (point_cross_by_value ((point_x ((Znth ((top - 1 ) - 0 ) ((@rev Point) (stk)) inhabitant)))) ((point_y ((Znth ((top - 1 ) - 0 ) ((@rev Point) (stk)) inhabitant)))) ((point_x ((Znth (top - 0 ) ((@rev Point) (stk)) inhabitant)))) ((point_y ((Znth (top - 0 ) ((@rev Point) (stk)) inhabitant)))) ((point_x ((Znth i l inhabitant)))) ((point_y ((Znth i l inhabitant))))))) (PreH3 : (top >= 1)) (PreH4 : (0 <= i)) (PreH5 : (i < tail_n)) (PreH6 : (top <= i)) (PreH7 : (0 <= tail_n)) (PreH8 : (tail_n < INT_MAX)) (PreH9 : (tail_n = ((@Zlength Point) (l)))) (PreH10 : ((top + 1 ) = ((@Zlength Point) (((@rev Point) (stk)))))) (PreH11 : (point_polar_sorted pivot0 l )) (PreH12 : (point_in_bound pivot0 )) (PreH13 : (points_in_bound l )) (PreH14 : (points_in_bound ((@rev Point) (stk)) )) (PreH15 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) (build_hull_c_step (l) (i)) X )),
  (PointArray.full sorted_tail tail_n l )
  **  ((&(((hull + ((top + 1 ) * sizeof( "Point" ))))  # "Point" ->ₛ "x")) # Int  |-> (point_x ((Znth i l inhabitant))))
  **  (PointArray.undef_seg hull ((top + 1 ) + 1 ) (tail_n + 1 ) )
  **  ((&(((hull + ((top + 1 ) * sizeof( "Point" ))))  # "Point" ->ₛ "y")) # Int  |-> (point_y ((Znth i l inhabitant))))
  **  (PointArray.seg hull 0 (top + 1 ) ((@rev Point) (stk)) )
  **  ((&((pivot)  # "Point" ->ₛ "y")) # Int  |-> (point_y (pivot0)))
  **  ((&((pivot)  # "Point" ->ₛ "x")) # Int  |-> (point_x (pivot0)))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "tail_n" ) )) # Int  |-> tail_n)
  **  ((( &( "top" ) )) # Int  |-> (top + 1 ))
  **  ((( &( "pivot" ) )) # Ptr  |-> pivot)
  **  ((( &( "sorted_tail" ) )) # Ptr  |-> sorted_tail)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition build_hull_from_sorted_tail_safety_wit_21 :=
forall (pivot0: Point) (l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pivot: Z) (sorted_tail: Z) (tail_n: Z) (hull: Z) (stk: (@list Point)) (i: Z) (top: Z)  (PreH1 : (i >= tail_n)) (PreH2 : (0 <= i)) (PreH3 : (i <= tail_n)) (PreH4 : (top <= i)) (PreH5 : (0 <= tail_n)) (PreH6 : (tail_n < INT_MAX)) (PreH7 : (tail_n = ((@Zlength Point) (l)))) (PreH8 : ((top + 1 ) = ((@Zlength Point) (((@rev Point) (stk)))))) (PreH9 : (point_polar_sorted pivot0 l )) (PreH10 : (point_in_bound pivot0 )) (PreH11 : (points_in_bound l )) (PreH12 : (points_in_bound ((@rev Point) (stk)) )) (PreH13 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) (build_hull_c_iter (l) (i)) X )),
  ((( &( "tail_n" ) )) # Int  |-> tail_n)
  **  ((( &( "top" ) )) # Int  |-> top)
  **  ((( &( "pivot" ) )) # Ptr  |-> pivot)
  **  ((( &( "sorted_tail" ) )) # Ptr  |-> sorted_tail)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  (store_point pivot pivot0 )
  **  (PointArray.full sorted_tail tail_n l )
  **  (PointArray.seg hull 0 (top + 1 ) ((@rev Point) (stk)) )
  **  (PointArray.undef_seg hull (top + 1 ) (tail_n + 1 ) )
|--
  “ ((top + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (top + 1 )) ”
.

Definition build_hull_from_sorted_tail_safety_wit_22 :=
forall (pivot0: Point) (l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pivot: Z) (sorted_tail: Z) (tail_n: Z) (hull: Z) (stk: (@list Point)) (i: Z) (top: Z)  (PreH1 : (i >= tail_n)) (PreH2 : (0 <= i)) (PreH3 : (i <= tail_n)) (PreH4 : (top <= i)) (PreH5 : (0 <= tail_n)) (PreH6 : (tail_n < INT_MAX)) (PreH7 : (tail_n = ((@Zlength Point) (l)))) (PreH8 : ((top + 1 ) = ((@Zlength Point) (((@rev Point) (stk)))))) (PreH9 : (point_polar_sorted pivot0 l )) (PreH10 : (point_in_bound pivot0 )) (PreH11 : (points_in_bound l )) (PreH12 : (points_in_bound ((@rev Point) (stk)) )) (PreH13 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) (build_hull_c_iter (l) (i)) X )),
  ((( &( "tail_n" ) )) # Int  |-> tail_n)
  **  ((( &( "top" ) )) # Int  |-> top)
  **  ((( &( "pivot" ) )) # Ptr  |-> pivot)
  **  ((( &( "sorted_tail" ) )) # Ptr  |-> sorted_tail)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  (store_point pivot pivot0 )
  **  (PointArray.full sorted_tail tail_n l )
  **  (PointArray.seg hull 0 (top + 1 ) ((@rev Point) (stk)) )
  **  (PointArray.undef_seg hull (top + 1 ) (tail_n + 1 ) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition build_hull_from_sorted_tail_entail_wit_1 :=
(
forall (pivot0: Point) (l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pivot: Z) (sorted_tail: Z) (tail_n: Z) (hull: Z)  (PreH1 : (1 <= tail_n)) (PreH2 : (tail_n < INT_MAX)) (PreH3 : (tail_n = ((@Zlength Point) (l)))) (PreH4 : (point_polar_sorted pivot0 l )) (PreH5 : (leftmost pivot0 ((@rev Point) (l)) )) (PreH6 : (point_in_bound pivot0 )) (PreH7 : (points_in_bound l )) (PreH8 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (empty_point_stack)) (build_hull (pivot0) (l)) X )),
  ((&(((hull + (0 * sizeof( "Point" ))))  # "Point" ->ₛ "x")) # Int  |-> (point_x (pivot0)))
  **  (PointArray.undef_seg hull 1 (tail_n + 1 ) )
  **  ((&(((hull + (0 * sizeof( "Point" ))))  # "Point" ->ₛ "y")) # Int  |-> (point_y (pivot0)))
  **  ((&((pivot)  # "Point" ->ₛ "x")) # Int  |-> (point_x (pivot0)))
  **  ((&((pivot)  # "Point" ->ₛ "y")) # Int  |-> (point_y (pivot0)))
  **  (PointArray.full sorted_tail tail_n l )
|--
  EX (stk: (@list Point)) ,
  “ (0 <= 0) ”
  &&  “ (0 <= tail_n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= tail_n) ”
  &&  “ (tail_n < INT_MAX) ”
  &&  “ (tail_n = ((@Zlength Point) (l))) ”
  &&  “ ((0 + 1 ) = ((@Zlength Point) (((@rev Point) (stk))))) ”
  &&  “ (point_polar_sorted pivot0 l ) ”
  &&  “ (point_in_bound pivot0 ) ”
  &&  “ (points_in_bound l ) ”
  &&  “ (points_in_bound ((@rev Point) (stk)) ) ”
  &&  “ ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) (build_hull_c_iter (l) (0)) X ) ”
  &&  (store_point pivot pivot0 )
  **  (PointArray.full sorted_tail tail_n l )
  **  (PointArray.seg hull 0 (0 + 1 ) ((@rev Point) (stk)) )
  **  (PointArray.undef_seg hull (0 + 1 ) (tail_n + 1 ) )
) \/
(
forall (pivot0: Point) (l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pivot: Z) (tail_n: Z) (hull: Z)  (PreH1 : ((point_y (pivot0)) <= INT_MAX)) (PreH2 : ((point_x (pivot0)) <= INT_MAX)) (PreH3 : ((point_y (pivot0)) >= INT_MIN)) (PreH4 : ((point_x (pivot0)) >= INT_MIN)) (PreH5 : (1 <= tail_n)) (PreH6 : (tail_n < INT_MAX)) (PreH7 : (tail_n = ((@Zlength Point) (l)))) (PreH8 : (point_polar_sorted pivot0 l )) (PreH9 : (leftmost pivot0 ((@rev Point) (l)) )) (PreH10 : (point_in_bound pivot0 )) (PreH11 : (points_in_bound l )) (PreH12 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (empty_point_stack)) (build_hull (pivot0) (l)) X )),
  ((&(((hull + (0 * sizeof( "Point" ))))  # "Point" ->ₛ "x")) # Int  |-> (point_x (pivot0)))
  **  (PointArray.undef_seg hull 1 (tail_n + 1 ) )
  **  ((&(((hull + (0 * sizeof( "Point" ))))  # "Point" ->ₛ "y")) # Int  |-> (point_y (pivot0)))
  **  ((&((pivot)  # "Point" ->ₛ "x")) # Int  |-> (point_x (pivot0)))
  **  ((&((pivot)  # "Point" ->ₛ "y")) # Int  |-> (point_y (pivot0)))
|--
  EX (stk: (@list Point)) ,
  “ (0 <= 0) ”
  &&  “ (0 <= tail_n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= tail_n) ”
  &&  “ (tail_n < INT_MAX) ”
  &&  “ (tail_n = ((@Zlength Point) (l))) ”
  &&  “ ((0 + 1 ) = ((@Zlength Point) (((@rev Point) (stk))))) ”
  &&  “ (point_polar_sorted pivot0 l ) ”
  &&  “ (point_in_bound pivot0 ) ”
  &&  “ (points_in_bound l ) ”
  &&  “ (points_in_bound ((@rev Point) (stk)) ) ”
  &&  “ ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) (build_hull_c_iter (l) (0)) X ) ”
  &&  (store_point pivot pivot0 )
  **  (PointArray.seg hull 0 (0 + 1 ) ((@rev Point) (stk)) )
  **  (PointArray.undef_seg hull (0 + 1 ) (tail_n + 1 ) )
).

Definition build_hull_from_sorted_tail_entail_wit_2 :=
(
forall (pivot0: Point) (l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pivot: Z) (sorted_tail: Z) (tail_n: Z) (hull: Z) (stk: (@list Point)) (i: Z) (top: Z)  (PreH1 : (i < tail_n)) (PreH2 : (0 <= i)) (PreH3 : (i <= tail_n)) (PreH4 : (top <= i)) (PreH5 : (0 <= tail_n)) (PreH6 : (tail_n < INT_MAX)) (PreH7 : (tail_n = ((@Zlength Point) (l)))) (PreH8 : ((top + 1 ) = ((@Zlength Point) (((@rev Point) (stk)))))) (PreH9 : (point_polar_sorted pivot0 l )) (PreH10 : (point_in_bound pivot0 )) (PreH11 : (points_in_bound l )) (PreH12 : (points_in_bound ((@rev Point) (stk)) )) (PreH13 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) (build_hull_c_iter (l) (i)) X )),
  (store_point pivot pivot0 )
  **  (PointArray.full sorted_tail tail_n l )
  **  (PointArray.seg hull 0 (top + 1 ) ((@rev Point) (stk)) )
  **  (PointArray.undef_seg hull (top + 1 ) (tail_n + 1 ) )
|--
  EX (stk_2: (@list Point)) ,
  “ (0 <= i) ”
  &&  “ (i < tail_n) ”
  &&  “ (top <= i) ”
  &&  “ (0 <= tail_n) ”
  &&  “ (tail_n < INT_MAX) ”
  &&  “ (tail_n = ((@Zlength Point) (l))) ”
  &&  “ ((top + 1 ) = ((@Zlength Point) (((@rev Point) (stk_2))))) ”
  &&  “ (point_polar_sorted pivot0 l ) ”
  &&  “ (point_in_bound pivot0 ) ”
  &&  “ (points_in_bound l ) ”
  &&  “ (points_in_bound ((@rev Point) (stk_2)) ) ”
  &&  “ ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk_2)) (build_hull_c_step (l) (i)) X ) ”
  &&  (store_point pivot pivot0 )
  **  (PointArray.full sorted_tail tail_n l )
  **  (PointArray.seg hull 0 (top + 1 ) ((@rev Point) (stk_2)) )
  **  (PointArray.undef_seg hull (top + 1 ) (tail_n + 1 ) )
) \/
(
forall (pivot0: Point) (l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (tail_n: Z) (stk: (@list Point)) (i: Z) (top: Z)  (PreH1 : (i < tail_n)) (PreH2 : (0 <= i)) (PreH3 : (i <= tail_n)) (PreH4 : (top <= i)) (PreH5 : (0 <= tail_n)) (PreH6 : (tail_n < INT_MAX)) (PreH7 : (tail_n = ((@Zlength Point) (l)))) (PreH8 : ((top + 1 ) = ((@Zlength Point) (((@rev Point) (stk)))))) (PreH9 : (point_polar_sorted pivot0 l )) (PreH10 : (point_in_bound pivot0 )) (PreH11 : (points_in_bound l )) (PreH12 : (points_in_bound ((@rev Point) (stk)) )) (PreH13 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) (build_hull_c_iter (l) (i)) X )),
  TT && emp 
|--
  “ ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) (build_hull_c_step (l) (i)) X ) ”
  &&  emp
).

Definition build_hull_from_sorted_tail_entail_wit_2_split_goal_1 :=
forall (pivot0: Point) (l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (tail_n: Z) (stk: (@list Point)) (i: Z) (top: Z)  (PreH1 : (i < tail_n)) (PreH2 : (0 <= i)) (PreH3 : (i <= tail_n)) (PreH4 : (top <= i)) (PreH5 : (0 <= tail_n)) (PreH6 : (tail_n < INT_MAX)) (PreH7 : (tail_n = ((@Zlength Point) (l)))) (PreH8 : ((top + 1 ) = ((@Zlength Point) (((@rev Point) (stk)))))) (PreH9 : (point_polar_sorted pivot0 l )) (PreH10 : (point_in_bound pivot0 )) (PreH11 : (points_in_bound l )) (PreH12 : (points_in_bound ((@rev Point) (stk)) )) (PreH13 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) (build_hull_c_iter (l) (i)) X )),
  ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) (build_hull_c_step (l) (i)) X )
.

Definition build_hull_from_sorted_tail_entail_wit_3 :=
(
forall (pivot0: Point) (l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pivot: Z) (sorted_tail: Z) (tail_n: Z) (hull: Z) (stk: (@list Point)) (i: Z) (top: Z) (retval: Z)  `(Inhabited Point) (PreH1 : (retval <= 0)) (PreH2 : (retval = (point_cross_by_value ((point_x ((Znth ((top - 1 ) - 0 ) ((@rev Point) (stk)) inhabitant)))) ((point_y ((Znth ((top - 1 ) - 0 ) ((@rev Point) (stk)) inhabitant)))) ((point_x ((Znth (top - 0 ) ((@rev Point) (stk)) inhabitant)))) ((point_y ((Znth (top - 0 ) ((@rev Point) (stk)) inhabitant)))) ((point_x ((Znth i l inhabitant)))) ((point_y ((Znth i l inhabitant))))))) (PreH3 : (top >= 1)) (PreH4 : (0 <= i)) (PreH5 : (i < tail_n)) (PreH6 : (top <= i)) (PreH7 : (0 <= tail_n)) (PreH8 : (tail_n < INT_MAX)) (PreH9 : (tail_n = ((@Zlength Point) (l)))) (PreH10 : ((top + 1 ) = ((@Zlength Point) (((@rev Point) (stk)))))) (PreH11 : (point_polar_sorted pivot0 l )) (PreH12 : (point_in_bound pivot0 )) (PreH13 : (points_in_bound l )) (PreH14 : (points_in_bound ((@rev Point) (stk)) )) (PreH15 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) (build_hull_c_step (l) (i)) X )),
  (PointArray.full sorted_tail tail_n l )
  **  (PointArray.seg hull 0 (top + 1 ) ((@rev Point) (stk)) )
  **  ((&((pivot)  # "Point" ->ₛ "y")) # Int  |-> (point_y (pivot0)))
  **  ((&((pivot)  # "Point" ->ₛ "x")) # Int  |-> (point_x (pivot0)))
  **  (PointArray.undef_seg hull (top + 1 ) (tail_n + 1 ) )
|--
  EX (stk_2: (@list Point)) ,
  “ (0 <= i) ”
  &&  “ (i < tail_n) ”
  &&  “ ((top - 1 ) <= i) ”
  &&  “ (0 <= tail_n) ”
  &&  “ (tail_n < INT_MAX) ”
  &&  “ (tail_n = ((@Zlength Point) (l))) ”
  &&  “ (((top - 1 ) + 1 ) = ((@Zlength Point) (((@rev Point) (stk_2))))) ”
  &&  “ (point_polar_sorted pivot0 l ) ”
  &&  “ (point_in_bound pivot0 ) ”
  &&  “ (points_in_bound l ) ”
  &&  “ (points_in_bound ((@rev Point) (stk_2)) ) ”
  &&  “ ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk_2)) (build_hull_c_step (l) (i)) X ) ”
  &&  (store_point pivot pivot0 )
  **  (PointArray.full sorted_tail tail_n l )
  **  (PointArray.seg hull 0 ((top - 1 ) + 1 ) ((@rev Point) (stk_2)) )
  **  (PointArray.undef_seg hull ((top - 1 ) + 1 ) (tail_n + 1 ) )
) \/
(
forall (pivot0: Point) (l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pivot: Z) (tail_n: Z) (hull: Z) (stk: (@list Point)) (i: Z) (top: Z) (retval: Z)  `(Inhabited Point) (PreH1 : ((point_x (pivot0)) <= INT_MAX)) (PreH2 : ((point_y (pivot0)) <= INT_MAX)) (PreH3 : ((point_x (pivot0)) >= INT_MIN)) (PreH4 : ((point_y (pivot0)) >= INT_MIN)) (PreH5 : (retval <= 0)) (PreH6 : (retval = (point_cross_by_value ((point_x ((Znth ((top - 1 ) - 0 ) ((@rev Point) (stk)) inhabitant)))) ((point_y ((Znth ((top - 1 ) - 0 ) ((@rev Point) (stk)) inhabitant)))) ((point_x ((Znth (top - 0 ) ((@rev Point) (stk)) inhabitant)))) ((point_y ((Znth (top - 0 ) ((@rev Point) (stk)) inhabitant)))) ((point_x ((Znth i l inhabitant)))) ((point_y ((Znth i l inhabitant))))))) (PreH7 : (top >= 1)) (PreH8 : (0 <= i)) (PreH9 : (i < tail_n)) (PreH10 : (top <= i)) (PreH11 : (0 <= tail_n)) (PreH12 : (tail_n < INT_MAX)) (PreH13 : (tail_n = ((@Zlength Point) (l)))) (PreH14 : ((top + 1 ) = ((@Zlength Point) (((@rev Point) (stk)))))) (PreH15 : (point_polar_sorted pivot0 l )) (PreH16 : (point_in_bound pivot0 )) (PreH17 : (points_in_bound l )) (PreH18 : (points_in_bound ((@rev Point) (stk)) )) (PreH19 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) (build_hull_c_step (l) (i)) X )),
  (PointArray.seg hull 0 (top + 1 ) ((@rev Point) (stk)) )
  **  ((&((pivot)  # "Point" ->ₛ "y")) # Int  |-> (point_y (pivot0)))
  **  ((&((pivot)  # "Point" ->ₛ "x")) # Int  |-> (point_x (pivot0)))
  **  (PointArray.undef_seg hull (top + 1 ) (tail_n + 1 ) )
|--
  EX (stk_2: (@list Point)) ,
  “ (0 <= i) ”
  &&  “ (i < tail_n) ”
  &&  “ ((top - 1 ) <= i) ”
  &&  “ (0 <= tail_n) ”
  &&  “ (tail_n < INT_MAX) ”
  &&  “ (tail_n = ((@Zlength Point) (l))) ”
  &&  “ (((top - 1 ) + 1 ) = ((@Zlength Point) (((@rev Point) (stk_2))))) ”
  &&  “ (point_polar_sorted pivot0 l ) ”
  &&  “ (point_in_bound pivot0 ) ”
  &&  “ (points_in_bound l ) ”
  &&  “ (points_in_bound ((@rev Point) (stk_2)) ) ”
  &&  “ ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk_2)) (build_hull_c_step (l) (i)) X ) ”
  &&  (store_point pivot pivot0 )
  **  (PointArray.seg hull 0 ((top - 1 ) + 1 ) ((@rev Point) (stk_2)) )
  **  (PointArray.undef_seg hull ((top - 1 ) + 1 ) (tail_n + 1 ) )
).

Definition build_hull_from_sorted_tail_entail_wit_4_1 :=
(
forall (pivot0: Point) (l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pivot: Z) (sorted_tail: Z) (tail_n: Z) (hull: Z) (stk: (@list Point)) (i: Z) (top: Z)  `(Inhabited Point) (PreH1 : (top < 1)) (PreH2 : (0 <= i)) (PreH3 : (i < tail_n)) (PreH4 : (top <= i)) (PreH5 : (0 <= tail_n)) (PreH6 : (tail_n < INT_MAX)) (PreH7 : (tail_n = ((@Zlength Point) (l)))) (PreH8 : ((top + 1 ) = ((@Zlength Point) (((@rev Point) (stk)))))) (PreH9 : (point_polar_sorted pivot0 l )) (PreH10 : (point_in_bound pivot0 )) (PreH11 : (points_in_bound l )) (PreH12 : (points_in_bound ((@rev Point) (stk)) )) (PreH13 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) (build_hull_c_step (l) (i)) X )),
  (PointArray.full sorted_tail tail_n l )
  **  ((&(((hull + ((top + 1 ) * sizeof( "Point" ))))  # "Point" ->ₛ "x")) # Int  |-> (point_x ((Znth i l inhabitant))))
  **  (PointArray.undef_seg hull ((top + 1 ) + 1 ) (tail_n + 1 ) )
  **  ((&(((hull + ((top + 1 ) * sizeof( "Point" ))))  # "Point" ->ₛ "y")) # Int  |-> (point_y ((Znth i l inhabitant))))
  **  ((&((pivot)  # "Point" ->ₛ "y")) # Int  |-> (point_y (pivot0)))
  **  ((&((pivot)  # "Point" ->ₛ "x")) # Int  |-> (point_x (pivot0)))
  **  (PointArray.seg hull 0 (top + 1 ) ((@rev Point) (stk)) )
|--
  EX (stk_2: (@list Point)) ,
  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= tail_n) ”
  &&  “ ((top + 1 ) <= (i + 1 )) ”
  &&  “ (0 <= tail_n) ”
  &&  “ (tail_n < INT_MAX) ”
  &&  “ (tail_n = ((@Zlength Point) (l))) ”
  &&  “ (((top + 1 ) + 1 ) = ((@Zlength Point) (((@rev Point) (stk_2))))) ”
  &&  “ (point_polar_sorted pivot0 l ) ”
  &&  “ (point_in_bound pivot0 ) ”
  &&  “ (points_in_bound l ) ”
  &&  “ (points_in_bound ((@rev Point) (stk_2)) ) ”
  &&  “ ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk_2)) (build_hull_c_iter (l) ((i + 1 ))) X ) ”
  &&  (store_point pivot pivot0 )
  **  (PointArray.full sorted_tail tail_n l )
  **  (PointArray.seg hull 0 ((top + 1 ) + 1 ) ((@rev Point) (stk_2)) )
  **  (PointArray.undef_seg hull ((top + 1 ) + 1 ) (tail_n + 1 ) )
) \/
(
forall (pivot0: Point) (l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pivot: Z) (tail_n: Z) (hull: Z) (stk: (@list Point)) (i: Z) (top: Z)  `(Inhabited Point) (PreH1 : ((point_x (pivot0)) <= INT_MAX)) (PreH2 : ((point_y (pivot0)) <= INT_MAX)) (PreH3 : ((point_y ((Znth i l inhabitant))) <= INT_MAX)) (PreH4 : ((point_x ((Znth i l inhabitant))) <= INT_MAX)) (PreH5 : ((point_x (pivot0)) >= INT_MIN)) (PreH6 : ((point_y (pivot0)) >= INT_MIN)) (PreH7 : ((point_y ((Znth i l inhabitant))) >= INT_MIN)) (PreH8 : ((point_x ((Znth i l inhabitant))) >= INT_MIN)) (PreH9 : (top < 1)) (PreH10 : (0 <= i)) (PreH11 : (i < tail_n)) (PreH12 : (top <= i)) (PreH13 : (0 <= tail_n)) (PreH14 : (tail_n < INT_MAX)) (PreH15 : (tail_n = ((@Zlength Point) (l)))) (PreH16 : ((top + 1 ) = ((@Zlength Point) (((@rev Point) (stk)))))) (PreH17 : (point_polar_sorted pivot0 l )) (PreH18 : (point_in_bound pivot0 )) (PreH19 : (points_in_bound l )) (PreH20 : (points_in_bound ((@rev Point) (stk)) )) (PreH21 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) (build_hull_c_step (l) (i)) X )),
  ((&(((hull + ((top + 1 ) * sizeof( "Point" ))))  # "Point" ->ₛ "x")) # Int  |-> (point_x ((Znth i l inhabitant))))
  **  (PointArray.undef_seg hull ((top + 1 ) + 1 ) (tail_n + 1 ) )
  **  ((&(((hull + ((top + 1 ) * sizeof( "Point" ))))  # "Point" ->ₛ "y")) # Int  |-> (point_y ((Znth i l inhabitant))))
  **  ((&((pivot)  # "Point" ->ₛ "y")) # Int  |-> (point_y (pivot0)))
  **  ((&((pivot)  # "Point" ->ₛ "x")) # Int  |-> (point_x (pivot0)))
  **  (PointArray.seg hull 0 (top + 1 ) ((@rev Point) (stk)) )
|--
  EX (stk_2: (@list Point)) ,
  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= tail_n) ”
  &&  “ ((top + 1 ) <= (i + 1 )) ”
  &&  “ (0 <= tail_n) ”
  &&  “ (tail_n < INT_MAX) ”
  &&  “ (tail_n = ((@Zlength Point) (l))) ”
  &&  “ (((top + 1 ) + 1 ) = ((@Zlength Point) (((@rev Point) (stk_2))))) ”
  &&  “ (point_polar_sorted pivot0 l ) ”
  &&  “ (point_in_bound pivot0 ) ”
  &&  “ (points_in_bound l ) ”
  &&  “ (points_in_bound ((@rev Point) (stk_2)) ) ”
  &&  “ ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk_2)) (build_hull_c_iter (l) ((i + 1 ))) X ) ”
  &&  (store_point pivot pivot0 )
  **  (PointArray.seg hull 0 ((top + 1 ) + 1 ) ((@rev Point) (stk_2)) )
  **  (PointArray.undef_seg hull ((top + 1 ) + 1 ) (tail_n + 1 ) )
).

Definition build_hull_from_sorted_tail_entail_wit_4_2 :=
(
forall (pivot0: Point) (l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pivot: Z) (sorted_tail: Z) (tail_n: Z) (hull: Z) (stk: (@list Point)) (i: Z) (top: Z) (retval: Z)  `(Inhabited Point) (PreH1 : (retval > 0)) (PreH2 : (retval = (point_cross_by_value ((point_x ((Znth ((top - 1 ) - 0 ) ((@rev Point) (stk)) inhabitant)))) ((point_y ((Znth ((top - 1 ) - 0 ) ((@rev Point) (stk)) inhabitant)))) ((point_x ((Znth (top - 0 ) ((@rev Point) (stk)) inhabitant)))) ((point_y ((Znth (top - 0 ) ((@rev Point) (stk)) inhabitant)))) ((point_x ((Znth i l inhabitant)))) ((point_y ((Znth i l inhabitant))))))) (PreH3 : (top >= 1)) (PreH4 : (0 <= i)) (PreH5 : (i < tail_n)) (PreH6 : (top <= i)) (PreH7 : (0 <= tail_n)) (PreH8 : (tail_n < INT_MAX)) (PreH9 : (tail_n = ((@Zlength Point) (l)))) (PreH10 : ((top + 1 ) = ((@Zlength Point) (((@rev Point) (stk)))))) (PreH11 : (point_polar_sorted pivot0 l )) (PreH12 : (point_in_bound pivot0 )) (PreH13 : (points_in_bound l )) (PreH14 : (points_in_bound ((@rev Point) (stk)) )) (PreH15 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) (build_hull_c_step (l) (i)) X )),
  (PointArray.full sorted_tail tail_n l )
  **  ((&(((hull + ((top + 1 ) * sizeof( "Point" ))))  # "Point" ->ₛ "x")) # Int  |-> (point_x ((Znth i l inhabitant))))
  **  (PointArray.undef_seg hull ((top + 1 ) + 1 ) (tail_n + 1 ) )
  **  ((&(((hull + ((top + 1 ) * sizeof( "Point" ))))  # "Point" ->ₛ "y")) # Int  |-> (point_y ((Znth i l inhabitant))))
  **  (PointArray.seg hull 0 (top + 1 ) ((@rev Point) (stk)) )
  **  ((&((pivot)  # "Point" ->ₛ "y")) # Int  |-> (point_y (pivot0)))
  **  ((&((pivot)  # "Point" ->ₛ "x")) # Int  |-> (point_x (pivot0)))
|--
  EX (stk_2: (@list Point)) ,
  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= tail_n) ”
  &&  “ ((top + 1 ) <= (i + 1 )) ”
  &&  “ (0 <= tail_n) ”
  &&  “ (tail_n < INT_MAX) ”
  &&  “ (tail_n = ((@Zlength Point) (l))) ”
  &&  “ (((top + 1 ) + 1 ) = ((@Zlength Point) (((@rev Point) (stk_2))))) ”
  &&  “ (point_polar_sorted pivot0 l ) ”
  &&  “ (point_in_bound pivot0 ) ”
  &&  “ (points_in_bound l ) ”
  &&  “ (points_in_bound ((@rev Point) (stk_2)) ) ”
  &&  “ ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk_2)) (build_hull_c_iter (l) ((i + 1 ))) X ) ”
  &&  (store_point pivot pivot0 )
  **  (PointArray.full sorted_tail tail_n l )
  **  (PointArray.seg hull 0 ((top + 1 ) + 1 ) ((@rev Point) (stk_2)) )
  **  (PointArray.undef_seg hull ((top + 1 ) + 1 ) (tail_n + 1 ) )
) \/
(
forall (pivot0: Point) (l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pivot: Z) (tail_n: Z) (hull: Z) (stk: (@list Point)) (i: Z) (top: Z) (retval: Z)  `(Inhabited Point) (PreH1 : ((point_x (pivot0)) <= INT_MAX)) (PreH2 : ((point_y (pivot0)) <= INT_MAX)) (PreH3 : ((point_y ((Znth i l inhabitant))) <= INT_MAX)) (PreH4 : ((point_x ((Znth i l inhabitant))) <= INT_MAX)) (PreH5 : ((point_x (pivot0)) >= INT_MIN)) (PreH6 : ((point_y (pivot0)) >= INT_MIN)) (PreH7 : ((point_y ((Znth i l inhabitant))) >= INT_MIN)) (PreH8 : ((point_x ((Znth i l inhabitant))) >= INT_MIN)) (PreH9 : (retval > 0)) (PreH10 : (retval = (point_cross_by_value ((point_x ((Znth ((top - 1 ) - 0 ) ((@rev Point) (stk)) inhabitant)))) ((point_y ((Znth ((top - 1 ) - 0 ) ((@rev Point) (stk)) inhabitant)))) ((point_x ((Znth (top - 0 ) ((@rev Point) (stk)) inhabitant)))) ((point_y ((Znth (top - 0 ) ((@rev Point) (stk)) inhabitant)))) ((point_x ((Znth i l inhabitant)))) ((point_y ((Znth i l inhabitant))))))) (PreH11 : (top >= 1)) (PreH12 : (0 <= i)) (PreH13 : (i < tail_n)) (PreH14 : (top <= i)) (PreH15 : (0 <= tail_n)) (PreH16 : (tail_n < INT_MAX)) (PreH17 : (tail_n = ((@Zlength Point) (l)))) (PreH18 : ((top + 1 ) = ((@Zlength Point) (((@rev Point) (stk)))))) (PreH19 : (point_polar_sorted pivot0 l )) (PreH20 : (point_in_bound pivot0 )) (PreH21 : (points_in_bound l )) (PreH22 : (points_in_bound ((@rev Point) (stk)) )) (PreH23 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) (build_hull_c_step (l) (i)) X )),
  ((&(((hull + ((top + 1 ) * sizeof( "Point" ))))  # "Point" ->ₛ "x")) # Int  |-> (point_x ((Znth i l inhabitant))))
  **  (PointArray.undef_seg hull ((top + 1 ) + 1 ) (tail_n + 1 ) )
  **  ((&(((hull + ((top + 1 ) * sizeof( "Point" ))))  # "Point" ->ₛ "y")) # Int  |-> (point_y ((Znth i l inhabitant))))
  **  (PointArray.seg hull 0 (top + 1 ) ((@rev Point) (stk)) )
  **  ((&((pivot)  # "Point" ->ₛ "y")) # Int  |-> (point_y (pivot0)))
  **  ((&((pivot)  # "Point" ->ₛ "x")) # Int  |-> (point_x (pivot0)))
|--
  EX (stk_2: (@list Point)) ,
  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= tail_n) ”
  &&  “ ((top + 1 ) <= (i + 1 )) ”
  &&  “ (0 <= tail_n) ”
  &&  “ (tail_n < INT_MAX) ”
  &&  “ (tail_n = ((@Zlength Point) (l))) ”
  &&  “ (((top + 1 ) + 1 ) = ((@Zlength Point) (((@rev Point) (stk_2))))) ”
  &&  “ (point_polar_sorted pivot0 l ) ”
  &&  “ (point_in_bound pivot0 ) ”
  &&  “ (points_in_bound l ) ”
  &&  “ (points_in_bound ((@rev Point) (stk_2)) ) ”
  &&  “ ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk_2)) (build_hull_c_iter (l) ((i + 1 ))) X ) ”
  &&  (store_point pivot pivot0 )
  **  (PointArray.seg hull 0 ((top + 1 ) + 1 ) ((@rev Point) (stk_2)) )
  **  (PointArray.undef_seg hull ((top + 1 ) + 1 ) (tail_n + 1 ) )
).

Definition build_hull_from_sorted_tail_return_wit_1 :=
(
forall (pivot0: Point) (l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pivot: Z) (sorted_tail: Z) (tail_n: Z) (hull: Z) (stk: (@list Point)) (i: Z) (top: Z)  (PreH1 : (i >= tail_n)) (PreH2 : (0 <= i)) (PreH3 : (i <= tail_n)) (PreH4 : (top <= i)) (PreH5 : (0 <= tail_n)) (PreH6 : (tail_n < INT_MAX)) (PreH7 : (tail_n = ((@Zlength Point) (l)))) (PreH8 : ((top + 1 ) = ((@Zlength Point) (((@rev Point) (stk)))))) (PreH9 : (point_polar_sorted pivot0 l )) (PreH10 : (point_in_bound pivot0 )) (PreH11 : (points_in_bound l )) (PreH12 : (points_in_bound ((@rev Point) (stk)) )) (PreH13 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) (build_hull_c_iter (l) (i)) X )),
  (store_point pivot pivot0 )
  **  (PointArray.full sorted_tail tail_n l )
  **  (PointArray.seg hull 0 (top + 1 ) ((@rev Point) (stk)) )
  **  (PointArray.undef_seg hull (top + 1 ) (tail_n + 1 ) )
|--
  EX (stk_2: (@list Point)) ,
  “ ((top + 1 ) = ((@Zlength Point) (((@rev Point) (stk_2))))) ”
  &&  “ (point_in_bound pivot0 ) ”
  &&  “ (points_in_bound l ) ”
  &&  “ (points_in_bound ((@rev Point) (stk_2)) ) ”
  &&  “ ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk_2)) ((@Monad.ret ( StateRelMonad.M  (@list Point)) _ unit) (tt)) X ) ”
  &&  (store_point pivot pivot0 )
  **  (PointArray.full sorted_tail tail_n l )
  **  (PointArray.seg hull 0 (top + 1 ) ((@rev Point) (stk_2)) )
  **  (PointArray.undef_seg hull (top + 1 ) (tail_n + 1 ) )
) \/
(
forall (pivot0: Point) (l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (tail_n: Z) (stk: (@list Point)) (i: Z) (top: Z)  (PreH1 : (i >= tail_n)) (PreH2 : (0 <= i)) (PreH3 : (i <= tail_n)) (PreH4 : (top <= i)) (PreH5 : (0 <= tail_n)) (PreH6 : (tail_n < INT_MAX)) (PreH7 : (tail_n = ((@Zlength Point) (l)))) (PreH8 : ((top + 1 ) = ((@Zlength Point) (((@rev Point) (stk)))))) (PreH9 : (point_polar_sorted pivot0 l )) (PreH10 : (point_in_bound pivot0 )) (PreH11 : (points_in_bound l )) (PreH12 : (points_in_bound ((@rev Point) (stk)) )) (PreH13 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) (build_hull_c_iter (l) (i)) X )),
  TT && emp 
|--
  “ ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) ((@Monad.ret ( StateRelMonad.M  (@list Point)) _ unit) (tt)) X ) ”
  &&  emp
).

Definition build_hull_from_sorted_tail_return_wit_1_split_goal_1 :=
forall (pivot0: Point) (l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (tail_n: Z) (stk: (@list Point)) (i: Z) (top: Z)  (PreH1 : (i >= tail_n)) (PreH2 : (0 <= i)) (PreH3 : (i <= tail_n)) (PreH4 : (top <= i)) (PreH5 : (0 <= tail_n)) (PreH6 : (tail_n < INT_MAX)) (PreH7 : (tail_n = ((@Zlength Point) (l)))) (PreH8 : ((top + 1 ) = ((@Zlength Point) (((@rev Point) (stk)))))) (PreH9 : (point_polar_sorted pivot0 l )) (PreH10 : (point_in_bound pivot0 )) (PreH11 : (points_in_bound l )) (PreH12 : (points_in_bound ((@rev Point) (stk)) )) (PreH13 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) (build_hull_c_iter (l) (i)) X )),
  ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) ((@Monad.ret ( StateRelMonad.M  (@list Point)) _ unit) (tt)) X )
.

Definition build_hull_from_sorted_tail_partial_solve_wit_1 :=
forall (pivot0: Point) (l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pivot: Z) (sorted_tail: Z) (tail_n: Z) (hull: Z)  (PreH1 : (1 <= tail_n)) (PreH2 : (tail_n < INT_MAX)) (PreH3 : (tail_n = ((@Zlength Point) (l)))) (PreH4 : (point_polar_sorted pivot0 l )) (PreH5 : (leftmost pivot0 ((@rev Point) (l)) )) (PreH6 : (point_in_bound pivot0 )) (PreH7 : (points_in_bound l )) (PreH8 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (empty_point_stack)) (build_hull (pivot0) (l)) X )),
  (store_point pivot pivot0 )
  **  (PointArray.full sorted_tail tail_n l )
  **  (PointArray.undef_full hull (tail_n + 1 ) )
|--
  “ (1 <= tail_n) ”
  &&  “ (tail_n < INT_MAX) ”
  &&  “ (tail_n = ((@Zlength Point) (l))) ”
  &&  “ (point_polar_sorted pivot0 l ) ”
  &&  “ (leftmost pivot0 ((@rev Point) (l)) ) ”
  &&  “ (point_in_bound pivot0 ) ”
  &&  “ (points_in_bound l ) ”
  &&  “ ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (empty_point_stack)) (build_hull (pivot0) (l)) X ) ”
  &&  ((&((pivot)  # "Point" ->ₛ "x")) # Int  |-> (point_x (pivot0)))
  **  ((&((pivot)  # "Point" ->ₛ "y")) # Int  |-> (point_y (pivot0)))
  **  (PointArray.full sorted_tail tail_n l )
  **  (PointArray.undef_full hull (tail_n + 1 ) )
.

Definition build_hull_from_sorted_tail_partial_solve_wit_2 :=
forall (pivot0: Point) (l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pivot: Z) (sorted_tail: Z) (tail_n: Z) (hull: Z)  (PreH1 : (1 <= tail_n)) (PreH2 : (tail_n < INT_MAX)) (PreH3 : (tail_n = ((@Zlength Point) (l)))) (PreH4 : (point_polar_sorted pivot0 l )) (PreH5 : (leftmost pivot0 ((@rev Point) (l)) )) (PreH6 : (point_in_bound pivot0 )) (PreH7 : (points_in_bound l )) (PreH8 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (empty_point_stack)) (build_hull (pivot0) (l)) X )),
  ((&((pivot)  # "Point" ->ₛ "x")) # Int  |-> (point_x (pivot0)))
  **  ((&((pivot)  # "Point" ->ₛ "y")) # Int  |-> (point_y (pivot0)))
  **  (PointArray.full sorted_tail tail_n l )
  **  (PointArray.undef_full hull (tail_n + 1 ) )
|--
  “ (1 <= tail_n) ”
  &&  “ (tail_n < INT_MAX) ”
  &&  “ (tail_n = ((@Zlength Point) (l))) ”
  &&  “ (point_polar_sorted pivot0 l ) ”
  &&  “ (leftmost pivot0 ((@rev Point) (l)) ) ”
  &&  “ (point_in_bound pivot0 ) ”
  &&  “ (points_in_bound l ) ”
  &&  “ ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (empty_point_stack)) (build_hull (pivot0) (l)) X ) ”
  &&  ((&(((hull + (0 * sizeof( "Point" ))))  # "Point" ->ₛ "x")) # Int  |->_)
  **  (PointArray.undef_seg hull 1 (tail_n + 1 ) )
  **  ((&(((hull + (0 * sizeof( "Point" ))))  # "Point" ->ₛ "y")) # Int  |->_)
  **  ((&((pivot)  # "Point" ->ₛ "x")) # Int  |-> (point_x (pivot0)))
  **  ((&((pivot)  # "Point" ->ₛ "y")) # Int  |-> (point_y (pivot0)))
  **  (PointArray.full sorted_tail tail_n l )
.

Definition build_hull_from_sorted_tail_partial_solve_wit_3 :=
forall (pivot0: Point) (l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pivot: Z) (sorted_tail: Z) (tail_n: Z) (hull: Z) (stk: (@list Point)) (i: Z) (top: Z)  `(Inhabited Point) (PreH1 : (top >= 1)) (PreH2 : (0 <= i)) (PreH3 : (i < tail_n)) (PreH4 : (top <= i)) (PreH5 : (0 <= tail_n)) (PreH6 : (tail_n < INT_MAX)) (PreH7 : (tail_n = ((@Zlength Point) (l)))) (PreH8 : ((top + 1 ) = ((@Zlength Point) (((@rev Point) (stk)))))) (PreH9 : (point_polar_sorted pivot0 l )) (PreH10 : (point_in_bound pivot0 )) (PreH11 : (points_in_bound l )) (PreH12 : (points_in_bound ((@rev Point) (stk)) )) (PreH13 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) (build_hull_c_step (l) (i)) X )),
  (store_point pivot pivot0 )
  **  (PointArray.full sorted_tail tail_n l )
  **  (PointArray.seg hull 0 (top + 1 ) ((@rev Point) (stk)) )
  **  (PointArray.undef_seg hull (top + 1 ) (tail_n + 1 ) )
|--
  “ (top >= 1) ”
  &&  “ (0 <= i) ”
  &&  “ (i < tail_n) ”
  &&  “ (top <= i) ”
  &&  “ (0 <= tail_n) ”
  &&  “ (tail_n < INT_MAX) ”
  &&  “ (tail_n = ((@Zlength Point) (l))) ”
  &&  “ ((top + 1 ) = ((@Zlength Point) (((@rev Point) (stk))))) ”
  &&  “ (point_polar_sorted pivot0 l ) ”
  &&  “ (point_in_bound pivot0 ) ”
  &&  “ (points_in_bound l ) ”
  &&  “ (points_in_bound ((@rev Point) (stk)) ) ”
  &&  “ ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) (build_hull_c_step (l) (i)) X ) ”
  &&  ((&(((hull + ((top - 1 ) * sizeof( "Point" ))))  # "Point" ->ₛ "x")) # Int  |-> (point_x ((Znth ((top - 1 ) - 0 ) ((@rev Point) (stk)) inhabitant))))
  **  (PointArray.missing_i hull (top - 1 ) 0 (top + 1 ) ((@rev Point) (stk)) )
  **  ((&(((hull + ((top - 1 ) * sizeof( "Point" ))))  # "Point" ->ₛ "y")) # Int  |-> (point_y ((Znth ((top - 1 ) - 0 ) ((@rev Point) (stk)) inhabitant))))
  **  ((&((pivot)  # "Point" ->ₛ "y")) # Int  |-> (point_y (pivot0)))
  **  ((&((pivot)  # "Point" ->ₛ "x")) # Int  |-> (point_x (pivot0)))
  **  (PointArray.full sorted_tail tail_n l )
  **  (PointArray.undef_seg hull (top + 1 ) (tail_n + 1 ) )
.

Definition build_hull_from_sorted_tail_partial_solve_wit_4 :=
forall (pivot0: Point) (l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pivot: Z) (sorted_tail: Z) (tail_n: Z) (hull: Z) (stk: (@list Point)) (i: Z) (top: Z)  `(Inhabited Point) (PreH1 : (top >= 1)) (PreH2 : (0 <= i)) (PreH3 : (i < tail_n)) (PreH4 : (top <= i)) (PreH5 : (0 <= tail_n)) (PreH6 : (tail_n < INT_MAX)) (PreH7 : (tail_n = ((@Zlength Point) (l)))) (PreH8 : ((top + 1 ) = ((@Zlength Point) (((@rev Point) (stk)))))) (PreH9 : (point_polar_sorted pivot0 l )) (PreH10 : (point_in_bound pivot0 )) (PreH11 : (points_in_bound l )) (PreH12 : (points_in_bound ((@rev Point) (stk)) )) (PreH13 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) (build_hull_c_step (l) (i)) X )),
  (PointArray.seg hull 0 (top + 1 ) ((@rev Point) (stk)) )
  **  ((&((pivot)  # "Point" ->ₛ "y")) # Int  |-> (point_y (pivot0)))
  **  ((&((pivot)  # "Point" ->ₛ "x")) # Int  |-> (point_x (pivot0)))
  **  (PointArray.full sorted_tail tail_n l )
  **  (PointArray.undef_seg hull (top + 1 ) (tail_n + 1 ) )
|--
  “ (top >= 1) ”
  &&  “ (0 <= i) ”
  &&  “ (i < tail_n) ”
  &&  “ (top <= i) ”
  &&  “ (0 <= tail_n) ”
  &&  “ (tail_n < INT_MAX) ”
  &&  “ (tail_n = ((@Zlength Point) (l))) ”
  &&  “ ((top + 1 ) = ((@Zlength Point) (((@rev Point) (stk))))) ”
  &&  “ (point_polar_sorted pivot0 l ) ”
  &&  “ (point_in_bound pivot0 ) ”
  &&  “ (points_in_bound l ) ”
  &&  “ (points_in_bound ((@rev Point) (stk)) ) ”
  &&  “ ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) (build_hull_c_step (l) (i)) X ) ”
  &&  ((&(((hull + ((top - 1 ) * sizeof( "Point" ))))  # "Point" ->ₛ "y")) # Int  |-> (point_y ((Znth ((top - 1 ) - 0 ) ((@rev Point) (stk)) inhabitant))))
  **  (PointArray.missing_i hull (top - 1 ) 0 (top + 1 ) ((@rev Point) (stk)) )
  **  ((&(((hull + ((top - 1 ) * sizeof( "Point" ))))  # "Point" ->ₛ "x")) # Int  |-> (point_x ((Znth ((top - 1 ) - 0 ) ((@rev Point) (stk)) inhabitant))))
  **  ((&((pivot)  # "Point" ->ₛ "y")) # Int  |-> (point_y (pivot0)))
  **  ((&((pivot)  # "Point" ->ₛ "x")) # Int  |-> (point_x (pivot0)))
  **  (PointArray.full sorted_tail tail_n l )
  **  (PointArray.undef_seg hull (top + 1 ) (tail_n + 1 ) )
.

Definition build_hull_from_sorted_tail_partial_solve_wit_5 :=
forall (pivot0: Point) (l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pivot: Z) (sorted_tail: Z) (tail_n: Z) (hull: Z) (stk: (@list Point)) (i: Z) (top: Z)  `(Inhabited Point) (PreH1 : (top >= 1)) (PreH2 : (0 <= i)) (PreH3 : (i < tail_n)) (PreH4 : (top <= i)) (PreH5 : (0 <= tail_n)) (PreH6 : (tail_n < INT_MAX)) (PreH7 : (tail_n = ((@Zlength Point) (l)))) (PreH8 : ((top + 1 ) = ((@Zlength Point) (((@rev Point) (stk)))))) (PreH9 : (point_polar_sorted pivot0 l )) (PreH10 : (point_in_bound pivot0 )) (PreH11 : (points_in_bound l )) (PreH12 : (points_in_bound ((@rev Point) (stk)) )) (PreH13 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) (build_hull_c_step (l) (i)) X )),
  (PointArray.seg hull 0 (top + 1 ) ((@rev Point) (stk)) )
  **  ((&((pivot)  # "Point" ->ₛ "y")) # Int  |-> (point_y (pivot0)))
  **  ((&((pivot)  # "Point" ->ₛ "x")) # Int  |-> (point_x (pivot0)))
  **  (PointArray.full sorted_tail tail_n l )
  **  (PointArray.undef_seg hull (top + 1 ) (tail_n + 1 ) )
|--
  “ (top >= 1) ”
  &&  “ (0 <= i) ”
  &&  “ (i < tail_n) ”
  &&  “ (top <= i) ”
  &&  “ (0 <= tail_n) ”
  &&  “ (tail_n < INT_MAX) ”
  &&  “ (tail_n = ((@Zlength Point) (l))) ”
  &&  “ ((top + 1 ) = ((@Zlength Point) (((@rev Point) (stk))))) ”
  &&  “ (point_polar_sorted pivot0 l ) ”
  &&  “ (point_in_bound pivot0 ) ”
  &&  “ (points_in_bound l ) ”
  &&  “ (points_in_bound ((@rev Point) (stk)) ) ”
  &&  “ ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) (build_hull_c_step (l) (i)) X ) ”
  &&  ((&(((hull + (top * sizeof( "Point" ))))  # "Point" ->ₛ "x")) # Int  |-> (point_x ((Znth (top - 0 ) ((@rev Point) (stk)) inhabitant))))
  **  (PointArray.missing_i hull top 0 (top + 1 ) ((@rev Point) (stk)) )
  **  ((&(((hull + (top * sizeof( "Point" ))))  # "Point" ->ₛ "y")) # Int  |-> (point_y ((Znth (top - 0 ) ((@rev Point) (stk)) inhabitant))))
  **  ((&((pivot)  # "Point" ->ₛ "y")) # Int  |-> (point_y (pivot0)))
  **  ((&((pivot)  # "Point" ->ₛ "x")) # Int  |-> (point_x (pivot0)))
  **  (PointArray.full sorted_tail tail_n l )
  **  (PointArray.undef_seg hull (top + 1 ) (tail_n + 1 ) )
.

Definition build_hull_from_sorted_tail_partial_solve_wit_6 :=
forall (pivot0: Point) (l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pivot: Z) (sorted_tail: Z) (tail_n: Z) (hull: Z) (stk: (@list Point)) (i: Z) (top: Z)  `(Inhabited Point) (PreH1 : (top >= 1)) (PreH2 : (0 <= i)) (PreH3 : (i < tail_n)) (PreH4 : (top <= i)) (PreH5 : (0 <= tail_n)) (PreH6 : (tail_n < INT_MAX)) (PreH7 : (tail_n = ((@Zlength Point) (l)))) (PreH8 : ((top + 1 ) = ((@Zlength Point) (((@rev Point) (stk)))))) (PreH9 : (point_polar_sorted pivot0 l )) (PreH10 : (point_in_bound pivot0 )) (PreH11 : (points_in_bound l )) (PreH12 : (points_in_bound ((@rev Point) (stk)) )) (PreH13 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) (build_hull_c_step (l) (i)) X )),
  (PointArray.seg hull 0 (top + 1 ) ((@rev Point) (stk)) )
  **  ((&((pivot)  # "Point" ->ₛ "y")) # Int  |-> (point_y (pivot0)))
  **  ((&((pivot)  # "Point" ->ₛ "x")) # Int  |-> (point_x (pivot0)))
  **  (PointArray.full sorted_tail tail_n l )
  **  (PointArray.undef_seg hull (top + 1 ) (tail_n + 1 ) )
|--
  “ (top >= 1) ”
  &&  “ (0 <= i) ”
  &&  “ (i < tail_n) ”
  &&  “ (top <= i) ”
  &&  “ (0 <= tail_n) ”
  &&  “ (tail_n < INT_MAX) ”
  &&  “ (tail_n = ((@Zlength Point) (l))) ”
  &&  “ ((top + 1 ) = ((@Zlength Point) (((@rev Point) (stk))))) ”
  &&  “ (point_polar_sorted pivot0 l ) ”
  &&  “ (point_in_bound pivot0 ) ”
  &&  “ (points_in_bound l ) ”
  &&  “ (points_in_bound ((@rev Point) (stk)) ) ”
  &&  “ ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) (build_hull_c_step (l) (i)) X ) ”
  &&  ((&(((hull + (top * sizeof( "Point" ))))  # "Point" ->ₛ "y")) # Int  |-> (point_y ((Znth (top - 0 ) ((@rev Point) (stk)) inhabitant))))
  **  (PointArray.missing_i hull top 0 (top + 1 ) ((@rev Point) (stk)) )
  **  ((&(((hull + (top * sizeof( "Point" ))))  # "Point" ->ₛ "x")) # Int  |-> (point_x ((Znth (top - 0 ) ((@rev Point) (stk)) inhabitant))))
  **  ((&((pivot)  # "Point" ->ₛ "y")) # Int  |-> (point_y (pivot0)))
  **  ((&((pivot)  # "Point" ->ₛ "x")) # Int  |-> (point_x (pivot0)))
  **  (PointArray.full sorted_tail tail_n l )
  **  (PointArray.undef_seg hull (top + 1 ) (tail_n + 1 ) )
.

Definition build_hull_from_sorted_tail_partial_solve_wit_7 :=
forall (pivot0: Point) (l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pivot: Z) (sorted_tail: Z) (tail_n: Z) (hull: Z) (stk: (@list Point)) (i: Z) (top: Z)  `(Inhabited Point) (PreH1 : (top >= 1)) (PreH2 : (0 <= i)) (PreH3 : (i < tail_n)) (PreH4 : (top <= i)) (PreH5 : (0 <= tail_n)) (PreH6 : (tail_n < INT_MAX)) (PreH7 : (tail_n = ((@Zlength Point) (l)))) (PreH8 : ((top + 1 ) = ((@Zlength Point) (((@rev Point) (stk)))))) (PreH9 : (point_polar_sorted pivot0 l )) (PreH10 : (point_in_bound pivot0 )) (PreH11 : (points_in_bound l )) (PreH12 : (points_in_bound ((@rev Point) (stk)) )) (PreH13 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) (build_hull_c_step (l) (i)) X )),
  (PointArray.seg hull 0 (top + 1 ) ((@rev Point) (stk)) )
  **  ((&((pivot)  # "Point" ->ₛ "y")) # Int  |-> (point_y (pivot0)))
  **  ((&((pivot)  # "Point" ->ₛ "x")) # Int  |-> (point_x (pivot0)))
  **  (PointArray.full sorted_tail tail_n l )
  **  (PointArray.undef_seg hull (top + 1 ) (tail_n + 1 ) )
|--
  “ (top >= 1) ”
  &&  “ (0 <= i) ”
  &&  “ (i < tail_n) ”
  &&  “ (top <= i) ”
  &&  “ (0 <= tail_n) ”
  &&  “ (tail_n < INT_MAX) ”
  &&  “ (tail_n = ((@Zlength Point) (l))) ”
  &&  “ ((top + 1 ) = ((@Zlength Point) (((@rev Point) (stk))))) ”
  &&  “ (point_polar_sorted pivot0 l ) ”
  &&  “ (point_in_bound pivot0 ) ”
  &&  “ (points_in_bound l ) ”
  &&  “ (points_in_bound ((@rev Point) (stk)) ) ”
  &&  “ ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) (build_hull_c_step (l) (i)) X ) ”
  &&  ((&(((sorted_tail + (i * sizeof( "Point" ))))  # "Point" ->ₛ "x")) # Int  |-> (point_x ((Znth i l inhabitant))))
  **  (PointArray.missing_i sorted_tail i 0 tail_n l )
  **  ((&(((sorted_tail + (i * sizeof( "Point" ))))  # "Point" ->ₛ "y")) # Int  |-> (point_y ((Znth i l inhabitant))))
  **  (PointArray.seg hull 0 (top + 1 ) ((@rev Point) (stk)) )
  **  ((&((pivot)  # "Point" ->ₛ "y")) # Int  |-> (point_y (pivot0)))
  **  ((&((pivot)  # "Point" ->ₛ "x")) # Int  |-> (point_x (pivot0)))
  **  (PointArray.undef_seg hull (top + 1 ) (tail_n + 1 ) )
.

Definition build_hull_from_sorted_tail_partial_solve_wit_8 :=
forall (pivot0: Point) (l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pivot: Z) (sorted_tail: Z) (tail_n: Z) (hull: Z) (stk: (@list Point)) (i: Z) (top: Z)  `(Inhabited Point) (PreH1 : (top >= 1)) (PreH2 : (0 <= i)) (PreH3 : (i < tail_n)) (PreH4 : (top <= i)) (PreH5 : (0 <= tail_n)) (PreH6 : (tail_n < INT_MAX)) (PreH7 : (tail_n = ((@Zlength Point) (l)))) (PreH8 : ((top + 1 ) = ((@Zlength Point) (((@rev Point) (stk)))))) (PreH9 : (point_polar_sorted pivot0 l )) (PreH10 : (point_in_bound pivot0 )) (PreH11 : (points_in_bound l )) (PreH12 : (points_in_bound ((@rev Point) (stk)) )) (PreH13 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) (build_hull_c_step (l) (i)) X )),
  (PointArray.full sorted_tail tail_n l )
  **  (PointArray.seg hull 0 (top + 1 ) ((@rev Point) (stk)) )
  **  ((&((pivot)  # "Point" ->ₛ "y")) # Int  |-> (point_y (pivot0)))
  **  ((&((pivot)  # "Point" ->ₛ "x")) # Int  |-> (point_x (pivot0)))
  **  (PointArray.undef_seg hull (top + 1 ) (tail_n + 1 ) )
|--
  “ (top >= 1) ”
  &&  “ (0 <= i) ”
  &&  “ (i < tail_n) ”
  &&  “ (top <= i) ”
  &&  “ (0 <= tail_n) ”
  &&  “ (tail_n < INT_MAX) ”
  &&  “ (tail_n = ((@Zlength Point) (l))) ”
  &&  “ ((top + 1 ) = ((@Zlength Point) (((@rev Point) (stk))))) ”
  &&  “ (point_polar_sorted pivot0 l ) ”
  &&  “ (point_in_bound pivot0 ) ”
  &&  “ (points_in_bound l ) ”
  &&  “ (points_in_bound ((@rev Point) (stk)) ) ”
  &&  “ ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) (build_hull_c_step (l) (i)) X ) ”
  &&  ((&(((sorted_tail + (i * sizeof( "Point" ))))  # "Point" ->ₛ "y")) # Int  |-> (point_y ((Znth i l inhabitant))))
  **  (PointArray.missing_i sorted_tail i 0 tail_n l )
  **  ((&(((sorted_tail + (i * sizeof( "Point" ))))  # "Point" ->ₛ "x")) # Int  |-> (point_x ((Znth i l inhabitant))))
  **  (PointArray.seg hull 0 (top + 1 ) ((@rev Point) (stk)) )
  **  ((&((pivot)  # "Point" ->ₛ "y")) # Int  |-> (point_y (pivot0)))
  **  ((&((pivot)  # "Point" ->ₛ "x")) # Int  |-> (point_x (pivot0)))
  **  (PointArray.undef_seg hull (top + 1 ) (tail_n + 1 ) )
.

Definition build_hull_from_sorted_tail_partial_solve_wit_9_pure :=
(
forall (pivot0: Point) (l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pivot: Z) (sorted_tail: Z) (tail_n: Z) (hull: Z) (stk: (@list Point)) (i: Z) (top: Z)  `(Inhabited Point) (PreH1 : (top >= 1)) (PreH2 : (0 <= i)) (PreH3 : (i < tail_n)) (PreH4 : (top <= i)) (PreH5 : (0 <= tail_n)) (PreH6 : (tail_n < INT_MAX)) (PreH7 : (tail_n = ((@Zlength Point) (l)))) (PreH8 : ((top + 1 ) = ((@Zlength Point) (((@rev Point) (stk)))))) (PreH9 : (point_polar_sorted pivot0 l )) (PreH10 : (point_in_bound pivot0 )) (PreH11 : (points_in_bound l )) (PreH12 : (points_in_bound ((@rev Point) (stk)) )) (PreH13 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) (build_hull_c_step (l) (i)) X )),
  (PointArray.full sorted_tail tail_n l )
  **  (PointArray.seg hull 0 (top + 1 ) ((@rev Point) (stk)) )
  **  ((&((pivot)  # "Point" ->ₛ "y")) # Int  |-> (point_y (pivot0)))
  **  ((&((pivot)  # "Point" ->ₛ "x")) # Int  |-> (point_x (pivot0)))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "tail_n" ) )) # Int  |-> tail_n)
  **  ((( &( "top" ) )) # Int  |-> top)
  **  ((( &( "pivot" ) )) # Ptr  |-> pivot)
  **  ((( &( "sorted_tail" ) )) # Ptr  |-> sorted_tail)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  (PointArray.undef_seg hull (top + 1 ) (tail_n + 1 ) )
|--
  “ ((point_y ((Znth i l inhabitant))) <= point_bound) ”
  &&  “ ((-point_bound) <= (point_y ((Znth i l inhabitant)))) ”
  &&  “ ((point_x ((Znth i l inhabitant))) <= point_bound) ”
  &&  “ ((-point_bound) <= (point_x ((Znth i l inhabitant)))) ”
  &&  “ ((point_y ((Znth (top - 0 ) ((@rev Point) (stk)) inhabitant))) <= point_bound) ”
  &&  “ ((-point_bound) <= (point_y ((Znth (top - 0 ) ((@rev Point) (stk)) inhabitant)))) ”
  &&  “ ((point_x ((Znth (top - 0 ) ((@rev Point) (stk)) inhabitant))) <= point_bound) ”
  &&  “ ((-point_bound) <= (point_x ((Znth (top - 0 ) ((@rev Point) (stk)) inhabitant)))) ”
  &&  “ ((point_y ((Znth ((top - 1 ) - 0 ) ((@rev Point) (stk)) inhabitant))) <= point_bound) ”
  &&  “ ((-point_bound) <= (point_y ((Znth ((top - 1 ) - 0 ) ((@rev Point) (stk)) inhabitant)))) ”
  &&  “ ((point_x ((Znth ((top - 1 ) - 0 ) ((@rev Point) (stk)) inhabitant))) <= point_bound) ”
  &&  “ ((-point_bound) <= (point_x ((Znth ((top - 1 ) - 0 ) ((@rev Point) (stk)) inhabitant)))) ”
) \/
(
forall (pivot0: Point) (l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pivot: Z) (sorted_tail: Z) (tail_n: Z) (hull: Z) (stk: (@list Point)) (i: Z) (top: Z)  `(Inhabited Point) (PreH1 : (top <= INT_MAX)) (PreH2 : (tail_n <= INT_MAX)) (PreH3 : (i <= INT_MAX)) (PreH4 : ((point_x (pivot0)) <= INT_MAX)) (PreH5 : ((point_y (pivot0)) <= INT_MAX)) (PreH6 : (top >= INT_MIN)) (PreH7 : (tail_n >= INT_MIN)) (PreH8 : (i >= INT_MIN)) (PreH9 : ((point_x (pivot0)) >= INT_MIN)) (PreH10 : ((point_y (pivot0)) >= INT_MIN)) (PreH11 : (top >= 1)) (PreH12 : (0 <= i)) (PreH13 : (i < tail_n)) (PreH14 : (top <= i)) (PreH15 : (0 <= tail_n)) (PreH16 : (tail_n < INT_MAX)) (PreH17 : (tail_n = ((@Zlength Point) (l)))) (PreH18 : ((top + 1 ) = ((@Zlength Point) (((@rev Point) (stk)))))) (PreH19 : (point_polar_sorted pivot0 l )) (PreH20 : (point_in_bound pivot0 )) (PreH21 : (points_in_bound l )) (PreH22 : (points_in_bound ((@rev Point) (stk)) )) (PreH23 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) (build_hull_c_step (l) (i)) X )),
  (PointArray.full sorted_tail tail_n l )
  **  (PointArray.seg hull 0 (top + 1 ) ((@rev Point) (stk)) )
  **  ((&((pivot)  # "Point" ->ₛ "y")) # Int  |-> (point_y (pivot0)))
  **  ((&((pivot)  # "Point" ->ₛ "x")) # Int  |-> (point_x (pivot0)))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "tail_n" ) )) # Int  |-> tail_n)
  **  ((( &( "top" ) )) # Int  |-> top)
  **  ((( &( "pivot" ) )) # Ptr  |-> pivot)
  **  ((( &( "sorted_tail" ) )) # Ptr  |-> sorted_tail)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  (PointArray.undef_seg hull (top + 1 ) (tail_n + 1 ) )
|--
  “ ((-point_bound) <= (point_x ((Znth ((top - 1 ) - 0 ) ((@rev Point) (stk)) inhabitant)))) ”
  &&  “ ((point_x ((Znth ((top - 1 ) - 0 ) ((@rev Point) (stk)) inhabitant))) <= point_bound) ”
  &&  “ ((-point_bound) <= (point_y ((Znth ((top - 1 ) - 0 ) ((@rev Point) (stk)) inhabitant)))) ”
  &&  “ ((point_y ((Znth ((top - 1 ) - 0 ) ((@rev Point) (stk)) inhabitant))) <= point_bound) ”
  &&  “ ((-point_bound) <= (point_x ((Znth (top - 0 ) ((@rev Point) (stk)) inhabitant)))) ”
  &&  “ ((point_x ((Znth (top - 0 ) ((@rev Point) (stk)) inhabitant))) <= point_bound) ”
  &&  “ ((-point_bound) <= (point_y ((Znth (top - 0 ) ((@rev Point) (stk)) inhabitant)))) ”
  &&  “ ((point_y ((Znth (top - 0 ) ((@rev Point) (stk)) inhabitant))) <= point_bound) ”
  &&  “ ((-point_bound) <= (point_x ((Znth i l inhabitant)))) ”
  &&  “ ((point_x ((Znth i l inhabitant))) <= point_bound) ”
  &&  “ ((-point_bound) <= (point_y ((Znth i l inhabitant)))) ”
  &&  “ ((point_y ((Znth i l inhabitant))) <= point_bound) ”
).

Definition build_hull_from_sorted_tail_partial_solve_wit_9_pure_split_goal_1 :=
forall (pivot0: Point) (l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pivot: Z) (sorted_tail: Z) (tail_n: Z) (hull: Z) (stk: (@list Point)) (i: Z) (top: Z)  `(Inhabited Point) (PreH1 : (top <= INT_MAX)) (PreH2 : (tail_n <= INT_MAX)) (PreH3 : (i <= INT_MAX)) (PreH4 : ((point_x (pivot0)) <= INT_MAX)) (PreH5 : ((point_y (pivot0)) <= INT_MAX)) (PreH6 : (top >= INT_MIN)) (PreH7 : (tail_n >= INT_MIN)) (PreH8 : (i >= INT_MIN)) (PreH9 : ((point_x (pivot0)) >= INT_MIN)) (PreH10 : ((point_y (pivot0)) >= INT_MIN)) (PreH11 : (top >= 1)) (PreH12 : (0 <= i)) (PreH13 : (i < tail_n)) (PreH14 : (top <= i)) (PreH15 : (0 <= tail_n)) (PreH16 : (tail_n < INT_MAX)) (PreH17 : (tail_n = ((@Zlength Point) (l)))) (PreH18 : ((top + 1 ) = ((@Zlength Point) (((@rev Point) (stk)))))) (PreH19 : (point_polar_sorted pivot0 l )) (PreH20 : (point_in_bound pivot0 )) (PreH21 : (points_in_bound l )) (PreH22 : (points_in_bound ((@rev Point) (stk)) )) (PreH23 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) (build_hull_c_step (l) (i)) X )),
  (PointArray.full sorted_tail tail_n l )
  **  (PointArray.seg hull 0 (top + 1 ) ((@rev Point) (stk)) )
  **  ((&((pivot)  # "Point" ->ₛ "y")) # Int  |-> (point_y (pivot0)))
  **  ((&((pivot)  # "Point" ->ₛ "x")) # Int  |-> (point_x (pivot0)))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "tail_n" ) )) # Int  |-> tail_n)
  **  ((( &( "top" ) )) # Int  |-> top)
  **  ((( &( "pivot" ) )) # Ptr  |-> pivot)
  **  ((( &( "sorted_tail" ) )) # Ptr  |-> sorted_tail)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  (PointArray.undef_seg hull (top + 1 ) (tail_n + 1 ) )
|--
  “ ((-point_bound) <= (point_x ((Znth ((top - 1 ) - 0 ) ((@rev Point) (stk)) inhabitant)))) ”
.

Definition build_hull_from_sorted_tail_partial_solve_wit_9_pure_split_goal_2 :=
forall (pivot0: Point) (l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pivot: Z) (sorted_tail: Z) (tail_n: Z) (hull: Z) (stk: (@list Point)) (i: Z) (top: Z)  `(Inhabited Point) (PreH1 : (top <= INT_MAX)) (PreH2 : (tail_n <= INT_MAX)) (PreH3 : (i <= INT_MAX)) (PreH4 : ((point_x (pivot0)) <= INT_MAX)) (PreH5 : ((point_y (pivot0)) <= INT_MAX)) (PreH6 : (top >= INT_MIN)) (PreH7 : (tail_n >= INT_MIN)) (PreH8 : (i >= INT_MIN)) (PreH9 : ((point_x (pivot0)) >= INT_MIN)) (PreH10 : ((point_y (pivot0)) >= INT_MIN)) (PreH11 : (top >= 1)) (PreH12 : (0 <= i)) (PreH13 : (i < tail_n)) (PreH14 : (top <= i)) (PreH15 : (0 <= tail_n)) (PreH16 : (tail_n < INT_MAX)) (PreH17 : (tail_n = ((@Zlength Point) (l)))) (PreH18 : ((top + 1 ) = ((@Zlength Point) (((@rev Point) (stk)))))) (PreH19 : (point_polar_sorted pivot0 l )) (PreH20 : (point_in_bound pivot0 )) (PreH21 : (points_in_bound l )) (PreH22 : (points_in_bound ((@rev Point) (stk)) )) (PreH23 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) (build_hull_c_step (l) (i)) X )),
  (PointArray.full sorted_tail tail_n l )
  **  (PointArray.seg hull 0 (top + 1 ) ((@rev Point) (stk)) )
  **  ((&((pivot)  # "Point" ->ₛ "y")) # Int  |-> (point_y (pivot0)))
  **  ((&((pivot)  # "Point" ->ₛ "x")) # Int  |-> (point_x (pivot0)))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "tail_n" ) )) # Int  |-> tail_n)
  **  ((( &( "top" ) )) # Int  |-> top)
  **  ((( &( "pivot" ) )) # Ptr  |-> pivot)
  **  ((( &( "sorted_tail" ) )) # Ptr  |-> sorted_tail)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  (PointArray.undef_seg hull (top + 1 ) (tail_n + 1 ) )
|--
  “ ((point_x ((Znth ((top - 1 ) - 0 ) ((@rev Point) (stk)) inhabitant))) <= point_bound) ”
.

Definition build_hull_from_sorted_tail_partial_solve_wit_9_pure_split_goal_3 :=
forall (pivot0: Point) (l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pivot: Z) (sorted_tail: Z) (tail_n: Z) (hull: Z) (stk: (@list Point)) (i: Z) (top: Z)  `(Inhabited Point) (PreH1 : (top <= INT_MAX)) (PreH2 : (tail_n <= INT_MAX)) (PreH3 : (i <= INT_MAX)) (PreH4 : ((point_x (pivot0)) <= INT_MAX)) (PreH5 : ((point_y (pivot0)) <= INT_MAX)) (PreH6 : (top >= INT_MIN)) (PreH7 : (tail_n >= INT_MIN)) (PreH8 : (i >= INT_MIN)) (PreH9 : ((point_x (pivot0)) >= INT_MIN)) (PreH10 : ((point_y (pivot0)) >= INT_MIN)) (PreH11 : (top >= 1)) (PreH12 : (0 <= i)) (PreH13 : (i < tail_n)) (PreH14 : (top <= i)) (PreH15 : (0 <= tail_n)) (PreH16 : (tail_n < INT_MAX)) (PreH17 : (tail_n = ((@Zlength Point) (l)))) (PreH18 : ((top + 1 ) = ((@Zlength Point) (((@rev Point) (stk)))))) (PreH19 : (point_polar_sorted pivot0 l )) (PreH20 : (point_in_bound pivot0 )) (PreH21 : (points_in_bound l )) (PreH22 : (points_in_bound ((@rev Point) (stk)) )) (PreH23 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) (build_hull_c_step (l) (i)) X )),
  (PointArray.full sorted_tail tail_n l )
  **  (PointArray.seg hull 0 (top + 1 ) ((@rev Point) (stk)) )
  **  ((&((pivot)  # "Point" ->ₛ "y")) # Int  |-> (point_y (pivot0)))
  **  ((&((pivot)  # "Point" ->ₛ "x")) # Int  |-> (point_x (pivot0)))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "tail_n" ) )) # Int  |-> tail_n)
  **  ((( &( "top" ) )) # Int  |-> top)
  **  ((( &( "pivot" ) )) # Ptr  |-> pivot)
  **  ((( &( "sorted_tail" ) )) # Ptr  |-> sorted_tail)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  (PointArray.undef_seg hull (top + 1 ) (tail_n + 1 ) )
|--
  “ ((-point_bound) <= (point_y ((Znth ((top - 1 ) - 0 ) ((@rev Point) (stk)) inhabitant)))) ”
.

Definition build_hull_from_sorted_tail_partial_solve_wit_9_pure_split_goal_4 :=
forall (pivot0: Point) (l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pivot: Z) (sorted_tail: Z) (tail_n: Z) (hull: Z) (stk: (@list Point)) (i: Z) (top: Z)  `(Inhabited Point) (PreH1 : (top <= INT_MAX)) (PreH2 : (tail_n <= INT_MAX)) (PreH3 : (i <= INT_MAX)) (PreH4 : ((point_x (pivot0)) <= INT_MAX)) (PreH5 : ((point_y (pivot0)) <= INT_MAX)) (PreH6 : (top >= INT_MIN)) (PreH7 : (tail_n >= INT_MIN)) (PreH8 : (i >= INT_MIN)) (PreH9 : ((point_x (pivot0)) >= INT_MIN)) (PreH10 : ((point_y (pivot0)) >= INT_MIN)) (PreH11 : (top >= 1)) (PreH12 : (0 <= i)) (PreH13 : (i < tail_n)) (PreH14 : (top <= i)) (PreH15 : (0 <= tail_n)) (PreH16 : (tail_n < INT_MAX)) (PreH17 : (tail_n = ((@Zlength Point) (l)))) (PreH18 : ((top + 1 ) = ((@Zlength Point) (((@rev Point) (stk)))))) (PreH19 : (point_polar_sorted pivot0 l )) (PreH20 : (point_in_bound pivot0 )) (PreH21 : (points_in_bound l )) (PreH22 : (points_in_bound ((@rev Point) (stk)) )) (PreH23 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) (build_hull_c_step (l) (i)) X )),
  (PointArray.full sorted_tail tail_n l )
  **  (PointArray.seg hull 0 (top + 1 ) ((@rev Point) (stk)) )
  **  ((&((pivot)  # "Point" ->ₛ "y")) # Int  |-> (point_y (pivot0)))
  **  ((&((pivot)  # "Point" ->ₛ "x")) # Int  |-> (point_x (pivot0)))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "tail_n" ) )) # Int  |-> tail_n)
  **  ((( &( "top" ) )) # Int  |-> top)
  **  ((( &( "pivot" ) )) # Ptr  |-> pivot)
  **  ((( &( "sorted_tail" ) )) # Ptr  |-> sorted_tail)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  (PointArray.undef_seg hull (top + 1 ) (tail_n + 1 ) )
|--
  “ ((point_y ((Znth ((top - 1 ) - 0 ) ((@rev Point) (stk)) inhabitant))) <= point_bound) ”
.

Definition build_hull_from_sorted_tail_partial_solve_wit_9_pure_split_goal_5 :=
forall (pivot0: Point) (l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pivot: Z) (sorted_tail: Z) (tail_n: Z) (hull: Z) (stk: (@list Point)) (i: Z) (top: Z)  `(Inhabited Point) (PreH1 : (top <= INT_MAX)) (PreH2 : (tail_n <= INT_MAX)) (PreH3 : (i <= INT_MAX)) (PreH4 : ((point_x (pivot0)) <= INT_MAX)) (PreH5 : ((point_y (pivot0)) <= INT_MAX)) (PreH6 : (top >= INT_MIN)) (PreH7 : (tail_n >= INT_MIN)) (PreH8 : (i >= INT_MIN)) (PreH9 : ((point_x (pivot0)) >= INT_MIN)) (PreH10 : ((point_y (pivot0)) >= INT_MIN)) (PreH11 : (top >= 1)) (PreH12 : (0 <= i)) (PreH13 : (i < tail_n)) (PreH14 : (top <= i)) (PreH15 : (0 <= tail_n)) (PreH16 : (tail_n < INT_MAX)) (PreH17 : (tail_n = ((@Zlength Point) (l)))) (PreH18 : ((top + 1 ) = ((@Zlength Point) (((@rev Point) (stk)))))) (PreH19 : (point_polar_sorted pivot0 l )) (PreH20 : (point_in_bound pivot0 )) (PreH21 : (points_in_bound l )) (PreH22 : (points_in_bound ((@rev Point) (stk)) )) (PreH23 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) (build_hull_c_step (l) (i)) X )),
  (PointArray.full sorted_tail tail_n l )
  **  (PointArray.seg hull 0 (top + 1 ) ((@rev Point) (stk)) )
  **  ((&((pivot)  # "Point" ->ₛ "y")) # Int  |-> (point_y (pivot0)))
  **  ((&((pivot)  # "Point" ->ₛ "x")) # Int  |-> (point_x (pivot0)))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "tail_n" ) )) # Int  |-> tail_n)
  **  ((( &( "top" ) )) # Int  |-> top)
  **  ((( &( "pivot" ) )) # Ptr  |-> pivot)
  **  ((( &( "sorted_tail" ) )) # Ptr  |-> sorted_tail)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  (PointArray.undef_seg hull (top + 1 ) (tail_n + 1 ) )
|--
  “ ((-point_bound) <= (point_x ((Znth (top - 0 ) ((@rev Point) (stk)) inhabitant)))) ”
.

Definition build_hull_from_sorted_tail_partial_solve_wit_9_pure_split_goal_6 :=
forall (pivot0: Point) (l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pivot: Z) (sorted_tail: Z) (tail_n: Z) (hull: Z) (stk: (@list Point)) (i: Z) (top: Z)  `(Inhabited Point) (PreH1 : (top <= INT_MAX)) (PreH2 : (tail_n <= INT_MAX)) (PreH3 : (i <= INT_MAX)) (PreH4 : ((point_x (pivot0)) <= INT_MAX)) (PreH5 : ((point_y (pivot0)) <= INT_MAX)) (PreH6 : (top >= INT_MIN)) (PreH7 : (tail_n >= INT_MIN)) (PreH8 : (i >= INT_MIN)) (PreH9 : ((point_x (pivot0)) >= INT_MIN)) (PreH10 : ((point_y (pivot0)) >= INT_MIN)) (PreH11 : (top >= 1)) (PreH12 : (0 <= i)) (PreH13 : (i < tail_n)) (PreH14 : (top <= i)) (PreH15 : (0 <= tail_n)) (PreH16 : (tail_n < INT_MAX)) (PreH17 : (tail_n = ((@Zlength Point) (l)))) (PreH18 : ((top + 1 ) = ((@Zlength Point) (((@rev Point) (stk)))))) (PreH19 : (point_polar_sorted pivot0 l )) (PreH20 : (point_in_bound pivot0 )) (PreH21 : (points_in_bound l )) (PreH22 : (points_in_bound ((@rev Point) (stk)) )) (PreH23 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) (build_hull_c_step (l) (i)) X )),
  (PointArray.full sorted_tail tail_n l )
  **  (PointArray.seg hull 0 (top + 1 ) ((@rev Point) (stk)) )
  **  ((&((pivot)  # "Point" ->ₛ "y")) # Int  |-> (point_y (pivot0)))
  **  ((&((pivot)  # "Point" ->ₛ "x")) # Int  |-> (point_x (pivot0)))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "tail_n" ) )) # Int  |-> tail_n)
  **  ((( &( "top" ) )) # Int  |-> top)
  **  ((( &( "pivot" ) )) # Ptr  |-> pivot)
  **  ((( &( "sorted_tail" ) )) # Ptr  |-> sorted_tail)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  (PointArray.undef_seg hull (top + 1 ) (tail_n + 1 ) )
|--
  “ ((point_x ((Znth (top - 0 ) ((@rev Point) (stk)) inhabitant))) <= point_bound) ”
.

Definition build_hull_from_sorted_tail_partial_solve_wit_9_pure_split_goal_7 :=
forall (pivot0: Point) (l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pivot: Z) (sorted_tail: Z) (tail_n: Z) (hull: Z) (stk: (@list Point)) (i: Z) (top: Z)  `(Inhabited Point) (PreH1 : (top <= INT_MAX)) (PreH2 : (tail_n <= INT_MAX)) (PreH3 : (i <= INT_MAX)) (PreH4 : ((point_x (pivot0)) <= INT_MAX)) (PreH5 : ((point_y (pivot0)) <= INT_MAX)) (PreH6 : (top >= INT_MIN)) (PreH7 : (tail_n >= INT_MIN)) (PreH8 : (i >= INT_MIN)) (PreH9 : ((point_x (pivot0)) >= INT_MIN)) (PreH10 : ((point_y (pivot0)) >= INT_MIN)) (PreH11 : (top >= 1)) (PreH12 : (0 <= i)) (PreH13 : (i < tail_n)) (PreH14 : (top <= i)) (PreH15 : (0 <= tail_n)) (PreH16 : (tail_n < INT_MAX)) (PreH17 : (tail_n = ((@Zlength Point) (l)))) (PreH18 : ((top + 1 ) = ((@Zlength Point) (((@rev Point) (stk)))))) (PreH19 : (point_polar_sorted pivot0 l )) (PreH20 : (point_in_bound pivot0 )) (PreH21 : (points_in_bound l )) (PreH22 : (points_in_bound ((@rev Point) (stk)) )) (PreH23 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) (build_hull_c_step (l) (i)) X )),
  (PointArray.full sorted_tail tail_n l )
  **  (PointArray.seg hull 0 (top + 1 ) ((@rev Point) (stk)) )
  **  ((&((pivot)  # "Point" ->ₛ "y")) # Int  |-> (point_y (pivot0)))
  **  ((&((pivot)  # "Point" ->ₛ "x")) # Int  |-> (point_x (pivot0)))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "tail_n" ) )) # Int  |-> tail_n)
  **  ((( &( "top" ) )) # Int  |-> top)
  **  ((( &( "pivot" ) )) # Ptr  |-> pivot)
  **  ((( &( "sorted_tail" ) )) # Ptr  |-> sorted_tail)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  (PointArray.undef_seg hull (top + 1 ) (tail_n + 1 ) )
|--
  “ ((-point_bound) <= (point_y ((Znth (top - 0 ) ((@rev Point) (stk)) inhabitant)))) ”
.

Definition build_hull_from_sorted_tail_partial_solve_wit_9_pure_split_goal_8 :=
forall (pivot0: Point) (l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pivot: Z) (sorted_tail: Z) (tail_n: Z) (hull: Z) (stk: (@list Point)) (i: Z) (top: Z)  `(Inhabited Point) (PreH1 : (top <= INT_MAX)) (PreH2 : (tail_n <= INT_MAX)) (PreH3 : (i <= INT_MAX)) (PreH4 : ((point_x (pivot0)) <= INT_MAX)) (PreH5 : ((point_y (pivot0)) <= INT_MAX)) (PreH6 : (top >= INT_MIN)) (PreH7 : (tail_n >= INT_MIN)) (PreH8 : (i >= INT_MIN)) (PreH9 : ((point_x (pivot0)) >= INT_MIN)) (PreH10 : ((point_y (pivot0)) >= INT_MIN)) (PreH11 : (top >= 1)) (PreH12 : (0 <= i)) (PreH13 : (i < tail_n)) (PreH14 : (top <= i)) (PreH15 : (0 <= tail_n)) (PreH16 : (tail_n < INT_MAX)) (PreH17 : (tail_n = ((@Zlength Point) (l)))) (PreH18 : ((top + 1 ) = ((@Zlength Point) (((@rev Point) (stk)))))) (PreH19 : (point_polar_sorted pivot0 l )) (PreH20 : (point_in_bound pivot0 )) (PreH21 : (points_in_bound l )) (PreH22 : (points_in_bound ((@rev Point) (stk)) )) (PreH23 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) (build_hull_c_step (l) (i)) X )),
  (PointArray.full sorted_tail tail_n l )
  **  (PointArray.seg hull 0 (top + 1 ) ((@rev Point) (stk)) )
  **  ((&((pivot)  # "Point" ->ₛ "y")) # Int  |-> (point_y (pivot0)))
  **  ((&((pivot)  # "Point" ->ₛ "x")) # Int  |-> (point_x (pivot0)))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "tail_n" ) )) # Int  |-> tail_n)
  **  ((( &( "top" ) )) # Int  |-> top)
  **  ((( &( "pivot" ) )) # Ptr  |-> pivot)
  **  ((( &( "sorted_tail" ) )) # Ptr  |-> sorted_tail)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  (PointArray.undef_seg hull (top + 1 ) (tail_n + 1 ) )
|--
  “ ((point_y ((Znth (top - 0 ) ((@rev Point) (stk)) inhabitant))) <= point_bound) ”
.

Definition build_hull_from_sorted_tail_partial_solve_wit_9_pure_split_goal_9 :=
forall (pivot0: Point) (l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pivot: Z) (sorted_tail: Z) (tail_n: Z) (hull: Z) (stk: (@list Point)) (i: Z) (top: Z)  `(Inhabited Point) (PreH1 : (top <= INT_MAX)) (PreH2 : (tail_n <= INT_MAX)) (PreH3 : (i <= INT_MAX)) (PreH4 : ((point_x (pivot0)) <= INT_MAX)) (PreH5 : ((point_y (pivot0)) <= INT_MAX)) (PreH6 : (top >= INT_MIN)) (PreH7 : (tail_n >= INT_MIN)) (PreH8 : (i >= INT_MIN)) (PreH9 : ((point_x (pivot0)) >= INT_MIN)) (PreH10 : ((point_y (pivot0)) >= INT_MIN)) (PreH11 : (top >= 1)) (PreH12 : (0 <= i)) (PreH13 : (i < tail_n)) (PreH14 : (top <= i)) (PreH15 : (0 <= tail_n)) (PreH16 : (tail_n < INT_MAX)) (PreH17 : (tail_n = ((@Zlength Point) (l)))) (PreH18 : ((top + 1 ) = ((@Zlength Point) (((@rev Point) (stk)))))) (PreH19 : (point_polar_sorted pivot0 l )) (PreH20 : (point_in_bound pivot0 )) (PreH21 : (points_in_bound l )) (PreH22 : (points_in_bound ((@rev Point) (stk)) )) (PreH23 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) (build_hull_c_step (l) (i)) X )),
  (PointArray.full sorted_tail tail_n l )
  **  (PointArray.seg hull 0 (top + 1 ) ((@rev Point) (stk)) )
  **  ((&((pivot)  # "Point" ->ₛ "y")) # Int  |-> (point_y (pivot0)))
  **  ((&((pivot)  # "Point" ->ₛ "x")) # Int  |-> (point_x (pivot0)))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "tail_n" ) )) # Int  |-> tail_n)
  **  ((( &( "top" ) )) # Int  |-> top)
  **  ((( &( "pivot" ) )) # Ptr  |-> pivot)
  **  ((( &( "sorted_tail" ) )) # Ptr  |-> sorted_tail)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  (PointArray.undef_seg hull (top + 1 ) (tail_n + 1 ) )
|--
  “ ((-point_bound) <= (point_x ((Znth i l inhabitant)))) ”
.

Definition build_hull_from_sorted_tail_partial_solve_wit_9_pure_split_goal_10 :=
forall (pivot0: Point) (l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pivot: Z) (sorted_tail: Z) (tail_n: Z) (hull: Z) (stk: (@list Point)) (i: Z) (top: Z)  `(Inhabited Point) (PreH1 : (top <= INT_MAX)) (PreH2 : (tail_n <= INT_MAX)) (PreH3 : (i <= INT_MAX)) (PreH4 : ((point_x (pivot0)) <= INT_MAX)) (PreH5 : ((point_y (pivot0)) <= INT_MAX)) (PreH6 : (top >= INT_MIN)) (PreH7 : (tail_n >= INT_MIN)) (PreH8 : (i >= INT_MIN)) (PreH9 : ((point_x (pivot0)) >= INT_MIN)) (PreH10 : ((point_y (pivot0)) >= INT_MIN)) (PreH11 : (top >= 1)) (PreH12 : (0 <= i)) (PreH13 : (i < tail_n)) (PreH14 : (top <= i)) (PreH15 : (0 <= tail_n)) (PreH16 : (tail_n < INT_MAX)) (PreH17 : (tail_n = ((@Zlength Point) (l)))) (PreH18 : ((top + 1 ) = ((@Zlength Point) (((@rev Point) (stk)))))) (PreH19 : (point_polar_sorted pivot0 l )) (PreH20 : (point_in_bound pivot0 )) (PreH21 : (points_in_bound l )) (PreH22 : (points_in_bound ((@rev Point) (stk)) )) (PreH23 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) (build_hull_c_step (l) (i)) X )),
  (PointArray.full sorted_tail tail_n l )
  **  (PointArray.seg hull 0 (top + 1 ) ((@rev Point) (stk)) )
  **  ((&((pivot)  # "Point" ->ₛ "y")) # Int  |-> (point_y (pivot0)))
  **  ((&((pivot)  # "Point" ->ₛ "x")) # Int  |-> (point_x (pivot0)))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "tail_n" ) )) # Int  |-> tail_n)
  **  ((( &( "top" ) )) # Int  |-> top)
  **  ((( &( "pivot" ) )) # Ptr  |-> pivot)
  **  ((( &( "sorted_tail" ) )) # Ptr  |-> sorted_tail)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  (PointArray.undef_seg hull (top + 1 ) (tail_n + 1 ) )
|--
  “ ((point_x ((Znth i l inhabitant))) <= point_bound) ”
.

Definition build_hull_from_sorted_tail_partial_solve_wit_9_pure_split_goal_11 :=
forall (pivot0: Point) (l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pivot: Z) (sorted_tail: Z) (tail_n: Z) (hull: Z) (stk: (@list Point)) (i: Z) (top: Z)  `(Inhabited Point) (PreH1 : (top <= INT_MAX)) (PreH2 : (tail_n <= INT_MAX)) (PreH3 : (i <= INT_MAX)) (PreH4 : ((point_x (pivot0)) <= INT_MAX)) (PreH5 : ((point_y (pivot0)) <= INT_MAX)) (PreH6 : (top >= INT_MIN)) (PreH7 : (tail_n >= INT_MIN)) (PreH8 : (i >= INT_MIN)) (PreH9 : ((point_x (pivot0)) >= INT_MIN)) (PreH10 : ((point_y (pivot0)) >= INT_MIN)) (PreH11 : (top >= 1)) (PreH12 : (0 <= i)) (PreH13 : (i < tail_n)) (PreH14 : (top <= i)) (PreH15 : (0 <= tail_n)) (PreH16 : (tail_n < INT_MAX)) (PreH17 : (tail_n = ((@Zlength Point) (l)))) (PreH18 : ((top + 1 ) = ((@Zlength Point) (((@rev Point) (stk)))))) (PreH19 : (point_polar_sorted pivot0 l )) (PreH20 : (point_in_bound pivot0 )) (PreH21 : (points_in_bound l )) (PreH22 : (points_in_bound ((@rev Point) (stk)) )) (PreH23 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) (build_hull_c_step (l) (i)) X )),
  (PointArray.full sorted_tail tail_n l )
  **  (PointArray.seg hull 0 (top + 1 ) ((@rev Point) (stk)) )
  **  ((&((pivot)  # "Point" ->ₛ "y")) # Int  |-> (point_y (pivot0)))
  **  ((&((pivot)  # "Point" ->ₛ "x")) # Int  |-> (point_x (pivot0)))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "tail_n" ) )) # Int  |-> tail_n)
  **  ((( &( "top" ) )) # Int  |-> top)
  **  ((( &( "pivot" ) )) # Ptr  |-> pivot)
  **  ((( &( "sorted_tail" ) )) # Ptr  |-> sorted_tail)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  (PointArray.undef_seg hull (top + 1 ) (tail_n + 1 ) )
|--
  “ ((-point_bound) <= (point_y ((Znth i l inhabitant)))) ”
.

Definition build_hull_from_sorted_tail_partial_solve_wit_9_pure_split_goal_12 :=
forall (pivot0: Point) (l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pivot: Z) (sorted_tail: Z) (tail_n: Z) (hull: Z) (stk: (@list Point)) (i: Z) (top: Z)  `(Inhabited Point) (PreH1 : (top <= INT_MAX)) (PreH2 : (tail_n <= INT_MAX)) (PreH3 : (i <= INT_MAX)) (PreH4 : ((point_x (pivot0)) <= INT_MAX)) (PreH5 : ((point_y (pivot0)) <= INT_MAX)) (PreH6 : (top >= INT_MIN)) (PreH7 : (tail_n >= INT_MIN)) (PreH8 : (i >= INT_MIN)) (PreH9 : ((point_x (pivot0)) >= INT_MIN)) (PreH10 : ((point_y (pivot0)) >= INT_MIN)) (PreH11 : (top >= 1)) (PreH12 : (0 <= i)) (PreH13 : (i < tail_n)) (PreH14 : (top <= i)) (PreH15 : (0 <= tail_n)) (PreH16 : (tail_n < INT_MAX)) (PreH17 : (tail_n = ((@Zlength Point) (l)))) (PreH18 : ((top + 1 ) = ((@Zlength Point) (((@rev Point) (stk)))))) (PreH19 : (point_polar_sorted pivot0 l )) (PreH20 : (point_in_bound pivot0 )) (PreH21 : (points_in_bound l )) (PreH22 : (points_in_bound ((@rev Point) (stk)) )) (PreH23 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) (build_hull_c_step (l) (i)) X )),
  (PointArray.full sorted_tail tail_n l )
  **  (PointArray.seg hull 0 (top + 1 ) ((@rev Point) (stk)) )
  **  ((&((pivot)  # "Point" ->ₛ "y")) # Int  |-> (point_y (pivot0)))
  **  ((&((pivot)  # "Point" ->ₛ "x")) # Int  |-> (point_x (pivot0)))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "tail_n" ) )) # Int  |-> tail_n)
  **  ((( &( "top" ) )) # Int  |-> top)
  **  ((( &( "pivot" ) )) # Ptr  |-> pivot)
  **  ((( &( "sorted_tail" ) )) # Ptr  |-> sorted_tail)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  (PointArray.undef_seg hull (top + 1 ) (tail_n + 1 ) )
|--
  “ ((point_y ((Znth i l inhabitant))) <= point_bound) ”
.

Definition build_hull_from_sorted_tail_partial_solve_wit_9_aux :=
forall (pivot0: Point) (l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pivot: Z) (sorted_tail: Z) (tail_n: Z) (hull: Z) (stk: (@list Point)) (i: Z) (top: Z)  `(Inhabited Point) (PreH1 : (top >= 1)) (PreH2 : (0 <= i)) (PreH3 : (i < tail_n)) (PreH4 : (top <= i)) (PreH5 : (0 <= tail_n)) (PreH6 : (tail_n < INT_MAX)) (PreH7 : (tail_n = ((@Zlength Point) (l)))) (PreH8 : ((top + 1 ) = ((@Zlength Point) (((@rev Point) (stk)))))) (PreH9 : (point_polar_sorted pivot0 l )) (PreH10 : (point_in_bound pivot0 )) (PreH11 : (points_in_bound l )) (PreH12 : (points_in_bound ((@rev Point) (stk)) )) (PreH13 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) (build_hull_c_step (l) (i)) X )),
  (PointArray.full sorted_tail tail_n l )
  **  (PointArray.seg hull 0 (top + 1 ) ((@rev Point) (stk)) )
  **  ((&((pivot)  # "Point" ->ₛ "y")) # Int  |-> (point_y (pivot0)))
  **  ((&((pivot)  # "Point" ->ₛ "x")) # Int  |-> (point_x (pivot0)))
  **  (PointArray.undef_seg hull (top + 1 ) (tail_n + 1 ) )
|--
  “ ((-point_bound) <= (point_x ((Znth ((top - 1 ) - 0 ) ((@rev Point) (stk)) inhabitant)))) ”
  &&  “ ((point_x ((Znth ((top - 1 ) - 0 ) ((@rev Point) (stk)) inhabitant))) <= point_bound) ”
  &&  “ ((-point_bound) <= (point_y ((Znth ((top - 1 ) - 0 ) ((@rev Point) (stk)) inhabitant)))) ”
  &&  “ ((point_y ((Znth ((top - 1 ) - 0 ) ((@rev Point) (stk)) inhabitant))) <= point_bound) ”
  &&  “ ((-point_bound) <= (point_x ((Znth (top - 0 ) ((@rev Point) (stk)) inhabitant)))) ”
  &&  “ ((point_x ((Znth (top - 0 ) ((@rev Point) (stk)) inhabitant))) <= point_bound) ”
  &&  “ ((-point_bound) <= (point_y ((Znth (top - 0 ) ((@rev Point) (stk)) inhabitant)))) ”
  &&  “ ((point_y ((Znth (top - 0 ) ((@rev Point) (stk)) inhabitant))) <= point_bound) ”
  &&  “ ((-point_bound) <= (point_x ((Znth i l inhabitant)))) ”
  &&  “ ((point_x ((Znth i l inhabitant))) <= point_bound) ”
  &&  “ ((-point_bound) <= (point_y ((Znth i l inhabitant)))) ”
  &&  “ ((point_y ((Znth i l inhabitant))) <= point_bound) ”
  &&  “ (top >= 1) ”
  &&  “ (0 <= i) ”
  &&  “ (i < tail_n) ”
  &&  “ (top <= i) ”
  &&  “ (0 <= tail_n) ”
  &&  “ (tail_n < INT_MAX) ”
  &&  “ (tail_n = ((@Zlength Point) (l))) ”
  &&  “ ((top + 1 ) = ((@Zlength Point) (((@rev Point) (stk))))) ”
  &&  “ (point_polar_sorted pivot0 l ) ”
  &&  “ (point_in_bound pivot0 ) ”
  &&  “ (points_in_bound l ) ”
  &&  “ (points_in_bound ((@rev Point) (stk)) ) ”
  &&  “ ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) (build_hull_c_step (l) (i)) X ) ”
  &&  (PointArray.full sorted_tail tail_n l )
  **  (PointArray.seg hull 0 (top + 1 ) ((@rev Point) (stk)) )
  **  ((&((pivot)  # "Point" ->ₛ "y")) # Int  |-> (point_y (pivot0)))
  **  ((&((pivot)  # "Point" ->ₛ "x")) # Int  |-> (point_x (pivot0)))
  **  (PointArray.undef_seg hull (top + 1 ) (tail_n + 1 ) )
.

Definition build_hull_from_sorted_tail_partial_solve_wit_9 := build_hull_from_sorted_tail_partial_solve_wit_9_pure -> build_hull_from_sorted_tail_partial_solve_wit_9_aux.

Definition build_hull_from_sorted_tail_partial_solve_wit_10 :=
forall (pivot0: Point) (l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pivot: Z) (sorted_tail: Z) (tail_n: Z) (hull: Z) (stk: (@list Point)) (i: Z) (top: Z)  `(Inhabited Point) (PreH1 : (top < 1)) (PreH2 : (0 <= i)) (PreH3 : (i < tail_n)) (PreH4 : (top <= i)) (PreH5 : (0 <= tail_n)) (PreH6 : (tail_n < INT_MAX)) (PreH7 : (tail_n = ((@Zlength Point) (l)))) (PreH8 : ((top + 1 ) = ((@Zlength Point) (((@rev Point) (stk)))))) (PreH9 : (point_polar_sorted pivot0 l )) (PreH10 : (point_in_bound pivot0 )) (PreH11 : (points_in_bound l )) (PreH12 : (points_in_bound ((@rev Point) (stk)) )) (PreH13 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) (build_hull_c_step (l) (i)) X )),
  (store_point pivot pivot0 )
  **  (PointArray.full sorted_tail tail_n l )
  **  (PointArray.seg hull 0 (top + 1 ) ((@rev Point) (stk)) )
  **  (PointArray.undef_seg hull (top + 1 ) (tail_n + 1 ) )
|--
  “ (top < 1) ”
  &&  “ (0 <= i) ”
  &&  “ (i < tail_n) ”
  &&  “ (top <= i) ”
  &&  “ (0 <= tail_n) ”
  &&  “ (tail_n < INT_MAX) ”
  &&  “ (tail_n = ((@Zlength Point) (l))) ”
  &&  “ ((top + 1 ) = ((@Zlength Point) (((@rev Point) (stk))))) ”
  &&  “ (point_polar_sorted pivot0 l ) ”
  &&  “ (point_in_bound pivot0 ) ”
  &&  “ (points_in_bound l ) ”
  &&  “ (points_in_bound ((@rev Point) (stk)) ) ”
  &&  “ ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) (build_hull_c_step (l) (i)) X ) ”
  &&  ((&(((sorted_tail + (i * sizeof( "Point" ))))  # "Point" ->ₛ "x")) # Int  |-> (point_x ((Znth i l inhabitant))))
  **  (PointArray.missing_i sorted_tail i 0 tail_n l )
  **  ((&(((sorted_tail + (i * sizeof( "Point" ))))  # "Point" ->ₛ "y")) # Int  |-> (point_y ((Znth i l inhabitant))))
  **  ((&((pivot)  # "Point" ->ₛ "y")) # Int  |-> (point_y (pivot0)))
  **  ((&((pivot)  # "Point" ->ₛ "x")) # Int  |-> (point_x (pivot0)))
  **  (PointArray.seg hull 0 (top + 1 ) ((@rev Point) (stk)) )
  **  (PointArray.undef_seg hull (top + 1 ) (tail_n + 1 ) )
.

Definition build_hull_from_sorted_tail_partial_solve_wit_11 :=
forall (pivot0: Point) (l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pivot: Z) (sorted_tail: Z) (tail_n: Z) (hull: Z) (stk: (@list Point)) (i: Z) (top: Z)  (PreH1 : (top < 1)) (PreH2 : (0 <= i)) (PreH3 : (i < tail_n)) (PreH4 : (top <= i)) (PreH5 : (0 <= tail_n)) (PreH6 : (tail_n < INT_MAX)) (PreH7 : (tail_n = ((@Zlength Point) (l)))) (PreH8 : ((top + 1 ) = ((@Zlength Point) (((@rev Point) (stk)))))) (PreH9 : (point_polar_sorted pivot0 l )) (PreH10 : (point_in_bound pivot0 )) (PreH11 : (points_in_bound l )) (PreH12 : (points_in_bound ((@rev Point) (stk)) )) (PreH13 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) (build_hull_c_step (l) (i)) X )),
  (PointArray.full sorted_tail tail_n l )
  **  ((&((pivot)  # "Point" ->ₛ "y")) # Int  |-> (point_y (pivot0)))
  **  ((&((pivot)  # "Point" ->ₛ "x")) # Int  |-> (point_x (pivot0)))
  **  (PointArray.seg hull 0 (top + 1 ) ((@rev Point) (stk)) )
  **  (PointArray.undef_seg hull (top + 1 ) (tail_n + 1 ) )
|--
  “ (top < 1) ”
  &&  “ (0 <= i) ”
  &&  “ (i < tail_n) ”
  &&  “ (top <= i) ”
  &&  “ (0 <= tail_n) ”
  &&  “ (tail_n < INT_MAX) ”
  &&  “ (tail_n = ((@Zlength Point) (l))) ”
  &&  “ ((top + 1 ) = ((@Zlength Point) (((@rev Point) (stk))))) ”
  &&  “ (point_polar_sorted pivot0 l ) ”
  &&  “ (point_in_bound pivot0 ) ”
  &&  “ (points_in_bound l ) ”
  &&  “ (points_in_bound ((@rev Point) (stk)) ) ”
  &&  “ ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) (build_hull_c_step (l) (i)) X ) ”
  &&  ((&(((hull + ((top + 1 ) * sizeof( "Point" ))))  # "Point" ->ₛ "x")) # Int  |->_)
  **  (PointArray.undef_seg hull ((top + 1 ) + 1 ) (tail_n + 1 ) )
  **  ((&(((hull + ((top + 1 ) * sizeof( "Point" ))))  # "Point" ->ₛ "y")) # Int  |->_)
  **  (PointArray.full sorted_tail tail_n l )
  **  ((&((pivot)  # "Point" ->ₛ "y")) # Int  |-> (point_y (pivot0)))
  **  ((&((pivot)  # "Point" ->ₛ "x")) # Int  |-> (point_x (pivot0)))
  **  (PointArray.seg hull 0 (top + 1 ) ((@rev Point) (stk)) )
.

Definition build_hull_from_sorted_tail_partial_solve_wit_12 :=
forall (pivot0: Point) (l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pivot: Z) (sorted_tail: Z) (tail_n: Z) (hull: Z) (stk: (@list Point)) (i: Z) (top: Z) (retval: Z)  `(Inhabited Point) (PreH1 : (retval > 0)) (PreH2 : (retval = (point_cross_by_value ((point_x ((Znth ((top - 1 ) - 0 ) ((@rev Point) (stk)) inhabitant)))) ((point_y ((Znth ((top - 1 ) - 0 ) ((@rev Point) (stk)) inhabitant)))) ((point_x ((Znth (top - 0 ) ((@rev Point) (stk)) inhabitant)))) ((point_y ((Znth (top - 0 ) ((@rev Point) (stk)) inhabitant)))) ((point_x ((Znth i l inhabitant)))) ((point_y ((Znth i l inhabitant))))))) (PreH3 : (top >= 1)) (PreH4 : (0 <= i)) (PreH5 : (i < tail_n)) (PreH6 : (top <= i)) (PreH7 : (0 <= tail_n)) (PreH8 : (tail_n < INT_MAX)) (PreH9 : (tail_n = ((@Zlength Point) (l)))) (PreH10 : ((top + 1 ) = ((@Zlength Point) (((@rev Point) (stk)))))) (PreH11 : (point_polar_sorted pivot0 l )) (PreH12 : (point_in_bound pivot0 )) (PreH13 : (points_in_bound l )) (PreH14 : (points_in_bound ((@rev Point) (stk)) )) (PreH15 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) (build_hull_c_step (l) (i)) X )),
  (PointArray.full sorted_tail tail_n l )
  **  (PointArray.seg hull 0 (top + 1 ) ((@rev Point) (stk)) )
  **  ((&((pivot)  # "Point" ->ₛ "y")) # Int  |-> (point_y (pivot0)))
  **  ((&((pivot)  # "Point" ->ₛ "x")) # Int  |-> (point_x (pivot0)))
  **  (PointArray.undef_seg hull (top + 1 ) (tail_n + 1 ) )
|--
  “ (retval > 0) ”
  &&  “ (retval = (point_cross_by_value ((point_x ((Znth ((top - 1 ) - 0 ) ((@rev Point) (stk)) inhabitant)))) ((point_y ((Znth ((top - 1 ) - 0 ) ((@rev Point) (stk)) inhabitant)))) ((point_x ((Znth (top - 0 ) ((@rev Point) (stk)) inhabitant)))) ((point_y ((Znth (top - 0 ) ((@rev Point) (stk)) inhabitant)))) ((point_x ((Znth i l inhabitant)))) ((point_y ((Znth i l inhabitant)))))) ”
  &&  “ (top >= 1) ”
  &&  “ (0 <= i) ”
  &&  “ (i < tail_n) ”
  &&  “ (top <= i) ”
  &&  “ (0 <= tail_n) ”
  &&  “ (tail_n < INT_MAX) ”
  &&  “ (tail_n = ((@Zlength Point) (l))) ”
  &&  “ ((top + 1 ) = ((@Zlength Point) (((@rev Point) (stk))))) ”
  &&  “ (point_polar_sorted pivot0 l ) ”
  &&  “ (point_in_bound pivot0 ) ”
  &&  “ (points_in_bound l ) ”
  &&  “ (points_in_bound ((@rev Point) (stk)) ) ”
  &&  “ ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) (build_hull_c_step (l) (i)) X ) ”
  &&  ((&(((sorted_tail + (i * sizeof( "Point" ))))  # "Point" ->ₛ "x")) # Int  |-> (point_x ((Znth i l inhabitant))))
  **  (PointArray.missing_i sorted_tail i 0 tail_n l )
  **  ((&(((sorted_tail + (i * sizeof( "Point" ))))  # "Point" ->ₛ "y")) # Int  |-> (point_y ((Znth i l inhabitant))))
  **  (PointArray.seg hull 0 (top + 1 ) ((@rev Point) (stk)) )
  **  ((&((pivot)  # "Point" ->ₛ "y")) # Int  |-> (point_y (pivot0)))
  **  ((&((pivot)  # "Point" ->ₛ "x")) # Int  |-> (point_x (pivot0)))
  **  (PointArray.undef_seg hull (top + 1 ) (tail_n + 1 ) )
.

Definition build_hull_from_sorted_tail_partial_solve_wit_13 :=
forall (pivot0: Point) (l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pivot: Z) (sorted_tail: Z) (tail_n: Z) (hull: Z) (stk: (@list Point)) (i: Z) (top: Z) (retval: Z)  `(Inhabited Point) (PreH1 : (retval > 0)) (PreH2 : (retval = (point_cross_by_value ((point_x ((Znth ((top - 1 ) - 0 ) ((@rev Point) (stk)) inhabitant)))) ((point_y ((Znth ((top - 1 ) - 0 ) ((@rev Point) (stk)) inhabitant)))) ((point_x ((Znth (top - 0 ) ((@rev Point) (stk)) inhabitant)))) ((point_y ((Znth (top - 0 ) ((@rev Point) (stk)) inhabitant)))) ((point_x ((Znth i l inhabitant)))) ((point_y ((Znth i l inhabitant))))))) (PreH3 : (top >= 1)) (PreH4 : (0 <= i)) (PreH5 : (i < tail_n)) (PreH6 : (top <= i)) (PreH7 : (0 <= tail_n)) (PreH8 : (tail_n < INT_MAX)) (PreH9 : (tail_n = ((@Zlength Point) (l)))) (PreH10 : ((top + 1 ) = ((@Zlength Point) (((@rev Point) (stk)))))) (PreH11 : (point_polar_sorted pivot0 l )) (PreH12 : (point_in_bound pivot0 )) (PreH13 : (points_in_bound l )) (PreH14 : (points_in_bound ((@rev Point) (stk)) )) (PreH15 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) (build_hull_c_step (l) (i)) X )),
  (PointArray.full sorted_tail tail_n l )
  **  (PointArray.seg hull 0 (top + 1 ) ((@rev Point) (stk)) )
  **  ((&((pivot)  # "Point" ->ₛ "y")) # Int  |-> (point_y (pivot0)))
  **  ((&((pivot)  # "Point" ->ₛ "x")) # Int  |-> (point_x (pivot0)))
  **  (PointArray.undef_seg hull (top + 1 ) (tail_n + 1 ) )
|--
  “ (retval > 0) ”
  &&  “ (retval = (point_cross_by_value ((point_x ((Znth ((top - 1 ) - 0 ) ((@rev Point) (stk)) inhabitant)))) ((point_y ((Znth ((top - 1 ) - 0 ) ((@rev Point) (stk)) inhabitant)))) ((point_x ((Znth (top - 0 ) ((@rev Point) (stk)) inhabitant)))) ((point_y ((Znth (top - 0 ) ((@rev Point) (stk)) inhabitant)))) ((point_x ((Znth i l inhabitant)))) ((point_y ((Znth i l inhabitant)))))) ”
  &&  “ (top >= 1) ”
  &&  “ (0 <= i) ”
  &&  “ (i < tail_n) ”
  &&  “ (top <= i) ”
  &&  “ (0 <= tail_n) ”
  &&  “ (tail_n < INT_MAX) ”
  &&  “ (tail_n = ((@Zlength Point) (l))) ”
  &&  “ ((top + 1 ) = ((@Zlength Point) (((@rev Point) (stk))))) ”
  &&  “ (point_polar_sorted pivot0 l ) ”
  &&  “ (point_in_bound pivot0 ) ”
  &&  “ (points_in_bound l ) ”
  &&  “ (points_in_bound ((@rev Point) (stk)) ) ”
  &&  “ ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) (build_hull_c_step (l) (i)) X ) ”
  &&  ((&(((hull + ((top + 1 ) * sizeof( "Point" ))))  # "Point" ->ₛ "x")) # Int  |->_)
  **  (PointArray.undef_seg hull ((top + 1 ) + 1 ) (tail_n + 1 ) )
  **  ((&(((hull + ((top + 1 ) * sizeof( "Point" ))))  # "Point" ->ₛ "y")) # Int  |->_)
  **  (PointArray.full sorted_tail tail_n l )
  **  (PointArray.seg hull 0 (top + 1 ) ((@rev Point) (stk)) )
  **  ((&((pivot)  # "Point" ->ₛ "y")) # Int  |-> (point_y (pivot0)))
  **  ((&((pivot)  # "Point" ->ₛ "x")) # Int  |-> (point_x (pivot0)))
.

Definition build_hull_from_sorted_tail_partial_solve_wit_14 :=
forall (pivot0: Point) (l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pivot: Z) (sorted_tail: Z) (tail_n: Z) (hull: Z) (stk: (@list Point)) (i: Z) (top: Z)  `(Inhabited Point) (PreH1 : (top < 1)) (PreH2 : (0 <= i)) (PreH3 : (i < tail_n)) (PreH4 : (top <= i)) (PreH5 : (0 <= tail_n)) (PreH6 : (tail_n < INT_MAX)) (PreH7 : (tail_n = ((@Zlength Point) (l)))) (PreH8 : ((top + 1 ) = ((@Zlength Point) (((@rev Point) (stk)))))) (PreH9 : (point_polar_sorted pivot0 l )) (PreH10 : (point_in_bound pivot0 )) (PreH11 : (points_in_bound l )) (PreH12 : (points_in_bound ((@rev Point) (stk)) )) (PreH13 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) (build_hull_c_step (l) (i)) X )),
  ((&(((hull + ((top + 1 ) * sizeof( "Point" ))))  # "Point" ->ₛ "x")) # Int  |-> (point_x ((Znth i l inhabitant))))
  **  (PointArray.undef_seg hull ((top + 1 ) + 1 ) (tail_n + 1 ) )
  **  ((&(((hull + ((top + 1 ) * sizeof( "Point" ))))  # "Point" ->ₛ "y")) # Int  |->_)
  **  (PointArray.full sorted_tail tail_n l )
  **  ((&((pivot)  # "Point" ->ₛ "y")) # Int  |-> (point_y (pivot0)))
  **  ((&((pivot)  # "Point" ->ₛ "x")) # Int  |-> (point_x (pivot0)))
  **  (PointArray.seg hull 0 (top + 1 ) ((@rev Point) (stk)) )
|--
  “ (top < 1) ”
  &&  “ (0 <= i) ”
  &&  “ (i < tail_n) ”
  &&  “ (top <= i) ”
  &&  “ (0 <= tail_n) ”
  &&  “ (tail_n < INT_MAX) ”
  &&  “ (tail_n = ((@Zlength Point) (l))) ”
  &&  “ ((top + 1 ) = ((@Zlength Point) (((@rev Point) (stk))))) ”
  &&  “ (point_polar_sorted pivot0 l ) ”
  &&  “ (point_in_bound pivot0 ) ”
  &&  “ (points_in_bound l ) ”
  &&  “ (points_in_bound ((@rev Point) (stk)) ) ”
  &&  “ ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) (build_hull_c_step (l) (i)) X ) ”
  &&  ((&(((sorted_tail + (i * sizeof( "Point" ))))  # "Point" ->ₛ "y")) # Int  |-> (point_y ((Znth i l inhabitant))))
  **  (PointArray.missing_i sorted_tail i 0 tail_n l )
  **  ((&(((sorted_tail + (i * sizeof( "Point" ))))  # "Point" ->ₛ "x")) # Int  |-> (point_x ((Znth i l inhabitant))))
  **  ((&(((hull + ((top + 1 ) * sizeof( "Point" ))))  # "Point" ->ₛ "x")) # Int  |-> (point_x ((Znth i l inhabitant))))
  **  (PointArray.undef_seg hull ((top + 1 ) + 1 ) (tail_n + 1 ) )
  **  ((&(((hull + ((top + 1 ) * sizeof( "Point" ))))  # "Point" ->ₛ "y")) # Int  |->_)
  **  ((&((pivot)  # "Point" ->ₛ "y")) # Int  |-> (point_y (pivot0)))
  **  ((&((pivot)  # "Point" ->ₛ "x")) # Int  |-> (point_x (pivot0)))
  **  (PointArray.seg hull 0 (top + 1 ) ((@rev Point) (stk)) )
.

Definition build_hull_from_sorted_tail_partial_solve_wit_15 :=
forall (pivot0: Point) (l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pivot: Z) (sorted_tail: Z) (tail_n: Z) (hull: Z) (stk: (@list Point)) (i: Z) (top: Z) (retval: Z)  `(Inhabited Point) (PreH1 : (retval > 0)) (PreH2 : (retval = (point_cross_by_value ((point_x ((Znth ((top - 1 ) - 0 ) ((@rev Point) (stk)) inhabitant)))) ((point_y ((Znth ((top - 1 ) - 0 ) ((@rev Point) (stk)) inhabitant)))) ((point_x ((Znth (top - 0 ) ((@rev Point) (stk)) inhabitant)))) ((point_y ((Znth (top - 0 ) ((@rev Point) (stk)) inhabitant)))) ((point_x ((Znth i l inhabitant)))) ((point_y ((Znth i l inhabitant))))))) (PreH3 : (top >= 1)) (PreH4 : (0 <= i)) (PreH5 : (i < tail_n)) (PreH6 : (top <= i)) (PreH7 : (0 <= tail_n)) (PreH8 : (tail_n < INT_MAX)) (PreH9 : (tail_n = ((@Zlength Point) (l)))) (PreH10 : ((top + 1 ) = ((@Zlength Point) (((@rev Point) (stk)))))) (PreH11 : (point_polar_sorted pivot0 l )) (PreH12 : (point_in_bound pivot0 )) (PreH13 : (points_in_bound l )) (PreH14 : (points_in_bound ((@rev Point) (stk)) )) (PreH15 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) (build_hull_c_step (l) (i)) X )),
  ((&(((hull + ((top + 1 ) * sizeof( "Point" ))))  # "Point" ->ₛ "x")) # Int  |-> (point_x ((Znth i l inhabitant))))
  **  (PointArray.undef_seg hull ((top + 1 ) + 1 ) (tail_n + 1 ) )
  **  ((&(((hull + ((top + 1 ) * sizeof( "Point" ))))  # "Point" ->ₛ "y")) # Int  |->_)
  **  (PointArray.full sorted_tail tail_n l )
  **  (PointArray.seg hull 0 (top + 1 ) ((@rev Point) (stk)) )
  **  ((&((pivot)  # "Point" ->ₛ "y")) # Int  |-> (point_y (pivot0)))
  **  ((&((pivot)  # "Point" ->ₛ "x")) # Int  |-> (point_x (pivot0)))
|--
  “ (retval > 0) ”
  &&  “ (retval = (point_cross_by_value ((point_x ((Znth ((top - 1 ) - 0 ) ((@rev Point) (stk)) inhabitant)))) ((point_y ((Znth ((top - 1 ) - 0 ) ((@rev Point) (stk)) inhabitant)))) ((point_x ((Znth (top - 0 ) ((@rev Point) (stk)) inhabitant)))) ((point_y ((Znth (top - 0 ) ((@rev Point) (stk)) inhabitant)))) ((point_x ((Znth i l inhabitant)))) ((point_y ((Znth i l inhabitant)))))) ”
  &&  “ (top >= 1) ”
  &&  “ (0 <= i) ”
  &&  “ (i < tail_n) ”
  &&  “ (top <= i) ”
  &&  “ (0 <= tail_n) ”
  &&  “ (tail_n < INT_MAX) ”
  &&  “ (tail_n = ((@Zlength Point) (l))) ”
  &&  “ ((top + 1 ) = ((@Zlength Point) (((@rev Point) (stk))))) ”
  &&  “ (point_polar_sorted pivot0 l ) ”
  &&  “ (point_in_bound pivot0 ) ”
  &&  “ (points_in_bound l ) ”
  &&  “ (points_in_bound ((@rev Point) (stk)) ) ”
  &&  “ ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) (build_hull_c_step (l) (i)) X ) ”
  &&  ((&(((sorted_tail + (i * sizeof( "Point" ))))  # "Point" ->ₛ "y")) # Int  |-> (point_y ((Znth i l inhabitant))))
  **  (PointArray.missing_i sorted_tail i 0 tail_n l )
  **  ((&(((sorted_tail + (i * sizeof( "Point" ))))  # "Point" ->ₛ "x")) # Int  |-> (point_x ((Znth i l inhabitant))))
  **  ((&(((hull + ((top + 1 ) * sizeof( "Point" ))))  # "Point" ->ₛ "x")) # Int  |-> (point_x ((Znth i l inhabitant))))
  **  (PointArray.undef_seg hull ((top + 1 ) + 1 ) (tail_n + 1 ) )
  **  ((&(((hull + ((top + 1 ) * sizeof( "Point" ))))  # "Point" ->ₛ "y")) # Int  |->_)
  **  (PointArray.seg hull 0 (top + 1 ) ((@rev Point) (stk)) )
  **  ((&((pivot)  # "Point" ->ₛ "y")) # Int  |-> (point_y (pivot0)))
  **  ((&((pivot)  # "Point" ->ₛ "x")) # Int  |-> (point_x (pivot0)))
.

(*----- Function swap_points -----*)

Definition swap_points_return_wit_1 :=
(
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (i: Z) (j: Z)  `(Inhabited Point) (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= j)) (PreH4 : (j < n)) (PreH5 : (i <> j)) (PreH6 : (((@Zlength Point) (pts_l)) = n)),
  (PointArray.full pts n ((@replace_Znth Point) (j) ((point_mk ((point_x ((Znth j ((@replace_Znth Point) (j) ((point_mk ((point_x ((Znth i pts_l inhabitant)))) ((point_y ((Znth j ((@replace_Znth Point) (i) ((point_mk ((point_x ((Znth i ((@replace_Znth Point) (i) ((point_mk ((point_x ((Znth j pts_l inhabitant)))) ((point_y ((Znth i pts_l inhabitant)))))) (pts_l)) inhabitant)))) ((point_y ((Znth j ((@replace_Znth Point) (i) ((point_mk ((point_x ((Znth j pts_l inhabitant)))) ((point_y ((Znth i pts_l inhabitant)))))) (pts_l)) inhabitant)))))) (((@replace_Znth Point) (i) ((point_mk ((point_x ((Znth j pts_l inhabitant)))) ((point_y ((Znth i pts_l inhabitant)))))) (pts_l)))) inhabitant)))))) (((@replace_Znth Point) (i) ((point_mk ((point_x ((Znth i ((@replace_Znth Point) (i) ((point_mk ((point_x ((Znth j pts_l inhabitant)))) ((point_y ((Znth i pts_l inhabitant)))))) (pts_l)) inhabitant)))) ((point_y ((Znth j ((@replace_Znth Point) (i) ((point_mk ((point_x ((Znth j pts_l inhabitant)))) ((point_y ((Znth i pts_l inhabitant)))))) (pts_l)) inhabitant)))))) (((@replace_Znth Point) (i) ((point_mk ((point_x ((Znth j pts_l inhabitant)))) ((point_y ((Znth i pts_l inhabitant)))))) (pts_l)))))) inhabitant)))) ((point_y ((Znth i pts_l inhabitant)))))) (((@replace_Znth Point) (j) ((point_mk ((point_x ((Znth i pts_l inhabitant)))) ((point_y ((Znth j ((@replace_Znth Point) (i) ((point_mk ((point_x ((Znth i ((@replace_Znth Point) (i) ((point_mk ((point_x ((Znth j pts_l inhabitant)))) ((point_y ((Znth i pts_l inhabitant)))))) (pts_l)) inhabitant)))) ((point_y ((Znth j ((@replace_Znth Point) (i) ((point_mk ((point_x ((Znth j pts_l inhabitant)))) ((point_y ((Znth i pts_l inhabitant)))))) (pts_l)) inhabitant)))))) (((@replace_Znth Point) (i) ((point_mk ((point_x ((Znth j pts_l inhabitant)))) ((point_y ((Znth i pts_l inhabitant)))))) (pts_l)))) inhabitant)))))) (((@replace_Znth Point) (i) ((point_mk ((point_x ((Znth i ((@replace_Znth Point) (i) ((point_mk ((point_x ((Znth j pts_l inhabitant)))) ((point_y ((Znth i pts_l inhabitant)))))) (pts_l)) inhabitant)))) ((point_y ((Znth j ((@replace_Znth Point) (i) ((point_mk ((point_x ((Znth j pts_l inhabitant)))) ((point_y ((Znth i pts_l inhabitant)))))) (pts_l)) inhabitant)))))) (((@replace_Znth Point) (i) ((point_mk ((point_x ((Znth j pts_l inhabitant)))) ((point_y ((Znth i pts_l inhabitant)))))) (pts_l)))))))) )
|--
  “ (((@Zlength Point) (pts_l)) = n) ”
  &&  (PointArray.full pts n (point_swap (pts_l) (i) (j)) )
) \/
(
forall (pts_l: (@list Point)) (n: Z) (i: Z) (j: Z)  `(Inhabited Point) (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= j)) (PreH4 : (j < n)) (PreH5 : (i <> j)) (PreH6 : (((@Zlength Point) (pts_l)) = n)),
  TT && emp 
|--
  “ (((@replace_Znth Point) (j) ((point_mk ((point_x ((Znth j ((@replace_Znth Point) (j) ((point_mk ((point_x ((Znth i pts_l inhabitant)))) ((point_y ((Znth j ((@replace_Znth Point) (i) ((point_mk ((point_x ((Znth i ((@replace_Znth Point) (i) ((point_mk ((point_x ((Znth j pts_l inhabitant)))) ((point_y ((Znth i pts_l inhabitant)))))) (pts_l)) inhabitant)))) ((point_y ((Znth j ((@replace_Znth Point) (i) ((point_mk ((point_x ((Znth j pts_l inhabitant)))) ((point_y ((Znth i pts_l inhabitant)))))) (pts_l)) inhabitant)))))) (((@replace_Znth Point) (i) ((point_mk ((point_x ((Znth j pts_l inhabitant)))) ((point_y ((Znth i pts_l inhabitant)))))) (pts_l)))) inhabitant)))))) (((@replace_Znth Point) (i) ((point_mk ((point_x ((Znth i ((@replace_Znth Point) (i) ((point_mk ((point_x ((Znth j pts_l inhabitant)))) ((point_y ((Znth i pts_l inhabitant)))))) (pts_l)) inhabitant)))) ((point_y ((Znth j ((@replace_Znth Point) (i) ((point_mk ((point_x ((Znth j pts_l inhabitant)))) ((point_y ((Znth i pts_l inhabitant)))))) (pts_l)) inhabitant)))))) (((@replace_Znth Point) (i) ((point_mk ((point_x ((Znth j pts_l inhabitant)))) ((point_y ((Znth i pts_l inhabitant)))))) (pts_l)))))) inhabitant)))) ((point_y ((Znth i pts_l inhabitant)))))) (((@replace_Znth Point) (j) ((point_mk ((point_x ((Znth i pts_l inhabitant)))) ((point_y ((Znth j ((@replace_Znth Point) (i) ((point_mk ((point_x ((Znth i ((@replace_Znth Point) (i) ((point_mk ((point_x ((Znth j pts_l inhabitant)))) ((point_y ((Znth i pts_l inhabitant)))))) (pts_l)) inhabitant)))) ((point_y ((Znth j ((@replace_Znth Point) (i) ((point_mk ((point_x ((Znth j pts_l inhabitant)))) ((point_y ((Znth i pts_l inhabitant)))))) (pts_l)) inhabitant)))))) (((@replace_Znth Point) (i) ((point_mk ((point_x ((Znth j pts_l inhabitant)))) ((point_y ((Znth i pts_l inhabitant)))))) (pts_l)))) inhabitant)))))) (((@replace_Znth Point) (i) ((point_mk ((point_x ((Znth i ((@replace_Znth Point) (i) ((point_mk ((point_x ((Znth j pts_l inhabitant)))) ((point_y ((Znth i pts_l inhabitant)))))) (pts_l)) inhabitant)))) ((point_y ((Znth j ((@replace_Znth Point) (i) ((point_mk ((point_x ((Znth j pts_l inhabitant)))) ((point_y ((Znth i pts_l inhabitant)))))) (pts_l)) inhabitant)))))) (((@replace_Znth Point) (i) ((point_mk ((point_x ((Znth j pts_l inhabitant)))) ((point_y ((Znth i pts_l inhabitant)))))) (pts_l)))))))) = (point_swap (pts_l) (i) (j))) ”
  &&  emp
).

Definition swap_points_return_wit_1_split_goal_1 :=
forall (pts_l: (@list Point)) (n: Z) (i: Z) (j: Z)  `(Inhabited Point) (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= j)) (PreH4 : (j < n)) (PreH5 : (i <> j)) (PreH6 : (((@Zlength Point) (pts_l)) = n)),
  (((@replace_Znth Point) (j) ((point_mk ((point_x ((Znth j ((@replace_Znth Point) (j) ((point_mk ((point_x ((Znth i pts_l inhabitant)))) ((point_y ((Znth j ((@replace_Znth Point) (i) ((point_mk ((point_x ((Znth i ((@replace_Znth Point) (i) ((point_mk ((point_x ((Znth j pts_l inhabitant)))) ((point_y ((Znth i pts_l inhabitant)))))) (pts_l)) inhabitant)))) ((point_y ((Znth j ((@replace_Znth Point) (i) ((point_mk ((point_x ((Znth j pts_l inhabitant)))) ((point_y ((Znth i pts_l inhabitant)))))) (pts_l)) inhabitant)))))) (((@replace_Znth Point) (i) ((point_mk ((point_x ((Znth j pts_l inhabitant)))) ((point_y ((Znth i pts_l inhabitant)))))) (pts_l)))) inhabitant)))))) (((@replace_Znth Point) (i) ((point_mk ((point_x ((Znth i ((@replace_Znth Point) (i) ((point_mk ((point_x ((Znth j pts_l inhabitant)))) ((point_y ((Znth i pts_l inhabitant)))))) (pts_l)) inhabitant)))) ((point_y ((Znth j ((@replace_Znth Point) (i) ((point_mk ((point_x ((Znth j pts_l inhabitant)))) ((point_y ((Znth i pts_l inhabitant)))))) (pts_l)) inhabitant)))))) (((@replace_Znth Point) (i) ((point_mk ((point_x ((Znth j pts_l inhabitant)))) ((point_y ((Znth i pts_l inhabitant)))))) (pts_l)))))) inhabitant)))) ((point_y ((Znth i pts_l inhabitant)))))) (((@replace_Znth Point) (j) ((point_mk ((point_x ((Znth i pts_l inhabitant)))) ((point_y ((Znth j ((@replace_Znth Point) (i) ((point_mk ((point_x ((Znth i ((@replace_Znth Point) (i) ((point_mk ((point_x ((Znth j pts_l inhabitant)))) ((point_y ((Znth i pts_l inhabitant)))))) (pts_l)) inhabitant)))) ((point_y ((Znth j ((@replace_Znth Point) (i) ((point_mk ((point_x ((Znth j pts_l inhabitant)))) ((point_y ((Znth i pts_l inhabitant)))))) (pts_l)) inhabitant)))))) (((@replace_Znth Point) (i) ((point_mk ((point_x ((Znth j pts_l inhabitant)))) ((point_y ((Znth i pts_l inhabitant)))))) (pts_l)))) inhabitant)))))) (((@replace_Znth Point) (i) ((point_mk ((point_x ((Znth i ((@replace_Znth Point) (i) ((point_mk ((point_x ((Znth j pts_l inhabitant)))) ((point_y ((Znth i pts_l inhabitant)))))) (pts_l)) inhabitant)))) ((point_y ((Znth j ((@replace_Znth Point) (i) ((point_mk ((point_x ((Znth j pts_l inhabitant)))) ((point_y ((Znth i pts_l inhabitant)))))) (pts_l)) inhabitant)))))) (((@replace_Znth Point) (i) ((point_mk ((point_x ((Znth j pts_l inhabitant)))) ((point_y ((Znth i pts_l inhabitant)))))) (pts_l)))))))) = (point_swap (pts_l) (i) (j)))
.

Definition swap_points_partial_solve_wit_1 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (i: Z) (j: Z)  `(Inhabited Point) (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= j)) (PreH4 : (j < n)) (PreH5 : (i <> j)) (PreH6 : (((@Zlength Point) (pts_l)) = n)),
  (PointArray.full pts n pts_l )
|--
  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < n) ”
  &&  “ (i <> j) ”
  &&  “ (((@Zlength Point) (pts_l)) = n) ”
  &&  ((&(((pts + (i * sizeof( "Point" ))))  # "Point" ->ₛ "x")) # Int  |-> (point_x ((Znth i pts_l inhabitant))))
  **  (PointArray.missing_i pts i 0 n pts_l )
  **  ((&(((pts + (i * sizeof( "Point" ))))  # "Point" ->ₛ "y")) # Int  |-> (point_y ((Znth i pts_l inhabitant))))
.

Definition swap_points_partial_solve_wit_2 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (i: Z) (j: Z)  `(Inhabited Point) (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= j)) (PreH4 : (j < n)) (PreH5 : (i <> j)) (PreH6 : (((@Zlength Point) (pts_l)) = n)),
  (PointArray.full pts n pts_l )
|--
  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < n) ”
  &&  “ (i <> j) ”
  &&  “ (((@Zlength Point) (pts_l)) = n) ”
  &&  ((&(((pts + (i * sizeof( "Point" ))))  # "Point" ->ₛ "y")) # Int  |-> (point_y ((Znth i pts_l inhabitant))))
  **  (PointArray.missing_i pts i 0 n pts_l )
  **  ((&(((pts + (i * sizeof( "Point" ))))  # "Point" ->ₛ "x")) # Int  |-> (point_x ((Znth i pts_l inhabitant))))
.

Definition swap_points_partial_solve_wit_3 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (i: Z) (j: Z)  `(Inhabited Point) (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= j)) (PreH4 : (j < n)) (PreH5 : (i <> j)) (PreH6 : (((@Zlength Point) (pts_l)) = n)),
  (PointArray.full pts n pts_l )
|--
  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < n) ”
  &&  “ (i <> j) ”
  &&  “ (((@Zlength Point) (pts_l)) = n) ”
  &&  ((&(((pts + (j * sizeof( "Point" ))))  # "Point" ->ₛ "x")) # Int  |-> (point_x ((Znth j pts_l inhabitant))))
  **  (PointArray.missing_i pts j 0 n pts_l )
  **  ((&(((pts + (j * sizeof( "Point" ))))  # "Point" ->ₛ "y")) # Int  |-> (point_y ((Znth j pts_l inhabitant))))
.

Definition swap_points_partial_solve_wit_4 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (i: Z) (j: Z)  `(Inhabited Point) (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= j)) (PreH4 : (j < n)) (PreH5 : (i <> j)) (PreH6 : (((@Zlength Point) (pts_l)) = n)),
  (PointArray.full pts n pts_l )
|--
  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < n) ”
  &&  “ (i <> j) ”
  &&  “ (((@Zlength Point) (pts_l)) = n) ”
  &&  ((&(((pts + (i * sizeof( "Point" ))))  # "Point" ->ₛ "x")) # Int  |->_)
  **  (PointArray.missing_i pts i 0 n pts_l )
  **  ((&(((pts + (i * sizeof( "Point" ))))  # "Point" ->ₛ "y")) # Int  |-> (point_y ((Znth i pts_l inhabitant))))
.

Definition swap_points_partial_solve_wit_5 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (i: Z) (j: Z)  `(Inhabited Point) (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= j)) (PreH4 : (j < n)) (PreH5 : (i <> j)) (PreH6 : (((@Zlength Point) (pts_l)) = n)),
  (PointArray.full pts n ((@replace_Znth Point) (i) ((point_mk ((point_x ((Znth j pts_l inhabitant)))) ((point_y ((Znth i pts_l inhabitant)))))) (pts_l)) )
|--
  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < n) ”
  &&  “ (i <> j) ”
  &&  “ (((@Zlength Point) (pts_l)) = n) ”
  &&  ((&(((pts + (j * sizeof( "Point" ))))  # "Point" ->ₛ "y")) # Int  |-> (point_y ((Znth j ((@replace_Znth Point) (i) ((point_mk ((point_x ((Znth j pts_l inhabitant)))) ((point_y ((Znth i pts_l inhabitant)))))) (pts_l)) inhabitant))))
  **  (PointArray.missing_i pts j 0 n ((@replace_Znth Point) (i) ((point_mk ((point_x ((Znth j pts_l inhabitant)))) ((point_y ((Znth i pts_l inhabitant)))))) (pts_l)) )
  **  ((&(((pts + (j * sizeof( "Point" ))))  # "Point" ->ₛ "x")) # Int  |-> (point_x ((Znth j ((@replace_Znth Point) (i) ((point_mk ((point_x ((Znth j pts_l inhabitant)))) ((point_y ((Znth i pts_l inhabitant)))))) (pts_l)) inhabitant))))
.

Definition swap_points_partial_solve_wit_6 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (i: Z) (j: Z)  `(Inhabited Point) (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= j)) (PreH4 : (j < n)) (PreH5 : (i <> j)) (PreH6 : (((@Zlength Point) (pts_l)) = n)),
  (PointArray.full pts n ((@replace_Znth Point) (i) ((point_mk ((point_x ((Znth j pts_l inhabitant)))) ((point_y ((Znth i pts_l inhabitant)))))) (pts_l)) )
|--
  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < n) ”
  &&  “ (i <> j) ”
  &&  “ (((@Zlength Point) (pts_l)) = n) ”
  &&  ((&(((pts + (i * sizeof( "Point" ))))  # "Point" ->ₛ "y")) # Int  |->_)
  **  (PointArray.missing_i pts i 0 n ((@replace_Znth Point) (i) ((point_mk ((point_x ((Znth j pts_l inhabitant)))) ((point_y ((Znth i pts_l inhabitant)))))) (pts_l)) )
  **  ((&(((pts + (i * sizeof( "Point" ))))  # "Point" ->ₛ "x")) # Int  |-> (point_x ((Znth i ((@replace_Znth Point) (i) ((point_mk ((point_x ((Znth j pts_l inhabitant)))) ((point_y ((Znth i pts_l inhabitant)))))) (pts_l)) inhabitant))))
.

Definition swap_points_partial_solve_wit_7 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (i: Z) (j: Z)  `(Inhabited Point) (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= j)) (PreH4 : (j < n)) (PreH5 : (i <> j)) (PreH6 : (((@Zlength Point) (pts_l)) = n)),
  (PointArray.full pts n ((@replace_Znth Point) (i) ((point_mk ((point_x ((Znth i ((@replace_Znth Point) (i) ((point_mk ((point_x ((Znth j pts_l inhabitant)))) ((point_y ((Znth i pts_l inhabitant)))))) (pts_l)) inhabitant)))) ((point_y ((Znth j ((@replace_Znth Point) (i) ((point_mk ((point_x ((Znth j pts_l inhabitant)))) ((point_y ((Znth i pts_l inhabitant)))))) (pts_l)) inhabitant)))))) (((@replace_Znth Point) (i) ((point_mk ((point_x ((Znth j pts_l inhabitant)))) ((point_y ((Znth i pts_l inhabitant)))))) (pts_l)))) )
|--
  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < n) ”
  &&  “ (i <> j) ”
  &&  “ (((@Zlength Point) (pts_l)) = n) ”
  &&  ((&(((pts + (j * sizeof( "Point" ))))  # "Point" ->ₛ "x")) # Int  |->_)
  **  (PointArray.missing_i pts j 0 n ((@replace_Znth Point) (i) ((point_mk ((point_x ((Znth i ((@replace_Znth Point) (i) ((point_mk ((point_x ((Znth j pts_l inhabitant)))) ((point_y ((Znth i pts_l inhabitant)))))) (pts_l)) inhabitant)))) ((point_y ((Znth j ((@replace_Znth Point) (i) ((point_mk ((point_x ((Znth j pts_l inhabitant)))) ((point_y ((Znth i pts_l inhabitant)))))) (pts_l)) inhabitant)))))) (((@replace_Znth Point) (i) ((point_mk ((point_x ((Znth j pts_l inhabitant)))) ((point_y ((Znth i pts_l inhabitant)))))) (pts_l)))) )
  **  ((&(((pts + (j * sizeof( "Point" ))))  # "Point" ->ₛ "y")) # Int  |-> (point_y ((Znth j ((@replace_Znth Point) (i) ((point_mk ((point_x ((Znth i ((@replace_Znth Point) (i) ((point_mk ((point_x ((Znth j pts_l inhabitant)))) ((point_y ((Znth i pts_l inhabitant)))))) (pts_l)) inhabitant)))) ((point_y ((Znth j ((@replace_Znth Point) (i) ((point_mk ((point_x ((Znth j pts_l inhabitant)))) ((point_y ((Znth i pts_l inhabitant)))))) (pts_l)) inhabitant)))))) (((@replace_Znth Point) (i) ((point_mk ((point_x ((Znth j pts_l inhabitant)))) ((point_y ((Znth i pts_l inhabitant)))))) (pts_l)))) inhabitant))))
.

Definition swap_points_partial_solve_wit_8 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (i: Z) (j: Z)  `(Inhabited Point) (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= j)) (PreH4 : (j < n)) (PreH5 : (i <> j)) (PreH6 : (((@Zlength Point) (pts_l)) = n)),
  (PointArray.full pts n ((@replace_Znth Point) (j) ((point_mk ((point_x ((Znth i pts_l inhabitant)))) ((point_y ((Znth j ((@replace_Znth Point) (i) ((point_mk ((point_x ((Znth i ((@replace_Znth Point) (i) ((point_mk ((point_x ((Znth j pts_l inhabitant)))) ((point_y ((Znth i pts_l inhabitant)))))) (pts_l)) inhabitant)))) ((point_y ((Znth j ((@replace_Znth Point) (i) ((point_mk ((point_x ((Znth j pts_l inhabitant)))) ((point_y ((Znth i pts_l inhabitant)))))) (pts_l)) inhabitant)))))) (((@replace_Znth Point) (i) ((point_mk ((point_x ((Znth j pts_l inhabitant)))) ((point_y ((Znth i pts_l inhabitant)))))) (pts_l)))) inhabitant)))))) (((@replace_Znth Point) (i) ((point_mk ((point_x ((Znth i ((@replace_Znth Point) (i) ((point_mk ((point_x ((Znth j pts_l inhabitant)))) ((point_y ((Znth i pts_l inhabitant)))))) (pts_l)) inhabitant)))) ((point_y ((Znth j ((@replace_Znth Point) (i) ((point_mk ((point_x ((Znth j pts_l inhabitant)))) ((point_y ((Znth i pts_l inhabitant)))))) (pts_l)) inhabitant)))))) (((@replace_Znth Point) (i) ((point_mk ((point_x ((Znth j pts_l inhabitant)))) ((point_y ((Znth i pts_l inhabitant)))))) (pts_l)))))) )
|--
  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < n) ”
  &&  “ (i <> j) ”
  &&  “ (((@Zlength Point) (pts_l)) = n) ”
  &&  ((&(((pts + (j * sizeof( "Point" ))))  # "Point" ->ₛ "y")) # Int  |->_)
  **  (PointArray.missing_i pts j 0 n ((@replace_Znth Point) (j) ((point_mk ((point_x ((Znth i pts_l inhabitant)))) ((point_y ((Znth j ((@replace_Znth Point) (i) ((point_mk ((point_x ((Znth i ((@replace_Znth Point) (i) ((point_mk ((point_x ((Znth j pts_l inhabitant)))) ((point_y ((Znth i pts_l inhabitant)))))) (pts_l)) inhabitant)))) ((point_y ((Znth j ((@replace_Znth Point) (i) ((point_mk ((point_x ((Znth j pts_l inhabitant)))) ((point_y ((Znth i pts_l inhabitant)))))) (pts_l)) inhabitant)))))) (((@replace_Znth Point) (i) ((point_mk ((point_x ((Znth j pts_l inhabitant)))) ((point_y ((Znth i pts_l inhabitant)))))) (pts_l)))) inhabitant)))))) (((@replace_Znth Point) (i) ((point_mk ((point_x ((Znth i ((@replace_Znth Point) (i) ((point_mk ((point_x ((Znth j pts_l inhabitant)))) ((point_y ((Znth i pts_l inhabitant)))))) (pts_l)) inhabitant)))) ((point_y ((Znth j ((@replace_Znth Point) (i) ((point_mk ((point_x ((Znth j pts_l inhabitant)))) ((point_y ((Znth i pts_l inhabitant)))))) (pts_l)) inhabitant)))))) (((@replace_Znth Point) (i) ((point_mk ((point_x ((Znth j pts_l inhabitant)))) ((point_y ((Znth i pts_l inhabitant)))))) (pts_l)))))) )
  **  ((&(((pts + (j * sizeof( "Point" ))))  # "Point" ->ₛ "x")) # Int  |-> (point_x ((Znth j ((@replace_Znth Point) (j) ((point_mk ((point_x ((Znth i pts_l inhabitant)))) ((point_y ((Znth j ((@replace_Znth Point) (i) ((point_mk ((point_x ((Znth i ((@replace_Znth Point) (i) ((point_mk ((point_x ((Znth j pts_l inhabitant)))) ((point_y ((Znth i pts_l inhabitant)))))) (pts_l)) inhabitant)))) ((point_y ((Znth j ((@replace_Znth Point) (i) ((point_mk ((point_x ((Znth j pts_l inhabitant)))) ((point_y ((Znth i pts_l inhabitant)))))) (pts_l)) inhabitant)))))) (((@replace_Znth Point) (i) ((point_mk ((point_x ((Znth j pts_l inhabitant)))) ((point_y ((Znth i pts_l inhabitant)))))) (pts_l)))) inhabitant)))))) (((@replace_Znth Point) (i) ((point_mk ((point_x ((Znth i ((@replace_Znth Point) (i) ((point_mk ((point_x ((Znth j pts_l inhabitant)))) ((point_y ((Znth i pts_l inhabitant)))))) (pts_l)) inhabitant)))) ((point_y ((Znth j ((@replace_Znth Point) (i) ((point_mk ((point_x ((Znth j pts_l inhabitant)))) ((point_y ((Znth i pts_l inhabitant)))))) (pts_l)) inhabitant)))))) (((@replace_Znth Point) (i) ((point_mk ((point_x ((Znth j pts_l inhabitant)))) ((point_y ((Znth i pts_l inhabitant)))))) (pts_l)))))) inhabitant))))
.

(*----- Function partition_polar_points -----*)

Definition partition_polar_points_safety_wit_1 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z)  `(Inhabited Point) (PreH1 : (0 <= low)) (PreH2 : (low <= high)) (PreH3 : (high < n)) (PreH4 : (0 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (((@Zlength Point) (pts_l)) = n)) (PreH7 : (points_in_bound pts_l )) (PreH8 : (point_in_bound (point_mk (gx) (gy)) )) (PreH9 : (leftmost (point_mk (gx) (gy)) pts_l )),
  ((( &( "i" ) )) # Int  |->_)
  **  (PointArray.full pts n pts_l )
  **  ((( &( "pivot_y" ) )) # Int  |-> (point_y ((Znth high pts_l inhabitant))))
  **  ((( &( "pivot_x" ) )) # Int  |-> (point_x ((Znth high pts_l inhabitant))))
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
|--
  “ ((low - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (low - 1 )) ”
.

Definition partition_polar_points_safety_wit_2 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z)  `(Inhabited Point) (PreH1 : (0 <= low)) (PreH2 : (low <= high)) (PreH3 : (high < n)) (PreH4 : (0 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (((@Zlength Point) (pts_l)) = n)) (PreH7 : (points_in_bound pts_l )) (PreH8 : (point_in_bound (point_mk (gx) (gy)) )) (PreH9 : (leftmost (point_mk (gx) (gy)) pts_l )),
  ((( &( "i" ) )) # Int  |->_)
  **  (PointArray.full pts n pts_l )
  **  ((( &( "pivot_y" ) )) # Int  |-> (point_y ((Znth high pts_l inhabitant))))
  **  ((( &( "pivot_x" ) )) # Int  |-> (point_x ((Znth high pts_l inhabitant))))
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition partition_polar_points_safety_wit_3 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z) (retval: Z)  `(Inhabited Point) (PreH1 : (retval = (point_cmp_polar ((point_mk (gx) (gy))) ((point_mk ((point_x ((Znth j pts_cur inhabitant)))) ((point_y ((Znth j pts_cur inhabitant)))))) ((point_mk (pivot_x) (pivot_y)))))) (PreH2 : (j < high)) (PreH3 : (((@Zlength Point) (pts_cur)) = n)) (PreH4 : (0 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (0 <= low)) (PreH7 : (low <= high)) (PreH8 : (high < n)) (PreH9 : ((low - 1 ) <= i)) (PreH10 : (i < j)) (PreH11 : (j <= high)) (PreH12 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH13 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH14 : (points_in_bound pts_cur )) (PreH15 : (point_in_bound (point_mk (gx) (gy)) )) (PreH16 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH17 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH18 : (leftmost (point_mk (gx) (gy)) pts_cur )) (PreH19 : (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
  ((( &( "c" ) )) # Int  |-> retval)
  **  (PointArray.full pts n pts_cur )
  **  ((( &( "ay" ) )) # Int  |-> (point_y ((Znth j pts_cur inhabitant))))
  **  ((( &( "ax" ) )) # Int  |-> (point_x ((Znth j pts_cur inhabitant))))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "pivot_x" ) )) # Int  |-> pivot_x)
  **  ((( &( "pivot_y" ) )) # Int  |-> pivot_y)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition partition_polar_points_safety_wit_4 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z) (retval: Z)  `(Inhabited Point) (PreH1 : (retval <= 0)) (PreH2 : (retval = (point_cmp_polar ((point_mk (gx) (gy))) ((point_mk ((point_x ((Znth j pts_cur inhabitant)))) ((point_y ((Znth j pts_cur inhabitant)))))) ((point_mk (pivot_x) (pivot_y)))))) (PreH3 : (j < high)) (PreH4 : (((@Zlength Point) (pts_cur)) = n)) (PreH5 : (0 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (0 <= low)) (PreH8 : (low <= high)) (PreH9 : (high < n)) (PreH10 : ((low - 1 ) <= i)) (PreH11 : (i < j)) (PreH12 : (j <= high)) (PreH13 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH14 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH15 : (points_in_bound pts_cur )) (PreH16 : (point_in_bound (point_mk (gx) (gy)) )) (PreH17 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH18 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH19 : (leftmost (point_mk (gx) (gy)) pts_cur )) (PreH20 : (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
  ((( &( "c" ) )) # Int  |-> retval)
  **  (PointArray.full pts n pts_cur )
  **  ((( &( "ay" ) )) # Int  |-> (point_y ((Znth j pts_cur inhabitant))))
  **  ((( &( "ax" ) )) # Int  |-> (point_x ((Znth j pts_cur inhabitant))))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "pivot_x" ) )) # Int  |-> pivot_x)
  **  ((( &( "pivot_y" ) )) # Int  |-> pivot_y)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition partition_polar_points_safety_wit_5 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z) (retval: Z)  `(Inhabited Point) (PreH1 : (retval <= 0)) (PreH2 : (retval = (point_cmp_polar ((point_mk (gx) (gy))) ((point_mk ((point_x ((Znth j pts_cur inhabitant)))) ((point_y ((Znth j pts_cur inhabitant)))))) ((point_mk (pivot_x) (pivot_y)))))) (PreH3 : (j < high)) (PreH4 : (((@Zlength Point) (pts_cur)) = n)) (PreH5 : (0 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (0 <= low)) (PreH8 : (low <= high)) (PreH9 : (high < n)) (PreH10 : ((low - 1 ) <= i)) (PreH11 : (i < j)) (PreH12 : (j <= high)) (PreH13 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH14 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH15 : (points_in_bound pts_cur )) (PreH16 : (point_in_bound (point_mk (gx) (gy)) )) (PreH17 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH18 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH19 : (leftmost (point_mk (gx) (gy)) pts_cur )) (PreH20 : (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
  ((( &( "c" ) )) # Int  |-> retval)
  **  (PointArray.full pts n pts_cur )
  **  ((( &( "ay" ) )) # Int  |-> (point_y ((Znth j pts_cur inhabitant))))
  **  ((( &( "ax" ) )) # Int  |-> (point_x ((Znth j pts_cur inhabitant))))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "pivot_x" ) )) # Int  |-> pivot_x)
  **  ((( &( "pivot_y" ) )) # Int  |-> pivot_y)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition partition_polar_points_safety_wit_6 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z) (retval: Z)  `(Inhabited Point) (PreH1 : (((@Zlength Point) (pts_cur)) = n)) (PreH2 : ((i + 1 ) <> j)) (PreH3 : (retval <= 0)) (PreH4 : (retval = (point_cmp_polar ((point_mk (gx) (gy))) ((point_mk ((point_x ((Znth j pts_cur inhabitant)))) ((point_y ((Znth j pts_cur inhabitant)))))) ((point_mk (pivot_x) (pivot_y)))))) (PreH5 : (j < high)) (PreH6 : (((@Zlength Point) (pts_cur)) = n)) (PreH7 : (0 <= n)) (PreH8 : (n <= 50000)) (PreH9 : (0 <= low)) (PreH10 : (low <= high)) (PreH11 : (high < n)) (PreH12 : ((low - 1 ) <= i)) (PreH13 : (i < j)) (PreH14 : (j <= high)) (PreH15 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH16 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH17 : (points_in_bound pts_cur )) (PreH18 : (point_in_bound (point_mk (gx) (gy)) )) (PreH19 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH20 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH21 : (leftmost (point_mk (gx) (gy)) pts_cur )) (PreH22 : (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
  (PointArray.full pts n (point_swap (pts_cur) ((i + 1 )) (j)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "i" ) )) # Int  |-> (i + 1 ))
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "pivot_x" ) )) # Int  |-> pivot_x)
  **  ((( &( "pivot_y" ) )) # Int  |-> pivot_y)
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition partition_polar_points_safety_wit_7 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z) (retval: Z)  `(Inhabited Point) (PreH1 : (((@Zlength Point) (pts_cur)) = n)) (PreH2 : ((i + 1 ) <> j)) (PreH3 : (retval <= 0)) (PreH4 : (retval = (point_cmp_polar ((point_mk (gx) (gy))) ((point_mk ((point_x ((Znth j pts_cur inhabitant)))) ((point_y ((Znth j pts_cur inhabitant)))))) ((point_mk (pivot_x) (pivot_y)))))) (PreH5 : (j < high)) (PreH6 : (((@Zlength Point) (pts_cur)) = n)) (PreH7 : (0 <= n)) (PreH8 : (n <= 50000)) (PreH9 : (0 <= low)) (PreH10 : (low <= high)) (PreH11 : (high < n)) (PreH12 : ((low - 1 ) <= i)) (PreH13 : (i < j)) (PreH14 : (j <= high)) (PreH15 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH16 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH17 : (points_in_bound pts_cur )) (PreH18 : (point_in_bound (point_mk (gx) (gy)) )) (PreH19 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH20 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH21 : (leftmost (point_mk (gx) (gy)) pts_cur )) (PreH22 : (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
  (PointArray.full pts n (point_swap (pts_cur) ((i + 1 )) (j)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "i" ) )) # Int  |-> (i + 1 ))
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "pivot_x" ) )) # Int  |-> pivot_x)
  **  ((( &( "pivot_y" ) )) # Int  |-> pivot_y)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition partition_polar_points_safety_wit_8 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z) (retval: Z)  `(Inhabited Point) (PreH1 : ((i + 1 ) = j)) (PreH2 : (retval <= 0)) (PreH3 : (retval = (point_cmp_polar ((point_mk (gx) (gy))) ((point_mk ((point_x ((Znth j pts_cur inhabitant)))) ((point_y ((Znth j pts_cur inhabitant)))))) ((point_mk (pivot_x) (pivot_y)))))) (PreH4 : (j < high)) (PreH5 : (((@Zlength Point) (pts_cur)) = n)) (PreH6 : (0 <= n)) (PreH7 : (n <= 50000)) (PreH8 : (0 <= low)) (PreH9 : (low <= high)) (PreH10 : (high < n)) (PreH11 : ((low - 1 ) <= i)) (PreH12 : (i < j)) (PreH13 : (j <= high)) (PreH14 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH15 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH16 : (points_in_bound pts_cur )) (PreH17 : (point_in_bound (point_mk (gx) (gy)) )) (PreH18 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH19 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH20 : (leftmost (point_mk (gx) (gy)) pts_cur )) (PreH21 : (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
  (PointArray.full pts n pts_cur )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "i" ) )) # Int  |-> (i + 1 ))
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "pivot_x" ) )) # Int  |-> pivot_x)
  **  ((( &( "pivot_y" ) )) # Int  |-> pivot_y)
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition partition_polar_points_safety_wit_9 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z) (retval: Z)  `(Inhabited Point) (PreH1 : ((i + 1 ) = j)) (PreH2 : (retval <= 0)) (PreH3 : (retval = (point_cmp_polar ((point_mk (gx) (gy))) ((point_mk ((point_x ((Znth j pts_cur inhabitant)))) ((point_y ((Znth j pts_cur inhabitant)))))) ((point_mk (pivot_x) (pivot_y)))))) (PreH4 : (j < high)) (PreH5 : (((@Zlength Point) (pts_cur)) = n)) (PreH6 : (0 <= n)) (PreH7 : (n <= 50000)) (PreH8 : (0 <= low)) (PreH9 : (low <= high)) (PreH10 : (high < n)) (PreH11 : ((low - 1 ) <= i)) (PreH12 : (i < j)) (PreH13 : (j <= high)) (PreH14 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH15 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH16 : (points_in_bound pts_cur )) (PreH17 : (point_in_bound (point_mk (gx) (gy)) )) (PreH18 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH19 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH20 : (leftmost (point_mk (gx) (gy)) pts_cur )) (PreH21 : (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
  (PointArray.full pts n pts_cur )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "i" ) )) # Int  |-> (i + 1 ))
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "pivot_x" ) )) # Int  |-> pivot_x)
  **  ((( &( "pivot_y" ) )) # Int  |-> pivot_y)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition partition_polar_points_safety_wit_10 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z) (retval: Z)  `(Inhabited Point) (PreH1 : (retval > 0)) (PreH2 : (retval = (point_cmp_polar ((point_mk (gx) (gy))) ((point_mk ((point_x ((Znth j pts_cur inhabitant)))) ((point_y ((Znth j pts_cur inhabitant)))))) ((point_mk (pivot_x) (pivot_y)))))) (PreH3 : (j < high)) (PreH4 : (((@Zlength Point) (pts_cur)) = n)) (PreH5 : (0 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (0 <= low)) (PreH8 : (low <= high)) (PreH9 : (high < n)) (PreH10 : ((low - 1 ) <= i)) (PreH11 : (i < j)) (PreH12 : (j <= high)) (PreH13 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH14 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH15 : (points_in_bound pts_cur )) (PreH16 : (point_in_bound (point_mk (gx) (gy)) )) (PreH17 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH18 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH19 : (leftmost (point_mk (gx) (gy)) pts_cur )) (PreH20 : (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
  (PointArray.full pts n pts_cur )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "pivot_x" ) )) # Int  |-> pivot_x)
  **  ((( &( "pivot_y" ) )) # Int  |-> pivot_y)
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition partition_polar_points_safety_wit_11 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z) (retval: Z)  `(Inhabited Point) (PreH1 : (retval > 0)) (PreH2 : (retval = (point_cmp_polar ((point_mk (gx) (gy))) ((point_mk ((point_x ((Znth j pts_cur inhabitant)))) ((point_y ((Znth j pts_cur inhabitant)))))) ((point_mk (pivot_x) (pivot_y)))))) (PreH3 : (j < high)) (PreH4 : (((@Zlength Point) (pts_cur)) = n)) (PreH5 : (0 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (0 <= low)) (PreH8 : (low <= high)) (PreH9 : (high < n)) (PreH10 : ((low - 1 ) <= i)) (PreH11 : (i < j)) (PreH12 : (j <= high)) (PreH13 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH14 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH15 : (points_in_bound pts_cur )) (PreH16 : (point_in_bound (point_mk (gx) (gy)) )) (PreH17 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH18 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH19 : (leftmost (point_mk (gx) (gy)) pts_cur )) (PreH20 : (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
  (PointArray.full pts n pts_cur )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "pivot_x" ) )) # Int  |-> pivot_x)
  **  ((( &( "pivot_y" ) )) # Int  |-> pivot_y)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition partition_polar_points_safety_wit_12 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z)  `(Inhabited Point) (PreH1 : (j >= high)) (PreH2 : (((@Zlength Point) (pts_cur)) = n)) (PreH3 : (0 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (0 <= low)) (PreH6 : (low <= high)) (PreH7 : (high < n)) (PreH8 : ((low - 1 ) <= i)) (PreH9 : (i < j)) (PreH10 : (j <= high)) (PreH11 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH12 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH13 : (points_in_bound pts_cur )) (PreH14 : (point_in_bound (point_mk (gx) (gy)) )) (PreH15 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH16 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH17 : (leftmost (point_mk (gx) (gy)) pts_cur )) (PreH18 : (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "pivot_x" ) )) # Int  |-> pivot_x)
  **  ((( &( "pivot_y" ) )) # Int  |-> pivot_y)
  **  (PointArray.full pts n pts_cur )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition partition_polar_points_safety_wit_13 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z)  `(Inhabited Point) (PreH1 : (j >= high)) (PreH2 : (((@Zlength Point) (pts_cur)) = n)) (PreH3 : (0 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (0 <= low)) (PreH6 : (low <= high)) (PreH7 : (high < n)) (PreH8 : ((low - 1 ) <= i)) (PreH9 : (i < j)) (PreH10 : (j <= high)) (PreH11 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH12 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH13 : (points_in_bound pts_cur )) (PreH14 : (point_in_bound (point_mk (gx) (gy)) )) (PreH15 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH16 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH17 : (leftmost (point_mk (gx) (gy)) pts_cur )) (PreH18 : (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "pivot_x" ) )) # Int  |-> pivot_x)
  **  ((( &( "pivot_y" ) )) # Int  |-> pivot_y)
  **  (PointArray.full pts n pts_cur )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition partition_polar_points_safety_wit_14 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z)  `(Inhabited Point) (PreH1 : ((i + 1 ) <> high)) (PreH2 : (j >= high)) (PreH3 : (((@Zlength Point) (pts_cur)) = n)) (PreH4 : (0 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (0 <= low)) (PreH7 : (low <= high)) (PreH8 : (high < n)) (PreH9 : ((low - 1 ) <= i)) (PreH10 : (i < j)) (PreH11 : (j <= high)) (PreH12 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH13 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH14 : (points_in_bound pts_cur )) (PreH15 : (point_in_bound (point_mk (gx) (gy)) )) (PreH16 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH17 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH18 : (leftmost (point_mk (gx) (gy)) pts_cur )) (PreH19 : (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "pivot_x" ) )) # Int  |-> pivot_x)
  **  ((( &( "pivot_y" ) )) # Int  |-> pivot_y)
  **  (PointArray.full pts n pts_cur )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition partition_polar_points_safety_wit_15 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z)  `(Inhabited Point) (PreH1 : ((i + 1 ) <> high)) (PreH2 : (j >= high)) (PreH3 : (((@Zlength Point) (pts_cur)) = n)) (PreH4 : (0 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (0 <= low)) (PreH7 : (low <= high)) (PreH8 : (high < n)) (PreH9 : ((low - 1 ) <= i)) (PreH10 : (i < j)) (PreH11 : (j <= high)) (PreH12 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH13 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH14 : (points_in_bound pts_cur )) (PreH15 : (point_in_bound (point_mk (gx) (gy)) )) (PreH16 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH17 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH18 : (leftmost (point_mk (gx) (gy)) pts_cur )) (PreH19 : (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "pivot_x" ) )) # Int  |-> pivot_x)
  **  ((( &( "pivot_y" ) )) # Int  |-> pivot_y)
  **  (PointArray.full pts n pts_cur )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition partition_polar_points_safety_wit_16 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z)  `(Inhabited Point) (PreH1 : ((i + 1 ) = high)) (PreH2 : (j >= high)) (PreH3 : (((@Zlength Point) (pts_cur)) = n)) (PreH4 : (0 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (0 <= low)) (PreH7 : (low <= high)) (PreH8 : (high < n)) (PreH9 : ((low - 1 ) <= i)) (PreH10 : (i < j)) (PreH11 : (j <= high)) (PreH12 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH13 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH14 : (points_in_bound pts_cur )) (PreH15 : (point_in_bound (point_mk (gx) (gy)) )) (PreH16 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH17 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH18 : (leftmost (point_mk (gx) (gy)) pts_cur )) (PreH19 : (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "pivot_x" ) )) # Int  |-> pivot_x)
  **  ((( &( "pivot_y" ) )) # Int  |-> pivot_y)
  **  (PointArray.full pts n pts_cur )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition partition_polar_points_safety_wit_17 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z)  `(Inhabited Point) (PreH1 : (((@Zlength Point) (pts_cur)) = n)) (PreH2 : ((i + 1 ) <> high)) (PreH3 : (j >= high)) (PreH4 : (((@Zlength Point) (pts_cur)) = n)) (PreH5 : (0 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (0 <= low)) (PreH8 : (low <= high)) (PreH9 : (high < n)) (PreH10 : ((low - 1 ) <= i)) (PreH11 : (i < j)) (PreH12 : (j <= high)) (PreH13 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH14 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH15 : (points_in_bound pts_cur )) (PreH16 : (point_in_bound (point_mk (gx) (gy)) )) (PreH17 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH18 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH19 : (leftmost (point_mk (gx) (gy)) pts_cur )) (PreH20 : (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
  (PointArray.full pts n (point_swap (pts_cur) ((i + 1 )) (high)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "pivot_x" ) )) # Int  |-> pivot_x)
  **  ((( &( "pivot_y" ) )) # Int  |-> pivot_y)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition partition_polar_points_safety_wit_18 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z)  `(Inhabited Point) (PreH1 : (((@Zlength Point) (pts_cur)) = n)) (PreH2 : ((i + 1 ) <> high)) (PreH3 : (j >= high)) (PreH4 : (((@Zlength Point) (pts_cur)) = n)) (PreH5 : (0 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (0 <= low)) (PreH8 : (low <= high)) (PreH9 : (high < n)) (PreH10 : ((low - 1 ) <= i)) (PreH11 : (i < j)) (PreH12 : (j <= high)) (PreH13 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH14 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH15 : (points_in_bound pts_cur )) (PreH16 : (point_in_bound (point_mk (gx) (gy)) )) (PreH17 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH18 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH19 : (leftmost (point_mk (gx) (gy)) pts_cur )) (PreH20 : (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
  (PointArray.full pts n (point_swap (pts_cur) ((i + 1 )) (high)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "pivot_x" ) )) # Int  |-> pivot_x)
  **  ((( &( "pivot_y" ) )) # Int  |-> pivot_y)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition partition_polar_points_safety_wit_19 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z)  `(Inhabited Point) (PreH1 : ((i + 1 ) = high)) (PreH2 : (j >= high)) (PreH3 : (((@Zlength Point) (pts_cur)) = n)) (PreH4 : (0 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (0 <= low)) (PreH7 : (low <= high)) (PreH8 : (high < n)) (PreH9 : ((low - 1 ) <= i)) (PreH10 : (i < j)) (PreH11 : (j <= high)) (PreH12 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH13 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH14 : (points_in_bound pts_cur )) (PreH15 : (point_in_bound (point_mk (gx) (gy)) )) (PreH16 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH17 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH18 : (leftmost (point_mk (gx) (gy)) pts_cur )) (PreH19 : (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "pivot_x" ) )) # Int  |-> pivot_x)
  **  ((( &( "pivot_y" ) )) # Int  |-> pivot_y)
  **  (PointArray.full pts n pts_cur )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition partition_polar_points_entail_wit_1 :=
(
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z)  `(Inhabited Point) (PreH1 : (0 <= low)) (PreH2 : (low <= high)) (PreH3 : (high < n)) (PreH4 : (0 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (((@Zlength Point) (pts_l)) = n)) (PreH7 : (points_in_bound pts_l )) (PreH8 : (point_in_bound (point_mk (gx) (gy)) )) (PreH9 : (leftmost (point_mk (gx) (gy)) pts_l )),
  (PointArray.full pts n pts_l )
|--
  EX (pts_cur: (@list Point)) ,
  “ (((@Zlength Point) (pts_cur)) = n) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= low) ”
  &&  “ (low <= high) ”
  &&  “ (high < n) ”
  &&  “ ((low - 1 ) <= (low - 1 )) ”
  &&  “ ((low - 1 ) < low) ”
  &&  “ (low <= high) ”
  &&  “ (((Znth high pts_cur inhabitant).(x) ) = (point_x ((Znth high pts_l inhabitant)))) ”
  &&  “ (((Znth high pts_cur inhabitant).(y) ) = (point_y ((Znth high pts_l inhabitant)))) ”
  &&  “ (points_in_bound pts_cur ) ”
  &&  “ (point_in_bound (point_mk (gx) (gy)) ) ”
  &&  “ (point_in_bound (point_mk ((point_x ((Znth high pts_l inhabitant)))) ((point_y ((Znth high pts_l inhabitant))))) ) ”
  &&  “ (leftmost (point_mk (gx) (gy)) pts_l ) ”
  &&  “ (leftmost (point_mk (gx) (gy)) pts_cur ) ”
  &&  “ (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l pts_cur low high (point_mk ((point_x ((Znth high pts_l inhabitant)))) ((point_y ((Znth high pts_l inhabitant))))) (low - 1 ) low ) ”
  &&  (PointArray.full pts n pts_cur )
) \/
(
forall (pts_l: (@list Point)) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z)  `(Inhabited Point) (PreH1 : (0 <= low)) (PreH2 : (low <= high)) (PreH3 : (high < n)) (PreH4 : (0 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (((@Zlength Point) (pts_l)) = n)) (PreH7 : (points_in_bound pts_l )) (PreH8 : (point_in_bound (point_mk (gx) (gy)) )) (PreH9 : (leftmost (point_mk (gx) (gy)) pts_l )),
  TT && emp 
|--
  “ (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l pts_l low high (point_mk ((point_x ((Znth high pts_l inhabitant)))) ((point_y ((Znth high pts_l inhabitant))))) (low - 1 ) low ) ”
  &&  “ (point_in_bound (point_mk ((point_x ((Znth high pts_l inhabitant)))) ((point_y ((Znth high pts_l inhabitant))))) ) ”
  &&  “ (((Znth high pts_l inhabitant).(y) ) = (point_y ((Znth high pts_l inhabitant)))) ”
  &&  “ (((Znth high pts_l inhabitant).(x) ) = (point_x ((Znth high pts_l inhabitant)))) ”
  &&  emp
).

Definition partition_polar_points_entail_wit_1_split_goal_1 :=
forall (pts_l: (@list Point)) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z)  `(Inhabited Point) (PreH1 : (0 <= low)) (PreH2 : (low <= high)) (PreH3 : (high < n)) (PreH4 : (0 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (((@Zlength Point) (pts_l)) = n)) (PreH7 : (points_in_bound pts_l )) (PreH8 : (point_in_bound (point_mk (gx) (gy)) )) (PreH9 : (leftmost (point_mk (gx) (gy)) pts_l )),
  (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l pts_l low high (point_mk ((point_x ((Znth high pts_l inhabitant)))) ((point_y ((Znth high pts_l inhabitant))))) (low - 1 ) low )
.

Definition partition_polar_points_entail_wit_1_split_goal_2 :=
forall (pts_l: (@list Point)) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z)  `(Inhabited Point) (PreH1 : (0 <= low)) (PreH2 : (low <= high)) (PreH3 : (high < n)) (PreH4 : (0 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (((@Zlength Point) (pts_l)) = n)) (PreH7 : (points_in_bound pts_l )) (PreH8 : (point_in_bound (point_mk (gx) (gy)) )) (PreH9 : (leftmost (point_mk (gx) (gy)) pts_l )),
  (point_in_bound (point_mk ((point_x ((Znth high pts_l inhabitant)))) ((point_y ((Znth high pts_l inhabitant))))) )
.

Definition partition_polar_points_entail_wit_1_split_goal_3 :=
forall (pts_l: (@list Point)) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z)  `(Inhabited Point) (PreH1 : (0 <= low)) (PreH2 : (low <= high)) (PreH3 : (high < n)) (PreH4 : (0 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (((@Zlength Point) (pts_l)) = n)) (PreH7 : (points_in_bound pts_l )) (PreH8 : (point_in_bound (point_mk (gx) (gy)) )) (PreH9 : (leftmost (point_mk (gx) (gy)) pts_l )),
  (((Znth high pts_l inhabitant).(y) ) = (point_y ((Znth high pts_l inhabitant))))
.

Definition partition_polar_points_entail_wit_1_split_goal_4 :=
forall (pts_l: (@list Point)) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z)  `(Inhabited Point) (PreH1 : (0 <= low)) (PreH2 : (low <= high)) (PreH3 : (high < n)) (PreH4 : (0 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (((@Zlength Point) (pts_l)) = n)) (PreH7 : (points_in_bound pts_l )) (PreH8 : (point_in_bound (point_mk (gx) (gy)) )) (PreH9 : (leftmost (point_mk (gx) (gy)) pts_l )),
  (((Znth high pts_l inhabitant).(x) ) = (point_x ((Znth high pts_l inhabitant))))
.

Definition partition_polar_points_entail_wit_2_1 :=
(
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z) (retval: Z)  `(Inhabited Point) (PreH1 : (((@Zlength Point) (pts_cur)) = n)) (PreH2 : ((i + 1 ) <> j)) (PreH3 : (retval <= 0)) (PreH4 : (retval = (point_cmp_polar ((point_mk (gx) (gy))) ((point_mk ((point_x ((Znth j pts_cur inhabitant)))) ((point_y ((Znth j pts_cur inhabitant)))))) ((point_mk (pivot_x) (pivot_y)))))) (PreH5 : (j < high)) (PreH6 : (((@Zlength Point) (pts_cur)) = n)) (PreH7 : (0 <= n)) (PreH8 : (n <= 50000)) (PreH9 : (0 <= low)) (PreH10 : (low <= high)) (PreH11 : (high < n)) (PreH12 : ((low - 1 ) <= i)) (PreH13 : (i < j)) (PreH14 : (j <= high)) (PreH15 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH16 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH17 : (points_in_bound pts_cur )) (PreH18 : (point_in_bound (point_mk (gx) (gy)) )) (PreH19 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH20 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH21 : (leftmost (point_mk (gx) (gy)) pts_cur )) (PreH22 : (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
  (PointArray.full pts n (point_swap (pts_cur) ((i + 1 )) (j)) )
|--
  EX (pts_cur_2: (@list Point)) ,
  “ (((@Zlength Point) (pts_cur_2)) = n) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= low) ”
  &&  “ (low <= high) ”
  &&  “ (high < n) ”
  &&  “ ((low - 1 ) <= (i + 1 )) ”
  &&  “ ((i + 1 ) < (j + 1 )) ”
  &&  “ ((j + 1 ) <= high) ”
  &&  “ (((Znth high pts_cur_2 inhabitant).(x) ) = pivot_x) ”
  &&  “ (((Znth high pts_cur_2 inhabitant).(y) ) = pivot_y) ”
  &&  “ (points_in_bound pts_cur_2 ) ”
  &&  “ (point_in_bound (point_mk (gx) (gy)) ) ”
  &&  “ (point_in_bound (point_mk (pivot_x) (pivot_y)) ) ”
  &&  “ (leftmost (point_mk (gx) (gy)) pts_l ) ”
  &&  “ (leftmost (point_mk (gx) (gy)) pts_cur_2 ) ”
  &&  “ (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l pts_cur_2 low high (point_mk (pivot_x) (pivot_y)) (i + 1 ) (j + 1 ) ) ”
  &&  (PointArray.full pts n pts_cur_2 )
) \/
(
forall (pts_l: (@list Point)) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z) (retval: Z)  `(Inhabited Point) (PreH1 : (((@Zlength Point) (pts_cur)) = n)) (PreH2 : ((i + 1 ) <> j)) (PreH3 : (retval <= 0)) (PreH4 : (retval = (point_cmp_polar ((point_mk (gx) (gy))) ((point_mk ((point_x ((Znth j pts_cur inhabitant)))) ((point_y ((Znth j pts_cur inhabitant)))))) ((point_mk (pivot_x) (pivot_y)))))) (PreH5 : (j < high)) (PreH6 : (((@Zlength Point) (pts_cur)) = n)) (PreH7 : (0 <= n)) (PreH8 : (n <= 50000)) (PreH9 : (0 <= low)) (PreH10 : (low <= high)) (PreH11 : (high < n)) (PreH12 : ((low - 1 ) <= i)) (PreH13 : (i < j)) (PreH14 : (j <= high)) (PreH15 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH16 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH17 : (points_in_bound pts_cur )) (PreH18 : (point_in_bound (point_mk (gx) (gy)) )) (PreH19 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH20 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH21 : (leftmost (point_mk (gx) (gy)) pts_cur )) (PreH22 : (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
  TT && emp 
|--
  “ (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l (point_swap (pts_cur) ((i + 1 )) (j)) low high (point_mk (pivot_x) (pivot_y)) (i + 1 ) (j + 1 ) ) ”
  &&  “ (leftmost (point_mk (gx) (gy)) (point_swap (pts_cur) ((i + 1 )) (j)) ) ”
  &&  “ (points_in_bound (point_swap (pts_cur) ((i + 1 )) (j)) ) ”
  &&  “ (((Znth high (point_swap (pts_cur) ((i + 1 )) (j)) inhabitant).(y) ) = pivot_y) ”
  &&  “ (((Znth high (point_swap (pts_cur) ((i + 1 )) (j)) inhabitant).(x) ) = pivot_x) ”
  &&  “ (((@Zlength Point) ((point_swap (pts_cur) ((i + 1 )) (j)))) = n) ”
  &&  emp
).

Definition partition_polar_points_entail_wit_2_1_split_goal_1 :=
forall (pts_l: (@list Point)) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z) (retval: Z)  `(Inhabited Point) (PreH1 : (((@Zlength Point) (pts_cur)) = n)) (PreH2 : ((i + 1 ) <> j)) (PreH3 : (retval <= 0)) (PreH4 : (retval = (point_cmp_polar ((point_mk (gx) (gy))) ((point_mk ((point_x ((Znth j pts_cur inhabitant)))) ((point_y ((Znth j pts_cur inhabitant)))))) ((point_mk (pivot_x) (pivot_y)))))) (PreH5 : (j < high)) (PreH6 : (((@Zlength Point) (pts_cur)) = n)) (PreH7 : (0 <= n)) (PreH8 : (n <= 50000)) (PreH9 : (0 <= low)) (PreH10 : (low <= high)) (PreH11 : (high < n)) (PreH12 : ((low - 1 ) <= i)) (PreH13 : (i < j)) (PreH14 : (j <= high)) (PreH15 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH16 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH17 : (points_in_bound pts_cur )) (PreH18 : (point_in_bound (point_mk (gx) (gy)) )) (PreH19 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH20 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH21 : (leftmost (point_mk (gx) (gy)) pts_cur )) (PreH22 : (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
  (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l (point_swap (pts_cur) ((i + 1 )) (j)) low high (point_mk (pivot_x) (pivot_y)) (i + 1 ) (j + 1 ) )
.

Definition partition_polar_points_entail_wit_2_1_split_goal_2 :=
forall (pts_l: (@list Point)) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z) (retval: Z)  `(Inhabited Point) (PreH1 : (((@Zlength Point) (pts_cur)) = n)) (PreH2 : ((i + 1 ) <> j)) (PreH3 : (retval <= 0)) (PreH4 : (retval = (point_cmp_polar ((point_mk (gx) (gy))) ((point_mk ((point_x ((Znth j pts_cur inhabitant)))) ((point_y ((Znth j pts_cur inhabitant)))))) ((point_mk (pivot_x) (pivot_y)))))) (PreH5 : (j < high)) (PreH6 : (((@Zlength Point) (pts_cur)) = n)) (PreH7 : (0 <= n)) (PreH8 : (n <= 50000)) (PreH9 : (0 <= low)) (PreH10 : (low <= high)) (PreH11 : (high < n)) (PreH12 : ((low - 1 ) <= i)) (PreH13 : (i < j)) (PreH14 : (j <= high)) (PreH15 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH16 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH17 : (points_in_bound pts_cur )) (PreH18 : (point_in_bound (point_mk (gx) (gy)) )) (PreH19 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH20 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH21 : (leftmost (point_mk (gx) (gy)) pts_cur )) (PreH22 : (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
  (leftmost (point_mk (gx) (gy)) (point_swap (pts_cur) ((i + 1 )) (j)) )
.

Definition partition_polar_points_entail_wit_2_1_split_goal_3 :=
forall (pts_l: (@list Point)) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z) (retval: Z)  `(Inhabited Point) (PreH1 : (((@Zlength Point) (pts_cur)) = n)) (PreH2 : ((i + 1 ) <> j)) (PreH3 : (retval <= 0)) (PreH4 : (retval = (point_cmp_polar ((point_mk (gx) (gy))) ((point_mk ((point_x ((Znth j pts_cur inhabitant)))) ((point_y ((Znth j pts_cur inhabitant)))))) ((point_mk (pivot_x) (pivot_y)))))) (PreH5 : (j < high)) (PreH6 : (((@Zlength Point) (pts_cur)) = n)) (PreH7 : (0 <= n)) (PreH8 : (n <= 50000)) (PreH9 : (0 <= low)) (PreH10 : (low <= high)) (PreH11 : (high < n)) (PreH12 : ((low - 1 ) <= i)) (PreH13 : (i < j)) (PreH14 : (j <= high)) (PreH15 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH16 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH17 : (points_in_bound pts_cur )) (PreH18 : (point_in_bound (point_mk (gx) (gy)) )) (PreH19 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH20 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH21 : (leftmost (point_mk (gx) (gy)) pts_cur )) (PreH22 : (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
  (points_in_bound (point_swap (pts_cur) ((i + 1 )) (j)) )
.

Definition partition_polar_points_entail_wit_2_1_split_goal_4 :=
forall (pts_l: (@list Point)) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z) (retval: Z)  `(Inhabited Point) (PreH1 : (((@Zlength Point) (pts_cur)) = n)) (PreH2 : ((i + 1 ) <> j)) (PreH3 : (retval <= 0)) (PreH4 : (retval = (point_cmp_polar ((point_mk (gx) (gy))) ((point_mk ((point_x ((Znth j pts_cur inhabitant)))) ((point_y ((Znth j pts_cur inhabitant)))))) ((point_mk (pivot_x) (pivot_y)))))) (PreH5 : (j < high)) (PreH6 : (((@Zlength Point) (pts_cur)) = n)) (PreH7 : (0 <= n)) (PreH8 : (n <= 50000)) (PreH9 : (0 <= low)) (PreH10 : (low <= high)) (PreH11 : (high < n)) (PreH12 : ((low - 1 ) <= i)) (PreH13 : (i < j)) (PreH14 : (j <= high)) (PreH15 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH16 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH17 : (points_in_bound pts_cur )) (PreH18 : (point_in_bound (point_mk (gx) (gy)) )) (PreH19 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH20 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH21 : (leftmost (point_mk (gx) (gy)) pts_cur )) (PreH22 : (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
  (((Znth high (point_swap (pts_cur) ((i + 1 )) (j)) inhabitant).(y) ) = pivot_y)
.

Definition partition_polar_points_entail_wit_2_1_split_goal_5 :=
forall (pts_l: (@list Point)) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z) (retval: Z)  `(Inhabited Point) (PreH1 : (((@Zlength Point) (pts_cur)) = n)) (PreH2 : ((i + 1 ) <> j)) (PreH3 : (retval <= 0)) (PreH4 : (retval = (point_cmp_polar ((point_mk (gx) (gy))) ((point_mk ((point_x ((Znth j pts_cur inhabitant)))) ((point_y ((Znth j pts_cur inhabitant)))))) ((point_mk (pivot_x) (pivot_y)))))) (PreH5 : (j < high)) (PreH6 : (((@Zlength Point) (pts_cur)) = n)) (PreH7 : (0 <= n)) (PreH8 : (n <= 50000)) (PreH9 : (0 <= low)) (PreH10 : (low <= high)) (PreH11 : (high < n)) (PreH12 : ((low - 1 ) <= i)) (PreH13 : (i < j)) (PreH14 : (j <= high)) (PreH15 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH16 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH17 : (points_in_bound pts_cur )) (PreH18 : (point_in_bound (point_mk (gx) (gy)) )) (PreH19 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH20 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH21 : (leftmost (point_mk (gx) (gy)) pts_cur )) (PreH22 : (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
  (((Znth high (point_swap (pts_cur) ((i + 1 )) (j)) inhabitant).(x) ) = pivot_x)
.

Definition partition_polar_points_entail_wit_2_1_split_goal_6 :=
forall (pts_l: (@list Point)) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z) (retval: Z)  `(Inhabited Point) (PreH1 : (((@Zlength Point) (pts_cur)) = n)) (PreH2 : ((i + 1 ) <> j)) (PreH3 : (retval <= 0)) (PreH4 : (retval = (point_cmp_polar ((point_mk (gx) (gy))) ((point_mk ((point_x ((Znth j pts_cur inhabitant)))) ((point_y ((Znth j pts_cur inhabitant)))))) ((point_mk (pivot_x) (pivot_y)))))) (PreH5 : (j < high)) (PreH6 : (((@Zlength Point) (pts_cur)) = n)) (PreH7 : (0 <= n)) (PreH8 : (n <= 50000)) (PreH9 : (0 <= low)) (PreH10 : (low <= high)) (PreH11 : (high < n)) (PreH12 : ((low - 1 ) <= i)) (PreH13 : (i < j)) (PreH14 : (j <= high)) (PreH15 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH16 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH17 : (points_in_bound pts_cur )) (PreH18 : (point_in_bound (point_mk (gx) (gy)) )) (PreH19 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH20 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH21 : (leftmost (point_mk (gx) (gy)) pts_cur )) (PreH22 : (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
  (((@Zlength Point) ((point_swap (pts_cur) ((i + 1 )) (j)))) = n)
.

Definition partition_polar_points_entail_wit_2_2 :=
(
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z) (retval: Z)  `(Inhabited Point) (PreH1 : ((i + 1 ) = j)) (PreH2 : (retval <= 0)) (PreH3 : (retval = (point_cmp_polar ((point_mk (gx) (gy))) ((point_mk ((point_x ((Znth j pts_cur inhabitant)))) ((point_y ((Znth j pts_cur inhabitant)))))) ((point_mk (pivot_x) (pivot_y)))))) (PreH4 : (j < high)) (PreH5 : (((@Zlength Point) (pts_cur)) = n)) (PreH6 : (0 <= n)) (PreH7 : (n <= 50000)) (PreH8 : (0 <= low)) (PreH9 : (low <= high)) (PreH10 : (high < n)) (PreH11 : ((low - 1 ) <= i)) (PreH12 : (i < j)) (PreH13 : (j <= high)) (PreH14 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH15 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH16 : (points_in_bound pts_cur )) (PreH17 : (point_in_bound (point_mk (gx) (gy)) )) (PreH18 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH19 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH20 : (leftmost (point_mk (gx) (gy)) pts_cur )) (PreH21 : (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
  (PointArray.full pts n pts_cur )
|--
  EX (pts_cur_2: (@list Point)) ,
  “ (((@Zlength Point) (pts_cur_2)) = n) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= low) ”
  &&  “ (low <= high) ”
  &&  “ (high < n) ”
  &&  “ ((low - 1 ) <= (i + 1 )) ”
  &&  “ ((i + 1 ) < (j + 1 )) ”
  &&  “ ((j + 1 ) <= high) ”
  &&  “ (((Znth high pts_cur_2 inhabitant).(x) ) = pivot_x) ”
  &&  “ (((Znth high pts_cur_2 inhabitant).(y) ) = pivot_y) ”
  &&  “ (points_in_bound pts_cur_2 ) ”
  &&  “ (point_in_bound (point_mk (gx) (gy)) ) ”
  &&  “ (point_in_bound (point_mk (pivot_x) (pivot_y)) ) ”
  &&  “ (leftmost (point_mk (gx) (gy)) pts_l ) ”
  &&  “ (leftmost (point_mk (gx) (gy)) pts_cur_2 ) ”
  &&  “ (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l pts_cur_2 low high (point_mk (pivot_x) (pivot_y)) (i + 1 ) (j + 1 ) ) ”
  &&  (PointArray.full pts n pts_cur_2 )
) \/
(
forall (pts_l: (@list Point)) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z) (retval: Z)  `(Inhabited Point) (PreH1 : ((i + 1 ) = j)) (PreH2 : (retval <= 0)) (PreH3 : (retval = (point_cmp_polar ((point_mk (gx) (gy))) ((point_mk ((point_x ((Znth j pts_cur inhabitant)))) ((point_y ((Znth j pts_cur inhabitant)))))) ((point_mk (pivot_x) (pivot_y)))))) (PreH4 : (j < high)) (PreH5 : (((@Zlength Point) (pts_cur)) = n)) (PreH6 : (0 <= n)) (PreH7 : (n <= 50000)) (PreH8 : (0 <= low)) (PreH9 : (low <= high)) (PreH10 : (high < n)) (PreH11 : ((low - 1 ) <= i)) (PreH12 : (i < j)) (PreH13 : (j <= high)) (PreH14 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH15 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH16 : (points_in_bound pts_cur )) (PreH17 : (point_in_bound (point_mk (gx) (gy)) )) (PreH18 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH19 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH20 : (leftmost (point_mk (gx) (gy)) pts_cur )) (PreH21 : (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
  TT && emp 
|--
  “ (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) (i + 1 ) ((i + 1 ) + 1 ) ) ”
  &&  emp
).

Definition partition_polar_points_entail_wit_2_2_split_goal_1 :=
forall (pts_l: (@list Point)) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z) (retval: Z)  `(Inhabited Point) (PreH1 : ((i + 1 ) = j)) (PreH2 : (retval <= 0)) (PreH3 : (retval = (point_cmp_polar ((point_mk (gx) (gy))) ((point_mk ((point_x ((Znth j pts_cur inhabitant)))) ((point_y ((Znth j pts_cur inhabitant)))))) ((point_mk (pivot_x) (pivot_y)))))) (PreH4 : (j < high)) (PreH5 : (((@Zlength Point) (pts_cur)) = n)) (PreH6 : (0 <= n)) (PreH7 : (n <= 50000)) (PreH8 : (0 <= low)) (PreH9 : (low <= high)) (PreH10 : (high < n)) (PreH11 : ((low - 1 ) <= i)) (PreH12 : (i < j)) (PreH13 : (j <= high)) (PreH14 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH15 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH16 : (points_in_bound pts_cur )) (PreH17 : (point_in_bound (point_mk (gx) (gy)) )) (PreH18 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH19 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH20 : (leftmost (point_mk (gx) (gy)) pts_cur )) (PreH21 : (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
  (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) (i + 1 ) ((i + 1 ) + 1 ) )
.

Definition partition_polar_points_entail_wit_2_3 :=
(
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z) (retval: Z)  `(Inhabited Point) (PreH1 : (retval > 0)) (PreH2 : (retval = (point_cmp_polar ((point_mk (gx) (gy))) ((point_mk ((point_x ((Znth j pts_cur inhabitant)))) ((point_y ((Znth j pts_cur inhabitant)))))) ((point_mk (pivot_x) (pivot_y)))))) (PreH3 : (j < high)) (PreH4 : (((@Zlength Point) (pts_cur)) = n)) (PreH5 : (0 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (0 <= low)) (PreH8 : (low <= high)) (PreH9 : (high < n)) (PreH10 : ((low - 1 ) <= i)) (PreH11 : (i < j)) (PreH12 : (j <= high)) (PreH13 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH14 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH15 : (points_in_bound pts_cur )) (PreH16 : (point_in_bound (point_mk (gx) (gy)) )) (PreH17 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH18 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH19 : (leftmost (point_mk (gx) (gy)) pts_cur )) (PreH20 : (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
  (PointArray.full pts n pts_cur )
|--
  EX (pts_cur_2: (@list Point)) ,
  “ (((@Zlength Point) (pts_cur_2)) = n) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= low) ”
  &&  “ (low <= high) ”
  &&  “ (high < n) ”
  &&  “ ((low - 1 ) <= i) ”
  &&  “ (i < (j + 1 )) ”
  &&  “ ((j + 1 ) <= high) ”
  &&  “ (((Znth high pts_cur_2 inhabitant).(x) ) = pivot_x) ”
  &&  “ (((Znth high pts_cur_2 inhabitant).(y) ) = pivot_y) ”
  &&  “ (points_in_bound pts_cur_2 ) ”
  &&  “ (point_in_bound (point_mk (gx) (gy)) ) ”
  &&  “ (point_in_bound (point_mk (pivot_x) (pivot_y)) ) ”
  &&  “ (leftmost (point_mk (gx) (gy)) pts_l ) ”
  &&  “ (leftmost (point_mk (gx) (gy)) pts_cur_2 ) ”
  &&  “ (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l pts_cur_2 low high (point_mk (pivot_x) (pivot_y)) i (j + 1 ) ) ”
  &&  (PointArray.full pts n pts_cur_2 )
) \/
(
forall (pts_l: (@list Point)) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z) (retval: Z)  `(Inhabited Point) (PreH1 : (retval > 0)) (PreH2 : (retval = (point_cmp_polar ((point_mk (gx) (gy))) ((point_mk ((point_x ((Znth j pts_cur inhabitant)))) ((point_y ((Znth j pts_cur inhabitant)))))) ((point_mk (pivot_x) (pivot_y)))))) (PreH3 : (j < high)) (PreH4 : (((@Zlength Point) (pts_cur)) = n)) (PreH5 : (0 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (0 <= low)) (PreH8 : (low <= high)) (PreH9 : (high < n)) (PreH10 : ((low - 1 ) <= i)) (PreH11 : (i < j)) (PreH12 : (j <= high)) (PreH13 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH14 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH15 : (points_in_bound pts_cur )) (PreH16 : (point_in_bound (point_mk (gx) (gy)) )) (PreH17 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH18 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH19 : (leftmost (point_mk (gx) (gy)) pts_cur )) (PreH20 : (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
  TT && emp 
|--
  “ (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i (j + 1 ) ) ”
  &&  emp
).

Definition partition_polar_points_entail_wit_2_3_split_goal_1 :=
forall (pts_l: (@list Point)) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z) (retval: Z)  `(Inhabited Point) (PreH1 : (retval > 0)) (PreH2 : (retval = (point_cmp_polar ((point_mk (gx) (gy))) ((point_mk ((point_x ((Znth j pts_cur inhabitant)))) ((point_y ((Znth j pts_cur inhabitant)))))) ((point_mk (pivot_x) (pivot_y)))))) (PreH3 : (j < high)) (PreH4 : (((@Zlength Point) (pts_cur)) = n)) (PreH5 : (0 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (0 <= low)) (PreH8 : (low <= high)) (PreH9 : (high < n)) (PreH10 : ((low - 1 ) <= i)) (PreH11 : (i < j)) (PreH12 : (j <= high)) (PreH13 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH14 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH15 : (points_in_bound pts_cur )) (PreH16 : (point_in_bound (point_mk (gx) (gy)) )) (PreH17 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH18 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH19 : (leftmost (point_mk (gx) (gy)) pts_cur )) (PreH20 : (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
  (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i (j + 1 ) )
.

Definition partition_polar_points_return_wit_1 :=
(
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z)  `(Inhabited Point) (PreH1 : (((@Zlength Point) (pts_cur)) = n)) (PreH2 : ((i + 1 ) <> high)) (PreH3 : (j >= high)) (PreH4 : (((@Zlength Point) (pts_cur)) = n)) (PreH5 : (0 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (0 <= low)) (PreH8 : (low <= high)) (PreH9 : (high < n)) (PreH10 : ((low - 1 ) <= i)) (PreH11 : (i < j)) (PreH12 : (j <= high)) (PreH13 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH14 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH15 : (points_in_bound pts_cur )) (PreH16 : (point_in_bound (point_mk (gx) (gy)) )) (PreH17 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH18 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH19 : (leftmost (point_mk (gx) (gy)) pts_cur )) (PreH20 : (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
  (PointArray.full pts n (point_swap (pts_cur) ((i + 1 )) (high)) )
|--
  EX (pts_out: (@list Point)) ,
  “ (low <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= high) ”
  &&  “ (((@Zlength Point) (pts_out)) = n) ”
  &&  “ (points_in_bound pts_out ) ”
  &&  “ (leftmost (point_mk (gx) (gy)) pts_out ) ”
  &&  “ (point_permutation pts_l pts_out ) ”
  &&  “ (point_same_outside_range pts_l pts_out low high ) ”
  &&  “ (point_polar_partitioned_at (point_mk (gx) (gy)) pts_out low high (i + 1 ) ) ”
  &&  (PointArray.full pts n pts_out )
) \/
(
forall (pts_l: (@list Point)) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z)  `(Inhabited Point) (PreH1 : (((@Zlength Point) (pts_cur)) = n)) (PreH2 : ((i + 1 ) <> high)) (PreH3 : (j >= high)) (PreH4 : (((@Zlength Point) (pts_cur)) = n)) (PreH5 : (0 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (0 <= low)) (PreH8 : (low <= high)) (PreH9 : (high < n)) (PreH10 : ((low - 1 ) <= i)) (PreH11 : (i < j)) (PreH12 : (j <= high)) (PreH13 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH14 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH15 : (points_in_bound pts_cur )) (PreH16 : (point_in_bound (point_mk (gx) (gy)) )) (PreH17 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH18 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH19 : (leftmost (point_mk (gx) (gy)) pts_cur )) (PreH20 : (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
  TT && emp 
|--
  “ (point_polar_partitioned_at (point_mk (gx) (gy)) (point_swap (pts_cur) ((i + 1 )) (high)) low high (i + 1 ) ) ”
  &&  “ (point_same_outside_range pts_l (point_swap (pts_cur) ((i + 1 )) (high)) low high ) ”
  &&  “ (point_permutation pts_l (point_swap (pts_cur) ((i + 1 )) (high)) ) ”
  &&  “ (leftmost (point_mk (gx) (gy)) (point_swap (pts_cur) ((i + 1 )) (high)) ) ”
  &&  “ (points_in_bound (point_swap (pts_cur) ((i + 1 )) (high)) ) ”
  &&  “ (((@Zlength Point) ((point_swap (pts_cur) ((i + 1 )) (high)))) = n) ”
  &&  emp
).

Definition partition_polar_points_return_wit_1_split_goal_1 :=
forall (pts_l: (@list Point)) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z)  `(Inhabited Point) (PreH1 : (((@Zlength Point) (pts_cur)) = n)) (PreH2 : ((i + 1 ) <> high)) (PreH3 : (j >= high)) (PreH4 : (((@Zlength Point) (pts_cur)) = n)) (PreH5 : (0 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (0 <= low)) (PreH8 : (low <= high)) (PreH9 : (high < n)) (PreH10 : ((low - 1 ) <= i)) (PreH11 : (i < j)) (PreH12 : (j <= high)) (PreH13 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH14 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH15 : (points_in_bound pts_cur )) (PreH16 : (point_in_bound (point_mk (gx) (gy)) )) (PreH17 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH18 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH19 : (leftmost (point_mk (gx) (gy)) pts_cur )) (PreH20 : (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
  (point_polar_partitioned_at (point_mk (gx) (gy)) (point_swap (pts_cur) ((i + 1 )) (high)) low high (i + 1 ) )
.

Definition partition_polar_points_return_wit_1_split_goal_2 :=
forall (pts_l: (@list Point)) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z)  `(Inhabited Point) (PreH1 : (((@Zlength Point) (pts_cur)) = n)) (PreH2 : ((i + 1 ) <> high)) (PreH3 : (j >= high)) (PreH4 : (((@Zlength Point) (pts_cur)) = n)) (PreH5 : (0 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (0 <= low)) (PreH8 : (low <= high)) (PreH9 : (high < n)) (PreH10 : ((low - 1 ) <= i)) (PreH11 : (i < j)) (PreH12 : (j <= high)) (PreH13 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH14 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH15 : (points_in_bound pts_cur )) (PreH16 : (point_in_bound (point_mk (gx) (gy)) )) (PreH17 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH18 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH19 : (leftmost (point_mk (gx) (gy)) pts_cur )) (PreH20 : (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
  (point_same_outside_range pts_l (point_swap (pts_cur) ((i + 1 )) (high)) low high )
.

Definition partition_polar_points_return_wit_1_split_goal_3 :=
forall (pts_l: (@list Point)) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z)  `(Inhabited Point) (PreH1 : (((@Zlength Point) (pts_cur)) = n)) (PreH2 : ((i + 1 ) <> high)) (PreH3 : (j >= high)) (PreH4 : (((@Zlength Point) (pts_cur)) = n)) (PreH5 : (0 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (0 <= low)) (PreH8 : (low <= high)) (PreH9 : (high < n)) (PreH10 : ((low - 1 ) <= i)) (PreH11 : (i < j)) (PreH12 : (j <= high)) (PreH13 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH14 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH15 : (points_in_bound pts_cur )) (PreH16 : (point_in_bound (point_mk (gx) (gy)) )) (PreH17 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH18 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH19 : (leftmost (point_mk (gx) (gy)) pts_cur )) (PreH20 : (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
  (point_permutation pts_l (point_swap (pts_cur) ((i + 1 )) (high)) )
.

Definition partition_polar_points_return_wit_1_split_goal_4 :=
forall (pts_l: (@list Point)) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z)  `(Inhabited Point) (PreH1 : (((@Zlength Point) (pts_cur)) = n)) (PreH2 : ((i + 1 ) <> high)) (PreH3 : (j >= high)) (PreH4 : (((@Zlength Point) (pts_cur)) = n)) (PreH5 : (0 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (0 <= low)) (PreH8 : (low <= high)) (PreH9 : (high < n)) (PreH10 : ((low - 1 ) <= i)) (PreH11 : (i < j)) (PreH12 : (j <= high)) (PreH13 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH14 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH15 : (points_in_bound pts_cur )) (PreH16 : (point_in_bound (point_mk (gx) (gy)) )) (PreH17 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH18 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH19 : (leftmost (point_mk (gx) (gy)) pts_cur )) (PreH20 : (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
  (leftmost (point_mk (gx) (gy)) (point_swap (pts_cur) ((i + 1 )) (high)) )
.

Definition partition_polar_points_return_wit_1_split_goal_5 :=
forall (pts_l: (@list Point)) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z)  `(Inhabited Point) (PreH1 : (((@Zlength Point) (pts_cur)) = n)) (PreH2 : ((i + 1 ) <> high)) (PreH3 : (j >= high)) (PreH4 : (((@Zlength Point) (pts_cur)) = n)) (PreH5 : (0 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (0 <= low)) (PreH8 : (low <= high)) (PreH9 : (high < n)) (PreH10 : ((low - 1 ) <= i)) (PreH11 : (i < j)) (PreH12 : (j <= high)) (PreH13 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH14 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH15 : (points_in_bound pts_cur )) (PreH16 : (point_in_bound (point_mk (gx) (gy)) )) (PreH17 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH18 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH19 : (leftmost (point_mk (gx) (gy)) pts_cur )) (PreH20 : (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
  (points_in_bound (point_swap (pts_cur) ((i + 1 )) (high)) )
.

Definition partition_polar_points_return_wit_1_split_goal_6 :=
forall (pts_l: (@list Point)) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z)  `(Inhabited Point) (PreH1 : (((@Zlength Point) (pts_cur)) = n)) (PreH2 : ((i + 1 ) <> high)) (PreH3 : (j >= high)) (PreH4 : (((@Zlength Point) (pts_cur)) = n)) (PreH5 : (0 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (0 <= low)) (PreH8 : (low <= high)) (PreH9 : (high < n)) (PreH10 : ((low - 1 ) <= i)) (PreH11 : (i < j)) (PreH12 : (j <= high)) (PreH13 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH14 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH15 : (points_in_bound pts_cur )) (PreH16 : (point_in_bound (point_mk (gx) (gy)) )) (PreH17 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH18 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH19 : (leftmost (point_mk (gx) (gy)) pts_cur )) (PreH20 : (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
  (((@Zlength Point) ((point_swap (pts_cur) ((i + 1 )) (high)))) = n)
.

Definition partition_polar_points_return_wit_2 :=
(
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z)  `(Inhabited Point) (PreH1 : ((i + 1 ) = high)) (PreH2 : (j >= high)) (PreH3 : (((@Zlength Point) (pts_cur)) = n)) (PreH4 : (0 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (0 <= low)) (PreH7 : (low <= high)) (PreH8 : (high < n)) (PreH9 : ((low - 1 ) <= i)) (PreH10 : (i < j)) (PreH11 : (j <= high)) (PreH12 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH13 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH14 : (points_in_bound pts_cur )) (PreH15 : (point_in_bound (point_mk (gx) (gy)) )) (PreH16 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH17 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH18 : (leftmost (point_mk (gx) (gy)) pts_cur )) (PreH19 : (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
  (PointArray.full pts n pts_cur )
|--
  EX (pts_out: (@list Point)) ,
  “ (low <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= high) ”
  &&  “ (((@Zlength Point) (pts_out)) = n) ”
  &&  “ (points_in_bound pts_out ) ”
  &&  “ (leftmost (point_mk (gx) (gy)) pts_out ) ”
  &&  “ (point_permutation pts_l pts_out ) ”
  &&  “ (point_same_outside_range pts_l pts_out low high ) ”
  &&  “ (point_polar_partitioned_at (point_mk (gx) (gy)) pts_out low high (i + 1 ) ) ”
  &&  (PointArray.full pts n pts_out )
) \/
(
forall (pts_l: (@list Point)) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z)  `(Inhabited Point) (PreH1 : ((i + 1 ) = high)) (PreH2 : (j >= high)) (PreH3 : (((@Zlength Point) (pts_cur)) = n)) (PreH4 : (0 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (0 <= low)) (PreH7 : (low <= high)) (PreH8 : (high < n)) (PreH9 : ((low - 1 ) <= i)) (PreH10 : (i < j)) (PreH11 : (j <= high)) (PreH12 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH13 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH14 : (points_in_bound pts_cur )) (PreH15 : (point_in_bound (point_mk (gx) (gy)) )) (PreH16 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH17 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH18 : (leftmost (point_mk (gx) (gy)) pts_cur )) (PreH19 : (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
  TT && emp 
|--
  “ (point_polar_partitioned_at (point_mk (gx) (gy)) pts_cur low (i + 1 ) (i + 1 ) ) ”
  &&  “ (point_same_outside_range pts_l pts_cur low (i + 1 ) ) ”
  &&  “ (point_permutation pts_l pts_cur ) ”
  &&  emp
).

Definition partition_polar_points_return_wit_2_split_goal_1 :=
forall (pts_l: (@list Point)) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z)  `(Inhabited Point) (PreH1 : ((i + 1 ) = high)) (PreH2 : (j >= high)) (PreH3 : (((@Zlength Point) (pts_cur)) = n)) (PreH4 : (0 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (0 <= low)) (PreH7 : (low <= high)) (PreH8 : (high < n)) (PreH9 : ((low - 1 ) <= i)) (PreH10 : (i < j)) (PreH11 : (j <= high)) (PreH12 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH13 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH14 : (points_in_bound pts_cur )) (PreH15 : (point_in_bound (point_mk (gx) (gy)) )) (PreH16 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH17 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH18 : (leftmost (point_mk (gx) (gy)) pts_cur )) (PreH19 : (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
  (point_polar_partitioned_at (point_mk (gx) (gy)) pts_cur low (i + 1 ) (i + 1 ) )
.

Definition partition_polar_points_return_wit_2_split_goal_2 :=
forall (pts_l: (@list Point)) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z)  `(Inhabited Point) (PreH1 : ((i + 1 ) = high)) (PreH2 : (j >= high)) (PreH3 : (((@Zlength Point) (pts_cur)) = n)) (PreH4 : (0 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (0 <= low)) (PreH7 : (low <= high)) (PreH8 : (high < n)) (PreH9 : ((low - 1 ) <= i)) (PreH10 : (i < j)) (PreH11 : (j <= high)) (PreH12 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH13 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH14 : (points_in_bound pts_cur )) (PreH15 : (point_in_bound (point_mk (gx) (gy)) )) (PreH16 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH17 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH18 : (leftmost (point_mk (gx) (gy)) pts_cur )) (PreH19 : (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
  (point_same_outside_range pts_l pts_cur low (i + 1 ) )
.

Definition partition_polar_points_return_wit_2_split_goal_3 :=
forall (pts_l: (@list Point)) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z)  `(Inhabited Point) (PreH1 : ((i + 1 ) = high)) (PreH2 : (j >= high)) (PreH3 : (((@Zlength Point) (pts_cur)) = n)) (PreH4 : (0 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (0 <= low)) (PreH7 : (low <= high)) (PreH8 : (high < n)) (PreH9 : ((low - 1 ) <= i)) (PreH10 : (i < j)) (PreH11 : (j <= high)) (PreH12 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH13 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH14 : (points_in_bound pts_cur )) (PreH15 : (point_in_bound (point_mk (gx) (gy)) )) (PreH16 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH17 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH18 : (leftmost (point_mk (gx) (gy)) pts_cur )) (PreH19 : (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
  (point_permutation pts_l pts_cur )
.

Definition partition_polar_points_partial_solve_wit_1 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z)  `(Inhabited Point) (PreH1 : (0 <= low)) (PreH2 : (low <= high)) (PreH3 : (high < n)) (PreH4 : (0 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (((@Zlength Point) (pts_l)) = n)) (PreH7 : (points_in_bound pts_l )) (PreH8 : (point_in_bound (point_mk (gx) (gy)) )) (PreH9 : (leftmost (point_mk (gx) (gy)) pts_l )),
  (PointArray.full pts n pts_l )
|--
  “ (0 <= low) ”
  &&  “ (low <= high) ”
  &&  “ (high < n) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (((@Zlength Point) (pts_l)) = n) ”
  &&  “ (points_in_bound pts_l ) ”
  &&  “ (point_in_bound (point_mk (gx) (gy)) ) ”
  &&  “ (leftmost (point_mk (gx) (gy)) pts_l ) ”
  &&  ((&(((pts + (high * sizeof( "Point" ))))  # "Point" ->ₛ "x")) # Int  |-> (point_x ((Znth high pts_l inhabitant))))
  **  (PointArray.missing_i pts high 0 n pts_l )
  **  ((&(((pts + (high * sizeof( "Point" ))))  # "Point" ->ₛ "y")) # Int  |-> (point_y ((Znth high pts_l inhabitant))))
.

Definition partition_polar_points_partial_solve_wit_2 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z)  `(Inhabited Point) (PreH1 : (0 <= low)) (PreH2 : (low <= high)) (PreH3 : (high < n)) (PreH4 : (0 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (((@Zlength Point) (pts_l)) = n)) (PreH7 : (points_in_bound pts_l )) (PreH8 : (point_in_bound (point_mk (gx) (gy)) )) (PreH9 : (leftmost (point_mk (gx) (gy)) pts_l )),
  (PointArray.full pts n pts_l )
|--
  “ (0 <= low) ”
  &&  “ (low <= high) ”
  &&  “ (high < n) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (((@Zlength Point) (pts_l)) = n) ”
  &&  “ (points_in_bound pts_l ) ”
  &&  “ (point_in_bound (point_mk (gx) (gy)) ) ”
  &&  “ (leftmost (point_mk (gx) (gy)) pts_l ) ”
  &&  ((&(((pts + (high * sizeof( "Point" ))))  # "Point" ->ₛ "y")) # Int  |-> (point_y ((Znth high pts_l inhabitant))))
  **  (PointArray.missing_i pts high 0 n pts_l )
  **  ((&(((pts + (high * sizeof( "Point" ))))  # "Point" ->ₛ "x")) # Int  |-> (point_x ((Znth high pts_l inhabitant))))
.

Definition partition_polar_points_partial_solve_wit_3 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z)  `(Inhabited Point) (PreH1 : (j < high)) (PreH2 : (((@Zlength Point) (pts_cur)) = n)) (PreH3 : (0 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (0 <= low)) (PreH6 : (low <= high)) (PreH7 : (high < n)) (PreH8 : ((low - 1 ) <= i)) (PreH9 : (i < j)) (PreH10 : (j <= high)) (PreH11 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH12 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH13 : (points_in_bound pts_cur )) (PreH14 : (point_in_bound (point_mk (gx) (gy)) )) (PreH15 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH16 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH17 : (leftmost (point_mk (gx) (gy)) pts_cur )) (PreH18 : (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
  (PointArray.full pts n pts_cur )
|--
  “ (j < high) ”
  &&  “ (((@Zlength Point) (pts_cur)) = n) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= low) ”
  &&  “ (low <= high) ”
  &&  “ (high < n) ”
  &&  “ ((low - 1 ) <= i) ”
  &&  “ (i < j) ”
  &&  “ (j <= high) ”
  &&  “ (((Znth high pts_cur inhabitant).(x) ) = pivot_x) ”
  &&  “ (((Znth high pts_cur inhabitant).(y) ) = pivot_y) ”
  &&  “ (points_in_bound pts_cur ) ”
  &&  “ (point_in_bound (point_mk (gx) (gy)) ) ”
  &&  “ (point_in_bound (point_mk (pivot_x) (pivot_y)) ) ”
  &&  “ (leftmost (point_mk (gx) (gy)) pts_l ) ”
  &&  “ (leftmost (point_mk (gx) (gy)) pts_cur ) ”
  &&  “ (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j ) ”
  &&  ((&(((pts + (j * sizeof( "Point" ))))  # "Point" ->ₛ "x")) # Int  |-> (point_x ((Znth j pts_cur inhabitant))))
  **  (PointArray.missing_i pts j 0 n pts_cur )
  **  ((&(((pts + (j * sizeof( "Point" ))))  # "Point" ->ₛ "y")) # Int  |-> (point_y ((Znth j pts_cur inhabitant))))
.

Definition partition_polar_points_partial_solve_wit_4 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z)  `(Inhabited Point) (PreH1 : (j < high)) (PreH2 : (((@Zlength Point) (pts_cur)) = n)) (PreH3 : (0 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (0 <= low)) (PreH6 : (low <= high)) (PreH7 : (high < n)) (PreH8 : ((low - 1 ) <= i)) (PreH9 : (i < j)) (PreH10 : (j <= high)) (PreH11 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH12 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH13 : (points_in_bound pts_cur )) (PreH14 : (point_in_bound (point_mk (gx) (gy)) )) (PreH15 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH16 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH17 : (leftmost (point_mk (gx) (gy)) pts_cur )) (PreH18 : (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
  (PointArray.full pts n pts_cur )
|--
  “ (j < high) ”
  &&  “ (((@Zlength Point) (pts_cur)) = n) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= low) ”
  &&  “ (low <= high) ”
  &&  “ (high < n) ”
  &&  “ ((low - 1 ) <= i) ”
  &&  “ (i < j) ”
  &&  “ (j <= high) ”
  &&  “ (((Znth high pts_cur inhabitant).(x) ) = pivot_x) ”
  &&  “ (((Znth high pts_cur inhabitant).(y) ) = pivot_y) ”
  &&  “ (points_in_bound pts_cur ) ”
  &&  “ (point_in_bound (point_mk (gx) (gy)) ) ”
  &&  “ (point_in_bound (point_mk (pivot_x) (pivot_y)) ) ”
  &&  “ (leftmost (point_mk (gx) (gy)) pts_l ) ”
  &&  “ (leftmost (point_mk (gx) (gy)) pts_cur ) ”
  &&  “ (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j ) ”
  &&  ((&(((pts + (j * sizeof( "Point" ))))  # "Point" ->ₛ "y")) # Int  |-> (point_y ((Znth j pts_cur inhabitant))))
  **  (PointArray.missing_i pts j 0 n pts_cur )
  **  ((&(((pts + (j * sizeof( "Point" ))))  # "Point" ->ₛ "x")) # Int  |-> (point_x ((Znth j pts_cur inhabitant))))
.

Definition partition_polar_points_partial_solve_wit_5_pure :=
(
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z)  `(Inhabited Point) (PreH1 : (j < high)) (PreH2 : (((@Zlength Point) (pts_cur)) = n)) (PreH3 : (0 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (0 <= low)) (PreH6 : (low <= high)) (PreH7 : (high < n)) (PreH8 : ((low - 1 ) <= i)) (PreH9 : (i < j)) (PreH10 : (j <= high)) (PreH11 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH12 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH13 : (points_in_bound pts_cur )) (PreH14 : (point_in_bound (point_mk (gx) (gy)) )) (PreH15 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH16 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH17 : (leftmost (point_mk (gx) (gy)) pts_cur )) (PreH18 : (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
  ((( &( "c" ) )) # Int  |->_)
  **  (PointArray.full pts n pts_cur )
  **  ((( &( "ay" ) )) # Int  |-> (point_y ((Znth j pts_cur inhabitant))))
  **  ((( &( "ax" ) )) # Int  |-> (point_x ((Znth j pts_cur inhabitant))))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "pivot_x" ) )) # Int  |-> pivot_x)
  **  ((( &( "pivot_y" ) )) # Int  |-> pivot_y)
|--
  “ (point_in_bound (point_mk ((point_x ((Znth j pts_cur inhabitant)))) ((point_y ((Znth j pts_cur inhabitant))))) ) ”
) \/
(
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z)  `(Inhabited Point) (PreH1 : (pivot_y <= INT_MAX)) (PreH2 : (pivot_x <= INT_MAX)) (PreH3 : (j <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : (gy <= INT_MAX)) (PreH6 : (gx <= INT_MAX)) (PreH7 : (high <= INT_MAX)) (PreH8 : (low <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : ((point_x ((Znth j pts_cur inhabitant))) <= INT_MAX)) (PreH11 : ((point_y ((Znth j pts_cur inhabitant))) <= INT_MAX)) (PreH12 : (pivot_y >= INT_MIN)) (PreH13 : (pivot_x >= INT_MIN)) (PreH14 : (j >= INT_MIN)) (PreH15 : (i >= INT_MIN)) (PreH16 : (gy >= INT_MIN)) (PreH17 : (gx >= INT_MIN)) (PreH18 : (high >= INT_MIN)) (PreH19 : (low >= INT_MIN)) (PreH20 : (n >= INT_MIN)) (PreH21 : ((point_x ((Znth j pts_cur inhabitant))) >= INT_MIN)) (PreH22 : ((point_y ((Znth j pts_cur inhabitant))) >= INT_MIN)) (PreH23 : (j < high)) (PreH24 : (((@Zlength Point) (pts_cur)) = n)) (PreH25 : (0 <= n)) (PreH26 : (n <= 50000)) (PreH27 : (0 <= low)) (PreH28 : (low <= high)) (PreH29 : (high < n)) (PreH30 : ((low - 1 ) <= i)) (PreH31 : (i < j)) (PreH32 : (j <= high)) (PreH33 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH34 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH35 : (points_in_bound pts_cur )) (PreH36 : (point_in_bound (point_mk (gx) (gy)) )) (PreH37 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH38 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH39 : (leftmost (point_mk (gx) (gy)) pts_cur )) (PreH40 : (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
  ((( &( "c" ) )) # Int  |->_)
  **  (PointArray.full pts n pts_cur )
  **  ((( &( "ay" ) )) # Int  |-> (point_y ((Znth j pts_cur inhabitant))))
  **  ((( &( "ax" ) )) # Int  |-> (point_x ((Znth j pts_cur inhabitant))))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "pivot_x" ) )) # Int  |-> pivot_x)
  **  ((( &( "pivot_y" ) )) # Int  |-> pivot_y)
|--
  “ (point_in_bound (point_mk ((point_x ((Znth j pts_cur inhabitant)))) ((point_y ((Znth j pts_cur inhabitant))))) ) ”
).

Definition partition_polar_points_partial_solve_wit_5_pure_split_goal_1 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z)  `(Inhabited Point) (PreH1 : (pivot_y <= INT_MAX)) (PreH2 : (pivot_x <= INT_MAX)) (PreH3 : (j <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : (gy <= INT_MAX)) (PreH6 : (gx <= INT_MAX)) (PreH7 : (high <= INT_MAX)) (PreH8 : (low <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : ((point_x ((Znth j pts_cur inhabitant))) <= INT_MAX)) (PreH11 : ((point_y ((Znth j pts_cur inhabitant))) <= INT_MAX)) (PreH12 : (pivot_y >= INT_MIN)) (PreH13 : (pivot_x >= INT_MIN)) (PreH14 : (j >= INT_MIN)) (PreH15 : (i >= INT_MIN)) (PreH16 : (gy >= INT_MIN)) (PreH17 : (gx >= INT_MIN)) (PreH18 : (high >= INT_MIN)) (PreH19 : (low >= INT_MIN)) (PreH20 : (n >= INT_MIN)) (PreH21 : ((point_x ((Znth j pts_cur inhabitant))) >= INT_MIN)) (PreH22 : ((point_y ((Znth j pts_cur inhabitant))) >= INT_MIN)) (PreH23 : (j < high)) (PreH24 : (((@Zlength Point) (pts_cur)) = n)) (PreH25 : (0 <= n)) (PreH26 : (n <= 50000)) (PreH27 : (0 <= low)) (PreH28 : (low <= high)) (PreH29 : (high < n)) (PreH30 : ((low - 1 ) <= i)) (PreH31 : (i < j)) (PreH32 : (j <= high)) (PreH33 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH34 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH35 : (points_in_bound pts_cur )) (PreH36 : (point_in_bound (point_mk (gx) (gy)) )) (PreH37 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH38 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH39 : (leftmost (point_mk (gx) (gy)) pts_cur )) (PreH40 : (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
  ((( &( "c" ) )) # Int  |->_)
  **  (PointArray.full pts n pts_cur )
  **  ((( &( "ay" ) )) # Int  |-> (point_y ((Znth j pts_cur inhabitant))))
  **  ((( &( "ax" ) )) # Int  |-> (point_x ((Znth j pts_cur inhabitant))))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "pivot_x" ) )) # Int  |-> pivot_x)
  **  ((( &( "pivot_y" ) )) # Int  |-> pivot_y)
|--
  “ (point_in_bound (point_mk ((point_x ((Znth j pts_cur inhabitant)))) ((point_y ((Znth j pts_cur inhabitant))))) ) ”
.

Definition partition_polar_points_partial_solve_wit_5_aux :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z)  `(Inhabited Point) (PreH1 : (j < high)) (PreH2 : (((@Zlength Point) (pts_cur)) = n)) (PreH3 : (0 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (0 <= low)) (PreH6 : (low <= high)) (PreH7 : (high < n)) (PreH8 : ((low - 1 ) <= i)) (PreH9 : (i < j)) (PreH10 : (j <= high)) (PreH11 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH12 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH13 : (points_in_bound pts_cur )) (PreH14 : (point_in_bound (point_mk (gx) (gy)) )) (PreH15 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH16 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH17 : (leftmost (point_mk (gx) (gy)) pts_cur )) (PreH18 : (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
  (PointArray.full pts n pts_cur )
|--
  “ (point_in_bound (point_mk (gx) (gy)) ) ”
  &&  “ (point_in_bound (point_mk ((point_x ((Znth j pts_cur inhabitant)))) ((point_y ((Znth j pts_cur inhabitant))))) ) ”
  &&  “ (point_in_bound (point_mk (pivot_x) (pivot_y)) ) ”
  &&  “ (j < high) ”
  &&  “ (((@Zlength Point) (pts_cur)) = n) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= low) ”
  &&  “ (low <= high) ”
  &&  “ (high < n) ”
  &&  “ ((low - 1 ) <= i) ”
  &&  “ (i < j) ”
  &&  “ (j <= high) ”
  &&  “ (((Znth high pts_cur inhabitant).(x) ) = pivot_x) ”
  &&  “ (((Znth high pts_cur inhabitant).(y) ) = pivot_y) ”
  &&  “ (points_in_bound pts_cur ) ”
  &&  “ (point_in_bound (point_mk (gx) (gy)) ) ”
  &&  “ (point_in_bound (point_mk (pivot_x) (pivot_y)) ) ”
  &&  “ (leftmost (point_mk (gx) (gy)) pts_l ) ”
  &&  “ (leftmost (point_mk (gx) (gy)) pts_cur ) ”
  &&  “ (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j ) ”
  &&  (PointArray.full pts n pts_cur )
.

Definition partition_polar_points_partial_solve_wit_5 := partition_polar_points_partial_solve_wit_5_pure -> partition_polar_points_partial_solve_wit_5_aux.

Definition partition_polar_points_partial_solve_wit_6 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z) (retval: Z)  `(Inhabited Point) (PreH1 : ((i + 1 ) <> j)) (PreH2 : (retval <= 0)) (PreH3 : (retval = (point_cmp_polar ((point_mk (gx) (gy))) ((point_mk ((point_x ((Znth j pts_cur inhabitant)))) ((point_y ((Znth j pts_cur inhabitant)))))) ((point_mk (pivot_x) (pivot_y)))))) (PreH4 : (j < high)) (PreH5 : (((@Zlength Point) (pts_cur)) = n)) (PreH6 : (0 <= n)) (PreH7 : (n <= 50000)) (PreH8 : (0 <= low)) (PreH9 : (low <= high)) (PreH10 : (high < n)) (PreH11 : ((low - 1 ) <= i)) (PreH12 : (i < j)) (PreH13 : (j <= high)) (PreH14 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH15 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH16 : (points_in_bound pts_cur )) (PreH17 : (point_in_bound (point_mk (gx) (gy)) )) (PreH18 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH19 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH20 : (leftmost (point_mk (gx) (gy)) pts_cur )) (PreH21 : (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
  (PointArray.full pts n pts_cur )
|--
  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < n) ”
  &&  “ ((i + 1 ) <> j) ”
  &&  “ (((@Zlength Point) (pts_cur)) = n) ”
  &&  “ ((i + 1 ) <> j) ”
  &&  “ (retval <= 0) ”
  &&  “ (retval = (point_cmp_polar ((point_mk (gx) (gy))) ((point_mk ((point_x ((Znth j pts_cur inhabitant)))) ((point_y ((Znth j pts_cur inhabitant)))))) ((point_mk (pivot_x) (pivot_y))))) ”
  &&  “ (j < high) ”
  &&  “ (((@Zlength Point) (pts_cur)) = n) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= low) ”
  &&  “ (low <= high) ”
  &&  “ (high < n) ”
  &&  “ ((low - 1 ) <= i) ”
  &&  “ (i < j) ”
  &&  “ (j <= high) ”
  &&  “ (((Znth high pts_cur inhabitant).(x) ) = pivot_x) ”
  &&  “ (((Znth high pts_cur inhabitant).(y) ) = pivot_y) ”
  &&  “ (points_in_bound pts_cur ) ”
  &&  “ (point_in_bound (point_mk (gx) (gy)) ) ”
  &&  “ (point_in_bound (point_mk (pivot_x) (pivot_y)) ) ”
  &&  “ (leftmost (point_mk (gx) (gy)) pts_l ) ”
  &&  “ (leftmost (point_mk (gx) (gy)) pts_cur ) ”
  &&  “ (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j ) ”
  &&  (PointArray.full pts n pts_cur )
.

Definition partition_polar_points_partial_solve_wit_7 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z)  `(Inhabited Point) (PreH1 : ((i + 1 ) <> high)) (PreH2 : (j >= high)) (PreH3 : (((@Zlength Point) (pts_cur)) = n)) (PreH4 : (0 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (0 <= low)) (PreH7 : (low <= high)) (PreH8 : (high < n)) (PreH9 : ((low - 1 ) <= i)) (PreH10 : (i < j)) (PreH11 : (j <= high)) (PreH12 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH13 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH14 : (points_in_bound pts_cur )) (PreH15 : (point_in_bound (point_mk (gx) (gy)) )) (PreH16 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH17 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH18 : (leftmost (point_mk (gx) (gy)) pts_cur )) (PreH19 : (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
  (PointArray.full pts n pts_cur )
|--
  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) < n) ”
  &&  “ (0 <= high) ”
  &&  “ (high < n) ”
  &&  “ ((i + 1 ) <> high) ”
  &&  “ (((@Zlength Point) (pts_cur)) = n) ”
  &&  “ ((i + 1 ) <> high) ”
  &&  “ (j >= high) ”
  &&  “ (((@Zlength Point) (pts_cur)) = n) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= low) ”
  &&  “ (low <= high) ”
  &&  “ (high < n) ”
  &&  “ ((low - 1 ) <= i) ”
  &&  “ (i < j) ”
  &&  “ (j <= high) ”
  &&  “ (((Znth high pts_cur inhabitant).(x) ) = pivot_x) ”
  &&  “ (((Znth high pts_cur inhabitant).(y) ) = pivot_y) ”
  &&  “ (points_in_bound pts_cur ) ”
  &&  “ (point_in_bound (point_mk (gx) (gy)) ) ”
  &&  “ (point_in_bound (point_mk (pivot_x) (pivot_y)) ) ”
  &&  “ (leftmost (point_mk (gx) (gy)) pts_l ) ”
  &&  “ (leftmost (point_mk (gx) (gy)) pts_cur ) ”
  &&  “ (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j ) ”
  &&  (PointArray.full pts n pts_cur )
.

(*----- Function quicksort_polar_points -----*)

Definition quicksort_polar_points_safety_wit_1 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (left: Z) (right: Z) (gx: Z) (gy: Z) (retval: Z) (pts_out: (@list Point))  (PreH1 : (retval > left)) (PreH2 : (left <= retval)) (PreH3 : (retval <= right)) (PreH4 : (((@Zlength Point) (pts_out)) = n)) (PreH5 : (points_in_bound pts_out )) (PreH6 : (leftmost (point_mk (gx) (gy)) pts_out )) (PreH7 : (point_permutation pts_l pts_out )) (PreH8 : (point_same_outside_range pts_l pts_out left right )) (PreH9 : (point_polar_partitioned_at (point_mk (gx) (gy)) pts_out left right retval )) (PreH10 : (left < right)) (PreH11 : (0 <= n)) (PreH12 : (n <= 50000)) (PreH13 : (0 <= left)) (PreH14 : ((-1) <= right)) (PreH15 : (right < n)) (PreH16 : (((@Zlength Point) (pts_l)) = n)) (PreH17 : (points_in_bound pts_l )) (PreH18 : (point_in_bound (point_mk (gx) (gy)) )) (PreH19 : (leftmost (point_mk (gx) (gy)) pts_l )),
  (PointArray.full pts n pts_out )
  **  ((( &( "p" ) )) # Int  |-> retval)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
|--
  “ ((retval - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (retval - 1 )) ”
.

Definition quicksort_polar_points_safety_wit_2 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (left: Z) (right: Z) (gx: Z) (gy: Z) (retval: Z) (pts_out: (@list Point))  (PreH1 : (retval > left)) (PreH2 : (left <= retval)) (PreH3 : (retval <= right)) (PreH4 : (((@Zlength Point) (pts_out)) = n)) (PreH5 : (points_in_bound pts_out )) (PreH6 : (leftmost (point_mk (gx) (gy)) pts_out )) (PreH7 : (point_permutation pts_l pts_out )) (PreH8 : (point_same_outside_range pts_l pts_out left right )) (PreH9 : (point_polar_partitioned_at (point_mk (gx) (gy)) pts_out left right retval )) (PreH10 : (left < right)) (PreH11 : (0 <= n)) (PreH12 : (n <= 50000)) (PreH13 : (0 <= left)) (PreH14 : ((-1) <= right)) (PreH15 : (right < n)) (PreH16 : (((@Zlength Point) (pts_l)) = n)) (PreH17 : (points_in_bound pts_l )) (PreH18 : (point_in_bound (point_mk (gx) (gy)) )) (PreH19 : (leftmost (point_mk (gx) (gy)) pts_l )),
  (PointArray.full pts n pts_out )
  **  ((( &( "p" ) )) # Int  |-> retval)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition quicksort_polar_points_safety_wit_3 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (left: Z) (right: Z) (gx: Z) (gy: Z) (retval: Z) (pts_out: (@list Point))  (PreH1 : (retval >= right)) (PreH2 : (retval <= left)) (PreH3 : (left <= retval)) (PreH4 : (retval <= right)) (PreH5 : (((@Zlength Point) (pts_out)) = n)) (PreH6 : (points_in_bound pts_out )) (PreH7 : (leftmost (point_mk (gx) (gy)) pts_out )) (PreH8 : (point_permutation pts_l pts_out )) (PreH9 : (point_same_outside_range pts_l pts_out left right )) (PreH10 : (point_polar_partitioned_at (point_mk (gx) (gy)) pts_out left right retval )) (PreH11 : (left < right)) (PreH12 : (0 <= n)) (PreH13 : (n <= 50000)) (PreH14 : (0 <= left)) (PreH15 : ((-1) <= right)) (PreH16 : (right < n)) (PreH17 : (((@Zlength Point) (pts_l)) = n)) (PreH18 : (points_in_bound pts_l )) (PreH19 : (point_in_bound (point_mk (gx) (gy)) )) (PreH20 : (leftmost (point_mk (gx) (gy)) pts_l )),
  (PointArray.full pts n pts_out )
  **  ((( &( "p" ) )) # Int  |-> retval)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
|--
  “ False ”
.

Definition quicksort_polar_points_safety_wit_4 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (left: Z) (right: Z) (gx: Z) (gy: Z) (retval: Z) (pts_out: (@list Point)) (pts_out_2: (@list Point))  (PreH1 : (retval < right)) (PreH2 : (((@Zlength Point) (pts_out_2)) = n)) (PreH3 : (points_in_bound pts_out_2 )) (PreH4 : (leftmost (point_mk (gx) (gy)) pts_out_2 )) (PreH5 : (point_permutation pts_out pts_out_2 )) (PreH6 : (point_same_outside_range pts_out pts_out_2 left (retval - 1 ) )) (PreH7 : (point_sorted_range (point_mk (gx) (gy)) pts_out_2 left (retval - 1 ) )) (PreH8 : (retval > left)) (PreH9 : (left <= retval)) (PreH10 : (retval <= right)) (PreH11 : (((@Zlength Point) (pts_out)) = n)) (PreH12 : (points_in_bound pts_out )) (PreH13 : (leftmost (point_mk (gx) (gy)) pts_out )) (PreH14 : (point_permutation pts_l pts_out )) (PreH15 : (point_same_outside_range pts_l pts_out left right )) (PreH16 : (point_polar_partitioned_at (point_mk (gx) (gy)) pts_out left right retval )) (PreH17 : (left < right)) (PreH18 : (0 <= n)) (PreH19 : (n <= 50000)) (PreH20 : (0 <= left)) (PreH21 : ((-1) <= right)) (PreH22 : (right < n)) (PreH23 : (((@Zlength Point) (pts_l)) = n)) (PreH24 : (points_in_bound pts_l )) (PreH25 : (point_in_bound (point_mk (gx) (gy)) )) (PreH26 : (leftmost (point_mk (gx) (gy)) pts_l )),
  (PointArray.full pts n pts_out_2 )
  **  ((( &( "p" ) )) # Int  |-> retval)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
|--
  “ ((retval + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (retval + 1 )) ”
.

Definition quicksort_polar_points_safety_wit_5 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (left: Z) (right: Z) (gx: Z) (gy: Z) (retval: Z) (pts_out: (@list Point)) (pts_out_2: (@list Point))  (PreH1 : (retval < right)) (PreH2 : (((@Zlength Point) (pts_out_2)) = n)) (PreH3 : (points_in_bound pts_out_2 )) (PreH4 : (leftmost (point_mk (gx) (gy)) pts_out_2 )) (PreH5 : (point_permutation pts_out pts_out_2 )) (PreH6 : (point_same_outside_range pts_out pts_out_2 left (retval - 1 ) )) (PreH7 : (point_sorted_range (point_mk (gx) (gy)) pts_out_2 left (retval - 1 ) )) (PreH8 : (retval > left)) (PreH9 : (left <= retval)) (PreH10 : (retval <= right)) (PreH11 : (((@Zlength Point) (pts_out)) = n)) (PreH12 : (points_in_bound pts_out )) (PreH13 : (leftmost (point_mk (gx) (gy)) pts_out )) (PreH14 : (point_permutation pts_l pts_out )) (PreH15 : (point_same_outside_range pts_l pts_out left right )) (PreH16 : (point_polar_partitioned_at (point_mk (gx) (gy)) pts_out left right retval )) (PreH17 : (left < right)) (PreH18 : (0 <= n)) (PreH19 : (n <= 50000)) (PreH20 : (0 <= left)) (PreH21 : ((-1) <= right)) (PreH22 : (right < n)) (PreH23 : (((@Zlength Point) (pts_l)) = n)) (PreH24 : (points_in_bound pts_l )) (PreH25 : (point_in_bound (point_mk (gx) (gy)) )) (PreH26 : (leftmost (point_mk (gx) (gy)) pts_l )),
  (PointArray.full pts n pts_out_2 )
  **  ((( &( "p" ) )) # Int  |-> retval)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition quicksort_polar_points_safety_wit_6 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (left: Z) (right: Z) (gx: Z) (gy: Z) (retval: Z) (pts_out: (@list Point))  (PreH1 : (retval < right)) (PreH2 : (retval <= left)) (PreH3 : (left <= retval)) (PreH4 : (retval <= right)) (PreH5 : (((@Zlength Point) (pts_out)) = n)) (PreH6 : (points_in_bound pts_out )) (PreH7 : (leftmost (point_mk (gx) (gy)) pts_out )) (PreH8 : (point_permutation pts_l pts_out )) (PreH9 : (point_same_outside_range pts_l pts_out left right )) (PreH10 : (point_polar_partitioned_at (point_mk (gx) (gy)) pts_out left right retval )) (PreH11 : (left < right)) (PreH12 : (0 <= n)) (PreH13 : (n <= 50000)) (PreH14 : (0 <= left)) (PreH15 : ((-1) <= right)) (PreH16 : (right < n)) (PreH17 : (((@Zlength Point) (pts_l)) = n)) (PreH18 : (points_in_bound pts_l )) (PreH19 : (point_in_bound (point_mk (gx) (gy)) )) (PreH20 : (leftmost (point_mk (gx) (gy)) pts_l )),
  (PointArray.full pts n pts_out )
  **  ((( &( "p" ) )) # Int  |-> retval)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
|--
  “ ((retval + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (retval + 1 )) ”
.

Definition quicksort_polar_points_safety_wit_7 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (left: Z) (right: Z) (gx: Z) (gy: Z) (retval: Z) (pts_out: (@list Point))  (PreH1 : (retval < right)) (PreH2 : (retval <= left)) (PreH3 : (left <= retval)) (PreH4 : (retval <= right)) (PreH5 : (((@Zlength Point) (pts_out)) = n)) (PreH6 : (points_in_bound pts_out )) (PreH7 : (leftmost (point_mk (gx) (gy)) pts_out )) (PreH8 : (point_permutation pts_l pts_out )) (PreH9 : (point_same_outside_range pts_l pts_out left right )) (PreH10 : (point_polar_partitioned_at (point_mk (gx) (gy)) pts_out left right retval )) (PreH11 : (left < right)) (PreH12 : (0 <= n)) (PreH13 : (n <= 50000)) (PreH14 : (0 <= left)) (PreH15 : ((-1) <= right)) (PreH16 : (right < n)) (PreH17 : (((@Zlength Point) (pts_l)) = n)) (PreH18 : (points_in_bound pts_l )) (PreH19 : (point_in_bound (point_mk (gx) (gy)) )) (PreH20 : (leftmost (point_mk (gx) (gy)) pts_l )),
  (PointArray.full pts n pts_out )
  **  ((( &( "p" ) )) # Int  |-> retval)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition quicksort_polar_points_return_wit_1 :=
(
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (left: Z) (right: Z) (gx: Z) (gy: Z) (retval: Z) (pts_out: (@list Point)) (pts_out_2: (@list Point)) (pts_out_3: (@list Point))  (PreH1 : (((@Zlength Point) (pts_out_3)) = n)) (PreH2 : (points_in_bound pts_out_3 )) (PreH3 : (leftmost (point_mk (gx) (gy)) pts_out_3 )) (PreH4 : (point_permutation pts_out_2 pts_out_3 )) (PreH5 : (point_same_outside_range pts_out_2 pts_out_3 (retval + 1 ) right )) (PreH6 : (point_sorted_range (point_mk (gx) (gy)) pts_out_3 (retval + 1 ) right )) (PreH7 : (retval < right)) (PreH8 : (((@Zlength Point) (pts_out_2)) = n)) (PreH9 : (points_in_bound pts_out_2 )) (PreH10 : (leftmost (point_mk (gx) (gy)) pts_out_2 )) (PreH11 : (point_permutation pts_out pts_out_2 )) (PreH12 : (point_same_outside_range pts_out pts_out_2 left (retval - 1 ) )) (PreH13 : (point_sorted_range (point_mk (gx) (gy)) pts_out_2 left (retval - 1 ) )) (PreH14 : (retval > left)) (PreH15 : (left <= retval)) (PreH16 : (retval <= right)) (PreH17 : (((@Zlength Point) (pts_out)) = n)) (PreH18 : (points_in_bound pts_out )) (PreH19 : (leftmost (point_mk (gx) (gy)) pts_out )) (PreH20 : (point_permutation pts_l pts_out )) (PreH21 : (point_same_outside_range pts_l pts_out left right )) (PreH22 : (point_polar_partitioned_at (point_mk (gx) (gy)) pts_out left right retval )) (PreH23 : (left < right)) (PreH24 : (0 <= n)) (PreH25 : (n <= 50000)) (PreH26 : (0 <= left)) (PreH27 : ((-1) <= right)) (PreH28 : (right < n)) (PreH29 : (((@Zlength Point) (pts_l)) = n)) (PreH30 : (points_in_bound pts_l )) (PreH31 : (point_in_bound (point_mk (gx) (gy)) )) (PreH32 : (leftmost (point_mk (gx) (gy)) pts_l )),
  (PointArray.full pts n pts_out_3 )
|--
  EX (pts_out_4: (@list Point)) ,
  “ (((@Zlength Point) (pts_out_4)) = n) ”
  &&  “ (points_in_bound pts_out_4 ) ”
  &&  “ (leftmost (point_mk (gx) (gy)) pts_out_4 ) ”
  &&  “ (point_permutation pts_l pts_out_4 ) ”
  &&  “ (point_same_outside_range pts_l pts_out_4 left right ) ”
  &&  “ (point_sorted_range (point_mk (gx) (gy)) pts_out_4 left right ) ”
  &&  (PointArray.full pts n pts_out_4 )
) \/
(
forall (pts_l: (@list Point)) (n: Z) (left: Z) (right: Z) (gx: Z) (gy: Z) (retval: Z) (pts_out: (@list Point)) (pts_out_2: (@list Point)) (pts_out_3: (@list Point))  (PreH1 : (((@Zlength Point) (pts_out_3)) = n)) (PreH2 : (points_in_bound pts_out_3 )) (PreH3 : (leftmost (point_mk (gx) (gy)) pts_out_3 )) (PreH4 : (point_permutation pts_out_2 pts_out_3 )) (PreH5 : (point_same_outside_range pts_out_2 pts_out_3 (retval + 1 ) right )) (PreH6 : (point_sorted_range (point_mk (gx) (gy)) pts_out_3 (retval + 1 ) right )) (PreH7 : (retval < right)) (PreH8 : (((@Zlength Point) (pts_out_2)) = n)) (PreH9 : (points_in_bound pts_out_2 )) (PreH10 : (leftmost (point_mk (gx) (gy)) pts_out_2 )) (PreH11 : (point_permutation pts_out pts_out_2 )) (PreH12 : (point_same_outside_range pts_out pts_out_2 left (retval - 1 ) )) (PreH13 : (point_sorted_range (point_mk (gx) (gy)) pts_out_2 left (retval - 1 ) )) (PreH14 : (retval > left)) (PreH15 : (left <= retval)) (PreH16 : (retval <= right)) (PreH17 : (((@Zlength Point) (pts_out)) = n)) (PreH18 : (points_in_bound pts_out )) (PreH19 : (leftmost (point_mk (gx) (gy)) pts_out )) (PreH20 : (point_permutation pts_l pts_out )) (PreH21 : (point_same_outside_range pts_l pts_out left right )) (PreH22 : (point_polar_partitioned_at (point_mk (gx) (gy)) pts_out left right retval )) (PreH23 : (left < right)) (PreH24 : (0 <= n)) (PreH25 : (n <= 50000)) (PreH26 : (0 <= left)) (PreH27 : ((-1) <= right)) (PreH28 : (right < n)) (PreH29 : (((@Zlength Point) (pts_l)) = n)) (PreH30 : (points_in_bound pts_l )) (PreH31 : (point_in_bound (point_mk (gx) (gy)) )) (PreH32 : (leftmost (point_mk (gx) (gy)) pts_l )),
  TT && emp 
|--
  “ (point_sorted_range (point_mk (gx) (gy)) pts_out_3 left right ) ”
  &&  “ (point_same_outside_range pts_l pts_out_3 left right ) ”
  &&  “ (point_permutation pts_l pts_out_3 ) ”
  &&  emp
).

Definition quicksort_polar_points_return_wit_1_split_goal_1 :=
forall (pts_l: (@list Point)) (n: Z) (left: Z) (right: Z) (gx: Z) (gy: Z) (retval: Z) (pts_out: (@list Point)) (pts_out_2: (@list Point)) (pts_out_3: (@list Point))  (PreH1 : (((@Zlength Point) (pts_out_3)) = n)) (PreH2 : (points_in_bound pts_out_3 )) (PreH3 : (leftmost (point_mk (gx) (gy)) pts_out_3 )) (PreH4 : (point_permutation pts_out_2 pts_out_3 )) (PreH5 : (point_same_outside_range pts_out_2 pts_out_3 (retval + 1 ) right )) (PreH6 : (point_sorted_range (point_mk (gx) (gy)) pts_out_3 (retval + 1 ) right )) (PreH7 : (retval < right)) (PreH8 : (((@Zlength Point) (pts_out_2)) = n)) (PreH9 : (points_in_bound pts_out_2 )) (PreH10 : (leftmost (point_mk (gx) (gy)) pts_out_2 )) (PreH11 : (point_permutation pts_out pts_out_2 )) (PreH12 : (point_same_outside_range pts_out pts_out_2 left (retval - 1 ) )) (PreH13 : (point_sorted_range (point_mk (gx) (gy)) pts_out_2 left (retval - 1 ) )) (PreH14 : (retval > left)) (PreH15 : (left <= retval)) (PreH16 : (retval <= right)) (PreH17 : (((@Zlength Point) (pts_out)) = n)) (PreH18 : (points_in_bound pts_out )) (PreH19 : (leftmost (point_mk (gx) (gy)) pts_out )) (PreH20 : (point_permutation pts_l pts_out )) (PreH21 : (point_same_outside_range pts_l pts_out left right )) (PreH22 : (point_polar_partitioned_at (point_mk (gx) (gy)) pts_out left right retval )) (PreH23 : (left < right)) (PreH24 : (0 <= n)) (PreH25 : (n <= 50000)) (PreH26 : (0 <= left)) (PreH27 : ((-1) <= right)) (PreH28 : (right < n)) (PreH29 : (((@Zlength Point) (pts_l)) = n)) (PreH30 : (points_in_bound pts_l )) (PreH31 : (point_in_bound (point_mk (gx) (gy)) )) (PreH32 : (leftmost (point_mk (gx) (gy)) pts_l )),
  (point_sorted_range (point_mk (gx) (gy)) pts_out_3 left right )
.

Definition quicksort_polar_points_return_wit_1_split_goal_2 :=
forall (pts_l: (@list Point)) (n: Z) (left: Z) (right: Z) (gx: Z) (gy: Z) (retval: Z) (pts_out: (@list Point)) (pts_out_2: (@list Point)) (pts_out_3: (@list Point))  (PreH1 : (((@Zlength Point) (pts_out_3)) = n)) (PreH2 : (points_in_bound pts_out_3 )) (PreH3 : (leftmost (point_mk (gx) (gy)) pts_out_3 )) (PreH4 : (point_permutation pts_out_2 pts_out_3 )) (PreH5 : (point_same_outside_range pts_out_2 pts_out_3 (retval + 1 ) right )) (PreH6 : (point_sorted_range (point_mk (gx) (gy)) pts_out_3 (retval + 1 ) right )) (PreH7 : (retval < right)) (PreH8 : (((@Zlength Point) (pts_out_2)) = n)) (PreH9 : (points_in_bound pts_out_2 )) (PreH10 : (leftmost (point_mk (gx) (gy)) pts_out_2 )) (PreH11 : (point_permutation pts_out pts_out_2 )) (PreH12 : (point_same_outside_range pts_out pts_out_2 left (retval - 1 ) )) (PreH13 : (point_sorted_range (point_mk (gx) (gy)) pts_out_2 left (retval - 1 ) )) (PreH14 : (retval > left)) (PreH15 : (left <= retval)) (PreH16 : (retval <= right)) (PreH17 : (((@Zlength Point) (pts_out)) = n)) (PreH18 : (points_in_bound pts_out )) (PreH19 : (leftmost (point_mk (gx) (gy)) pts_out )) (PreH20 : (point_permutation pts_l pts_out )) (PreH21 : (point_same_outside_range pts_l pts_out left right )) (PreH22 : (point_polar_partitioned_at (point_mk (gx) (gy)) pts_out left right retval )) (PreH23 : (left < right)) (PreH24 : (0 <= n)) (PreH25 : (n <= 50000)) (PreH26 : (0 <= left)) (PreH27 : ((-1) <= right)) (PreH28 : (right < n)) (PreH29 : (((@Zlength Point) (pts_l)) = n)) (PreH30 : (points_in_bound pts_l )) (PreH31 : (point_in_bound (point_mk (gx) (gy)) )) (PreH32 : (leftmost (point_mk (gx) (gy)) pts_l )),
  (point_same_outside_range pts_l pts_out_3 left right )
.

Definition quicksort_polar_points_return_wit_1_split_goal_3 :=
forall (pts_l: (@list Point)) (n: Z) (left: Z) (right: Z) (gx: Z) (gy: Z) (retval: Z) (pts_out: (@list Point)) (pts_out_2: (@list Point)) (pts_out_3: (@list Point))  (PreH1 : (((@Zlength Point) (pts_out_3)) = n)) (PreH2 : (points_in_bound pts_out_3 )) (PreH3 : (leftmost (point_mk (gx) (gy)) pts_out_3 )) (PreH4 : (point_permutation pts_out_2 pts_out_3 )) (PreH5 : (point_same_outside_range pts_out_2 pts_out_3 (retval + 1 ) right )) (PreH6 : (point_sorted_range (point_mk (gx) (gy)) pts_out_3 (retval + 1 ) right )) (PreH7 : (retval < right)) (PreH8 : (((@Zlength Point) (pts_out_2)) = n)) (PreH9 : (points_in_bound pts_out_2 )) (PreH10 : (leftmost (point_mk (gx) (gy)) pts_out_2 )) (PreH11 : (point_permutation pts_out pts_out_2 )) (PreH12 : (point_same_outside_range pts_out pts_out_2 left (retval - 1 ) )) (PreH13 : (point_sorted_range (point_mk (gx) (gy)) pts_out_2 left (retval - 1 ) )) (PreH14 : (retval > left)) (PreH15 : (left <= retval)) (PreH16 : (retval <= right)) (PreH17 : (((@Zlength Point) (pts_out)) = n)) (PreH18 : (points_in_bound pts_out )) (PreH19 : (leftmost (point_mk (gx) (gy)) pts_out )) (PreH20 : (point_permutation pts_l pts_out )) (PreH21 : (point_same_outside_range pts_l pts_out left right )) (PreH22 : (point_polar_partitioned_at (point_mk (gx) (gy)) pts_out left right retval )) (PreH23 : (left < right)) (PreH24 : (0 <= n)) (PreH25 : (n <= 50000)) (PreH26 : (0 <= left)) (PreH27 : ((-1) <= right)) (PreH28 : (right < n)) (PreH29 : (((@Zlength Point) (pts_l)) = n)) (PreH30 : (points_in_bound pts_l )) (PreH31 : (point_in_bound (point_mk (gx) (gy)) )) (PreH32 : (leftmost (point_mk (gx) (gy)) pts_l )),
  (point_permutation pts_l pts_out_3 )
.

Definition quicksort_polar_points_return_wit_2 :=
(
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (left: Z) (right: Z) (gx: Z) (gy: Z) (retval: Z) (pts_out: (@list Point)) (pts_out_2: (@list Point))  (PreH1 : (((@Zlength Point) (pts_out_2)) = n)) (PreH2 : (points_in_bound pts_out_2 )) (PreH3 : (leftmost (point_mk (gx) (gy)) pts_out_2 )) (PreH4 : (point_permutation pts_out pts_out_2 )) (PreH5 : (point_same_outside_range pts_out pts_out_2 (retval + 1 ) right )) (PreH6 : (point_sorted_range (point_mk (gx) (gy)) pts_out_2 (retval + 1 ) right )) (PreH7 : (retval < right)) (PreH8 : (retval <= left)) (PreH9 : (left <= retval)) (PreH10 : (retval <= right)) (PreH11 : (((@Zlength Point) (pts_out)) = n)) (PreH12 : (points_in_bound pts_out )) (PreH13 : (leftmost (point_mk (gx) (gy)) pts_out )) (PreH14 : (point_permutation pts_l pts_out )) (PreH15 : (point_same_outside_range pts_l pts_out left right )) (PreH16 : (point_polar_partitioned_at (point_mk (gx) (gy)) pts_out left right retval )) (PreH17 : (left < right)) (PreH18 : (0 <= n)) (PreH19 : (n <= 50000)) (PreH20 : (0 <= left)) (PreH21 : ((-1) <= right)) (PreH22 : (right < n)) (PreH23 : (((@Zlength Point) (pts_l)) = n)) (PreH24 : (points_in_bound pts_l )) (PreH25 : (point_in_bound (point_mk (gx) (gy)) )) (PreH26 : (leftmost (point_mk (gx) (gy)) pts_l )),
  (PointArray.full pts n pts_out_2 )
|--
  EX (pts_out_3: (@list Point)) ,
  “ (((@Zlength Point) (pts_out_3)) = n) ”
  &&  “ (points_in_bound pts_out_3 ) ”
  &&  “ (leftmost (point_mk (gx) (gy)) pts_out_3 ) ”
  &&  “ (point_permutation pts_l pts_out_3 ) ”
  &&  “ (point_same_outside_range pts_l pts_out_3 left right ) ”
  &&  “ (point_sorted_range (point_mk (gx) (gy)) pts_out_3 left right ) ”
  &&  (PointArray.full pts n pts_out_3 )
) \/
(
forall (pts_l: (@list Point)) (n: Z) (left: Z) (right: Z) (gx: Z) (gy: Z) (retval: Z) (pts_out: (@list Point)) (pts_out_2: (@list Point))  (PreH1 : (((@Zlength Point) (pts_out_2)) = n)) (PreH2 : (points_in_bound pts_out_2 )) (PreH3 : (leftmost (point_mk (gx) (gy)) pts_out_2 )) (PreH4 : (point_permutation pts_out pts_out_2 )) (PreH5 : (point_same_outside_range pts_out pts_out_2 (retval + 1 ) right )) (PreH6 : (point_sorted_range (point_mk (gx) (gy)) pts_out_2 (retval + 1 ) right )) (PreH7 : (retval < right)) (PreH8 : (retval <= left)) (PreH9 : (left <= retval)) (PreH10 : (retval <= right)) (PreH11 : (((@Zlength Point) (pts_out)) = n)) (PreH12 : (points_in_bound pts_out )) (PreH13 : (leftmost (point_mk (gx) (gy)) pts_out )) (PreH14 : (point_permutation pts_l pts_out )) (PreH15 : (point_same_outside_range pts_l pts_out left right )) (PreH16 : (point_polar_partitioned_at (point_mk (gx) (gy)) pts_out left right retval )) (PreH17 : (left < right)) (PreH18 : (0 <= n)) (PreH19 : (n <= 50000)) (PreH20 : (0 <= left)) (PreH21 : ((-1) <= right)) (PreH22 : (right < n)) (PreH23 : (((@Zlength Point) (pts_l)) = n)) (PreH24 : (points_in_bound pts_l )) (PreH25 : (point_in_bound (point_mk (gx) (gy)) )) (PreH26 : (leftmost (point_mk (gx) (gy)) pts_l )),
  TT && emp 
|--
  “ (point_sorted_range (point_mk (gx) (gy)) pts_out_2 left right ) ”
  &&  “ (point_same_outside_range pts_l pts_out_2 left right ) ”
  &&  “ (point_permutation pts_l pts_out_2 ) ”
  &&  emp
).

Definition quicksort_polar_points_return_wit_2_split_goal_1 :=
forall (pts_l: (@list Point)) (n: Z) (left: Z) (right: Z) (gx: Z) (gy: Z) (retval: Z) (pts_out: (@list Point)) (pts_out_2: (@list Point))  (PreH1 : (((@Zlength Point) (pts_out_2)) = n)) (PreH2 : (points_in_bound pts_out_2 )) (PreH3 : (leftmost (point_mk (gx) (gy)) pts_out_2 )) (PreH4 : (point_permutation pts_out pts_out_2 )) (PreH5 : (point_same_outside_range pts_out pts_out_2 (retval + 1 ) right )) (PreH6 : (point_sorted_range (point_mk (gx) (gy)) pts_out_2 (retval + 1 ) right )) (PreH7 : (retval < right)) (PreH8 : (retval <= left)) (PreH9 : (left <= retval)) (PreH10 : (retval <= right)) (PreH11 : (((@Zlength Point) (pts_out)) = n)) (PreH12 : (points_in_bound pts_out )) (PreH13 : (leftmost (point_mk (gx) (gy)) pts_out )) (PreH14 : (point_permutation pts_l pts_out )) (PreH15 : (point_same_outside_range pts_l pts_out left right )) (PreH16 : (point_polar_partitioned_at (point_mk (gx) (gy)) pts_out left right retval )) (PreH17 : (left < right)) (PreH18 : (0 <= n)) (PreH19 : (n <= 50000)) (PreH20 : (0 <= left)) (PreH21 : ((-1) <= right)) (PreH22 : (right < n)) (PreH23 : (((@Zlength Point) (pts_l)) = n)) (PreH24 : (points_in_bound pts_l )) (PreH25 : (point_in_bound (point_mk (gx) (gy)) )) (PreH26 : (leftmost (point_mk (gx) (gy)) pts_l )),
  (point_sorted_range (point_mk (gx) (gy)) pts_out_2 left right )
.

Definition quicksort_polar_points_return_wit_2_split_goal_2 :=
forall (pts_l: (@list Point)) (n: Z) (left: Z) (right: Z) (gx: Z) (gy: Z) (retval: Z) (pts_out: (@list Point)) (pts_out_2: (@list Point))  (PreH1 : (((@Zlength Point) (pts_out_2)) = n)) (PreH2 : (points_in_bound pts_out_2 )) (PreH3 : (leftmost (point_mk (gx) (gy)) pts_out_2 )) (PreH4 : (point_permutation pts_out pts_out_2 )) (PreH5 : (point_same_outside_range pts_out pts_out_2 (retval + 1 ) right )) (PreH6 : (point_sorted_range (point_mk (gx) (gy)) pts_out_2 (retval + 1 ) right )) (PreH7 : (retval < right)) (PreH8 : (retval <= left)) (PreH9 : (left <= retval)) (PreH10 : (retval <= right)) (PreH11 : (((@Zlength Point) (pts_out)) = n)) (PreH12 : (points_in_bound pts_out )) (PreH13 : (leftmost (point_mk (gx) (gy)) pts_out )) (PreH14 : (point_permutation pts_l pts_out )) (PreH15 : (point_same_outside_range pts_l pts_out left right )) (PreH16 : (point_polar_partitioned_at (point_mk (gx) (gy)) pts_out left right retval )) (PreH17 : (left < right)) (PreH18 : (0 <= n)) (PreH19 : (n <= 50000)) (PreH20 : (0 <= left)) (PreH21 : ((-1) <= right)) (PreH22 : (right < n)) (PreH23 : (((@Zlength Point) (pts_l)) = n)) (PreH24 : (points_in_bound pts_l )) (PreH25 : (point_in_bound (point_mk (gx) (gy)) )) (PreH26 : (leftmost (point_mk (gx) (gy)) pts_l )),
  (point_same_outside_range pts_l pts_out_2 left right )
.

Definition quicksort_polar_points_return_wit_2_split_goal_3 :=
forall (pts_l: (@list Point)) (n: Z) (left: Z) (right: Z) (gx: Z) (gy: Z) (retval: Z) (pts_out: (@list Point)) (pts_out_2: (@list Point))  (PreH1 : (((@Zlength Point) (pts_out_2)) = n)) (PreH2 : (points_in_bound pts_out_2 )) (PreH3 : (leftmost (point_mk (gx) (gy)) pts_out_2 )) (PreH4 : (point_permutation pts_out pts_out_2 )) (PreH5 : (point_same_outside_range pts_out pts_out_2 (retval + 1 ) right )) (PreH6 : (point_sorted_range (point_mk (gx) (gy)) pts_out_2 (retval + 1 ) right )) (PreH7 : (retval < right)) (PreH8 : (retval <= left)) (PreH9 : (left <= retval)) (PreH10 : (retval <= right)) (PreH11 : (((@Zlength Point) (pts_out)) = n)) (PreH12 : (points_in_bound pts_out )) (PreH13 : (leftmost (point_mk (gx) (gy)) pts_out )) (PreH14 : (point_permutation pts_l pts_out )) (PreH15 : (point_same_outside_range pts_l pts_out left right )) (PreH16 : (point_polar_partitioned_at (point_mk (gx) (gy)) pts_out left right retval )) (PreH17 : (left < right)) (PreH18 : (0 <= n)) (PreH19 : (n <= 50000)) (PreH20 : (0 <= left)) (PreH21 : ((-1) <= right)) (PreH22 : (right < n)) (PreH23 : (((@Zlength Point) (pts_l)) = n)) (PreH24 : (points_in_bound pts_l )) (PreH25 : (point_in_bound (point_mk (gx) (gy)) )) (PreH26 : (leftmost (point_mk (gx) (gy)) pts_l )),
  (point_permutation pts_l pts_out_2 )
.

Definition quicksort_polar_points_return_wit_3 :=
(
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (left: Z) (right: Z) (gx: Z) (gy: Z) (retval: Z) (pts_out: (@list Point)) (pts_out_2: (@list Point))  (PreH1 : (retval >= right)) (PreH2 : (((@Zlength Point) (pts_out_2)) = n)) (PreH3 : (points_in_bound pts_out_2 )) (PreH4 : (leftmost (point_mk (gx) (gy)) pts_out_2 )) (PreH5 : (point_permutation pts_out pts_out_2 )) (PreH6 : (point_same_outside_range pts_out pts_out_2 left (retval - 1 ) )) (PreH7 : (point_sorted_range (point_mk (gx) (gy)) pts_out_2 left (retval - 1 ) )) (PreH8 : (retval > left)) (PreH9 : (left <= retval)) (PreH10 : (retval <= right)) (PreH11 : (((@Zlength Point) (pts_out)) = n)) (PreH12 : (points_in_bound pts_out )) (PreH13 : (leftmost (point_mk (gx) (gy)) pts_out )) (PreH14 : (point_permutation pts_l pts_out )) (PreH15 : (point_same_outside_range pts_l pts_out left right )) (PreH16 : (point_polar_partitioned_at (point_mk (gx) (gy)) pts_out left right retval )) (PreH17 : (left < right)) (PreH18 : (0 <= n)) (PreH19 : (n <= 50000)) (PreH20 : (0 <= left)) (PreH21 : ((-1) <= right)) (PreH22 : (right < n)) (PreH23 : (((@Zlength Point) (pts_l)) = n)) (PreH24 : (points_in_bound pts_l )) (PreH25 : (point_in_bound (point_mk (gx) (gy)) )) (PreH26 : (leftmost (point_mk (gx) (gy)) pts_l )),
  (PointArray.full pts n pts_out_2 )
|--
  EX (pts_out_3: (@list Point)) ,
  “ (((@Zlength Point) (pts_out_3)) = n) ”
  &&  “ (points_in_bound pts_out_3 ) ”
  &&  “ (leftmost (point_mk (gx) (gy)) pts_out_3 ) ”
  &&  “ (point_permutation pts_l pts_out_3 ) ”
  &&  “ (point_same_outside_range pts_l pts_out_3 left right ) ”
  &&  “ (point_sorted_range (point_mk (gx) (gy)) pts_out_3 left right ) ”
  &&  (PointArray.full pts n pts_out_3 )
) \/
(
forall (pts_l: (@list Point)) (n: Z) (left: Z) (right: Z) (gx: Z) (gy: Z) (retval: Z) (pts_out: (@list Point)) (pts_out_2: (@list Point))  (PreH1 : (retval >= right)) (PreH2 : (((@Zlength Point) (pts_out_2)) = n)) (PreH3 : (points_in_bound pts_out_2 )) (PreH4 : (leftmost (point_mk (gx) (gy)) pts_out_2 )) (PreH5 : (point_permutation pts_out pts_out_2 )) (PreH6 : (point_same_outside_range pts_out pts_out_2 left (retval - 1 ) )) (PreH7 : (point_sorted_range (point_mk (gx) (gy)) pts_out_2 left (retval - 1 ) )) (PreH8 : (retval > left)) (PreH9 : (left <= retval)) (PreH10 : (retval <= right)) (PreH11 : (((@Zlength Point) (pts_out)) = n)) (PreH12 : (points_in_bound pts_out )) (PreH13 : (leftmost (point_mk (gx) (gy)) pts_out )) (PreH14 : (point_permutation pts_l pts_out )) (PreH15 : (point_same_outside_range pts_l pts_out left right )) (PreH16 : (point_polar_partitioned_at (point_mk (gx) (gy)) pts_out left right retval )) (PreH17 : (left < right)) (PreH18 : (0 <= n)) (PreH19 : (n <= 50000)) (PreH20 : (0 <= left)) (PreH21 : ((-1) <= right)) (PreH22 : (right < n)) (PreH23 : (((@Zlength Point) (pts_l)) = n)) (PreH24 : (points_in_bound pts_l )) (PreH25 : (point_in_bound (point_mk (gx) (gy)) )) (PreH26 : (leftmost (point_mk (gx) (gy)) pts_l )),
  TT && emp 
|--
  “ (point_sorted_range (point_mk (gx) (gy)) pts_out_2 left right ) ”
  &&  “ (point_same_outside_range pts_l pts_out_2 left right ) ”
  &&  “ (point_permutation pts_l pts_out_2 ) ”
  &&  emp
).

Definition quicksort_polar_points_return_wit_3_split_goal_1 :=
forall (pts_l: (@list Point)) (n: Z) (left: Z) (right: Z) (gx: Z) (gy: Z) (retval: Z) (pts_out: (@list Point)) (pts_out_2: (@list Point))  (PreH1 : (retval >= right)) (PreH2 : (((@Zlength Point) (pts_out_2)) = n)) (PreH3 : (points_in_bound pts_out_2 )) (PreH4 : (leftmost (point_mk (gx) (gy)) pts_out_2 )) (PreH5 : (point_permutation pts_out pts_out_2 )) (PreH6 : (point_same_outside_range pts_out pts_out_2 left (retval - 1 ) )) (PreH7 : (point_sorted_range (point_mk (gx) (gy)) pts_out_2 left (retval - 1 ) )) (PreH8 : (retval > left)) (PreH9 : (left <= retval)) (PreH10 : (retval <= right)) (PreH11 : (((@Zlength Point) (pts_out)) = n)) (PreH12 : (points_in_bound pts_out )) (PreH13 : (leftmost (point_mk (gx) (gy)) pts_out )) (PreH14 : (point_permutation pts_l pts_out )) (PreH15 : (point_same_outside_range pts_l pts_out left right )) (PreH16 : (point_polar_partitioned_at (point_mk (gx) (gy)) pts_out left right retval )) (PreH17 : (left < right)) (PreH18 : (0 <= n)) (PreH19 : (n <= 50000)) (PreH20 : (0 <= left)) (PreH21 : ((-1) <= right)) (PreH22 : (right < n)) (PreH23 : (((@Zlength Point) (pts_l)) = n)) (PreH24 : (points_in_bound pts_l )) (PreH25 : (point_in_bound (point_mk (gx) (gy)) )) (PreH26 : (leftmost (point_mk (gx) (gy)) pts_l )),
  (point_sorted_range (point_mk (gx) (gy)) pts_out_2 left right )
.

Definition quicksort_polar_points_return_wit_3_split_goal_2 :=
forall (pts_l: (@list Point)) (n: Z) (left: Z) (right: Z) (gx: Z) (gy: Z) (retval: Z) (pts_out: (@list Point)) (pts_out_2: (@list Point))  (PreH1 : (retval >= right)) (PreH2 : (((@Zlength Point) (pts_out_2)) = n)) (PreH3 : (points_in_bound pts_out_2 )) (PreH4 : (leftmost (point_mk (gx) (gy)) pts_out_2 )) (PreH5 : (point_permutation pts_out pts_out_2 )) (PreH6 : (point_same_outside_range pts_out pts_out_2 left (retval - 1 ) )) (PreH7 : (point_sorted_range (point_mk (gx) (gy)) pts_out_2 left (retval - 1 ) )) (PreH8 : (retval > left)) (PreH9 : (left <= retval)) (PreH10 : (retval <= right)) (PreH11 : (((@Zlength Point) (pts_out)) = n)) (PreH12 : (points_in_bound pts_out )) (PreH13 : (leftmost (point_mk (gx) (gy)) pts_out )) (PreH14 : (point_permutation pts_l pts_out )) (PreH15 : (point_same_outside_range pts_l pts_out left right )) (PreH16 : (point_polar_partitioned_at (point_mk (gx) (gy)) pts_out left right retval )) (PreH17 : (left < right)) (PreH18 : (0 <= n)) (PreH19 : (n <= 50000)) (PreH20 : (0 <= left)) (PreH21 : ((-1) <= right)) (PreH22 : (right < n)) (PreH23 : (((@Zlength Point) (pts_l)) = n)) (PreH24 : (points_in_bound pts_l )) (PreH25 : (point_in_bound (point_mk (gx) (gy)) )) (PreH26 : (leftmost (point_mk (gx) (gy)) pts_l )),
  (point_same_outside_range pts_l pts_out_2 left right )
.

Definition quicksort_polar_points_return_wit_3_split_goal_3 :=
forall (pts_l: (@list Point)) (n: Z) (left: Z) (right: Z) (gx: Z) (gy: Z) (retval: Z) (pts_out: (@list Point)) (pts_out_2: (@list Point))  (PreH1 : (retval >= right)) (PreH2 : (((@Zlength Point) (pts_out_2)) = n)) (PreH3 : (points_in_bound pts_out_2 )) (PreH4 : (leftmost (point_mk (gx) (gy)) pts_out_2 )) (PreH5 : (point_permutation pts_out pts_out_2 )) (PreH6 : (point_same_outside_range pts_out pts_out_2 left (retval - 1 ) )) (PreH7 : (point_sorted_range (point_mk (gx) (gy)) pts_out_2 left (retval - 1 ) )) (PreH8 : (retval > left)) (PreH9 : (left <= retval)) (PreH10 : (retval <= right)) (PreH11 : (((@Zlength Point) (pts_out)) = n)) (PreH12 : (points_in_bound pts_out )) (PreH13 : (leftmost (point_mk (gx) (gy)) pts_out )) (PreH14 : (point_permutation pts_l pts_out )) (PreH15 : (point_same_outside_range pts_l pts_out left right )) (PreH16 : (point_polar_partitioned_at (point_mk (gx) (gy)) pts_out left right retval )) (PreH17 : (left < right)) (PreH18 : (0 <= n)) (PreH19 : (n <= 50000)) (PreH20 : (0 <= left)) (PreH21 : ((-1) <= right)) (PreH22 : (right < n)) (PreH23 : (((@Zlength Point) (pts_l)) = n)) (PreH24 : (points_in_bound pts_l )) (PreH25 : (point_in_bound (point_mk (gx) (gy)) )) (PreH26 : (leftmost (point_mk (gx) (gy)) pts_l )),
  (point_permutation pts_l pts_out_2 )
.

Definition quicksort_polar_points_return_wit_4 :=
(
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (left: Z) (right: Z) (gx: Z) (gy: Z)  (PreH1 : (left >= right)) (PreH2 : (0 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= left)) (PreH5 : ((-1) <= right)) (PreH6 : (right < n)) (PreH7 : (((@Zlength Point) (pts_l)) = n)) (PreH8 : (points_in_bound pts_l )) (PreH9 : (point_in_bound (point_mk (gx) (gy)) )) (PreH10 : (leftmost (point_mk (gx) (gy)) pts_l )),
  (PointArray.full pts n pts_l )
|--
  EX (pts_out: (@list Point)) ,
  “ (((@Zlength Point) (pts_out)) = n) ”
  &&  “ (points_in_bound pts_out ) ”
  &&  “ (leftmost (point_mk (gx) (gy)) pts_out ) ”
  &&  “ (point_permutation pts_l pts_out ) ”
  &&  “ (point_same_outside_range pts_l pts_out left right ) ”
  &&  “ (point_sorted_range (point_mk (gx) (gy)) pts_out left right ) ”
  &&  (PointArray.full pts n pts_out )
) \/
(
forall (pts_l: (@list Point)) (n: Z) (left: Z) (right: Z) (gx: Z) (gy: Z)  (PreH1 : (left >= right)) (PreH2 : (0 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= left)) (PreH5 : ((-1) <= right)) (PreH6 : (right < n)) (PreH7 : (((@Zlength Point) (pts_l)) = n)) (PreH8 : (points_in_bound pts_l )) (PreH9 : (point_in_bound (point_mk (gx) (gy)) )) (PreH10 : (leftmost (point_mk (gx) (gy)) pts_l )),
  TT && emp 
|--
  “ (point_sorted_range (point_mk (gx) (gy)) pts_l left right ) ”
  &&  “ (point_same_outside_range pts_l pts_l left right ) ”
  &&  “ (point_permutation pts_l pts_l ) ”
  &&  emp
).

Definition quicksort_polar_points_return_wit_4_split_goal_1 :=
forall (pts_l: (@list Point)) (n: Z) (left: Z) (right: Z) (gx: Z) (gy: Z)  (PreH1 : (left >= right)) (PreH2 : (0 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= left)) (PreH5 : ((-1) <= right)) (PreH6 : (right < n)) (PreH7 : (((@Zlength Point) (pts_l)) = n)) (PreH8 : (points_in_bound pts_l )) (PreH9 : (point_in_bound (point_mk (gx) (gy)) )) (PreH10 : (leftmost (point_mk (gx) (gy)) pts_l )),
  (point_sorted_range (point_mk (gx) (gy)) pts_l left right )
.

Definition quicksort_polar_points_return_wit_4_split_goal_2 :=
forall (pts_l: (@list Point)) (n: Z) (left: Z) (right: Z) (gx: Z) (gy: Z)  (PreH1 : (left >= right)) (PreH2 : (0 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= left)) (PreH5 : ((-1) <= right)) (PreH6 : (right < n)) (PreH7 : (((@Zlength Point) (pts_l)) = n)) (PreH8 : (points_in_bound pts_l )) (PreH9 : (point_in_bound (point_mk (gx) (gy)) )) (PreH10 : (leftmost (point_mk (gx) (gy)) pts_l )),
  (point_same_outside_range pts_l pts_l left right )
.

Definition quicksort_polar_points_return_wit_4_split_goal_3 :=
forall (pts_l: (@list Point)) (n: Z) (left: Z) (right: Z) (gx: Z) (gy: Z)  (PreH1 : (left >= right)) (PreH2 : (0 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= left)) (PreH5 : ((-1) <= right)) (PreH6 : (right < n)) (PreH7 : (((@Zlength Point) (pts_l)) = n)) (PreH8 : (points_in_bound pts_l )) (PreH9 : (point_in_bound (point_mk (gx) (gy)) )) (PreH10 : (leftmost (point_mk (gx) (gy)) pts_l )),
  (point_permutation pts_l pts_l )
.

Definition quicksort_polar_points_partial_solve_wit_1 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (left: Z) (right: Z) (gx: Z) (gy: Z)  (PreH1 : (left < right)) (PreH2 : (0 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= left)) (PreH5 : ((-1) <= right)) (PreH6 : (right < n)) (PreH7 : (((@Zlength Point) (pts_l)) = n)) (PreH8 : (points_in_bound pts_l )) (PreH9 : (point_in_bound (point_mk (gx) (gy)) )) (PreH10 : (leftmost (point_mk (gx) (gy)) pts_l )),
  (PointArray.full pts n pts_l )
|--
  “ (0 <= left) ”
  &&  “ (left <= right) ”
  &&  “ (right < n) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (((@Zlength Point) (pts_l)) = n) ”
  &&  “ (points_in_bound pts_l ) ”
  &&  “ (point_in_bound (point_mk (gx) (gy)) ) ”
  &&  “ (leftmost (point_mk (gx) (gy)) pts_l ) ”
  &&  “ (left < right) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= left) ”
  &&  “ ((-1) <= right) ”
  &&  “ (right < n) ”
  &&  “ (((@Zlength Point) (pts_l)) = n) ”
  &&  “ (points_in_bound pts_l ) ”
  &&  “ (point_in_bound (point_mk (gx) (gy)) ) ”
  &&  “ (leftmost (point_mk (gx) (gy)) pts_l ) ”
  &&  (PointArray.full pts n pts_l )
.

Definition quicksort_polar_points_partial_solve_wit_2 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (left: Z) (right: Z) (gx: Z) (gy: Z) (retval: Z) (pts_out: (@list Point))  (PreH1 : (retval > left)) (PreH2 : (left <= retval)) (PreH3 : (retval <= right)) (PreH4 : (((@Zlength Point) (pts_out)) = n)) (PreH5 : (points_in_bound pts_out )) (PreH6 : (leftmost (point_mk (gx) (gy)) pts_out )) (PreH7 : (point_permutation pts_l pts_out )) (PreH8 : (point_same_outside_range pts_l pts_out left right )) (PreH9 : (point_polar_partitioned_at (point_mk (gx) (gy)) pts_out left right retval )) (PreH10 : (left < right)) (PreH11 : (0 <= n)) (PreH12 : (n <= 50000)) (PreH13 : (0 <= left)) (PreH14 : ((-1) <= right)) (PreH15 : (right < n)) (PreH16 : (((@Zlength Point) (pts_l)) = n)) (PreH17 : (points_in_bound pts_l )) (PreH18 : (point_in_bound (point_mk (gx) (gy)) )) (PreH19 : (leftmost (point_mk (gx) (gy)) pts_l )),
  (PointArray.full pts n pts_out )
|--
  “ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= left) ”
  &&  “ ((-1) <= (retval - 1 )) ”
  &&  “ ((retval - 1 ) < n) ”
  &&  “ (((@Zlength Point) (pts_out)) = n) ”
  &&  “ (points_in_bound pts_out ) ”
  &&  “ (point_in_bound (point_mk (gx) (gy)) ) ”
  &&  “ (leftmost (point_mk (gx) (gy)) pts_out ) ”
  &&  “ (retval > left) ”
  &&  “ (left <= retval) ”
  &&  “ (retval <= right) ”
  &&  “ (((@Zlength Point) (pts_out)) = n) ”
  &&  “ (points_in_bound pts_out ) ”
  &&  “ (leftmost (point_mk (gx) (gy)) pts_out ) ”
  &&  “ (point_permutation pts_l pts_out ) ”
  &&  “ (point_same_outside_range pts_l pts_out left right ) ”
  &&  “ (point_polar_partitioned_at (point_mk (gx) (gy)) pts_out left right retval ) ”
  &&  “ (left < right) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= left) ”
  &&  “ ((-1) <= right) ”
  &&  “ (right < n) ”
  &&  “ (((@Zlength Point) (pts_l)) = n) ”
  &&  “ (points_in_bound pts_l ) ”
  &&  “ (point_in_bound (point_mk (gx) (gy)) ) ”
  &&  “ (leftmost (point_mk (gx) (gy)) pts_l ) ”
  &&  (PointArray.full pts n pts_out )
.

Definition quicksort_polar_points_partial_solve_wit_3 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (left: Z) (right: Z) (gx: Z) (gy: Z) (retval: Z) (pts_out: (@list Point)) (pts_out_2: (@list Point))  (PreH1 : (retval < right)) (PreH2 : (((@Zlength Point) (pts_out_2)) = n)) (PreH3 : (points_in_bound pts_out_2 )) (PreH4 : (leftmost (point_mk (gx) (gy)) pts_out_2 )) (PreH5 : (point_permutation pts_out pts_out_2 )) (PreH6 : (point_same_outside_range pts_out pts_out_2 left (retval - 1 ) )) (PreH7 : (point_sorted_range (point_mk (gx) (gy)) pts_out_2 left (retval - 1 ) )) (PreH8 : (retval > left)) (PreH9 : (left <= retval)) (PreH10 : (retval <= right)) (PreH11 : (((@Zlength Point) (pts_out)) = n)) (PreH12 : (points_in_bound pts_out )) (PreH13 : (leftmost (point_mk (gx) (gy)) pts_out )) (PreH14 : (point_permutation pts_l pts_out )) (PreH15 : (point_same_outside_range pts_l pts_out left right )) (PreH16 : (point_polar_partitioned_at (point_mk (gx) (gy)) pts_out left right retval )) (PreH17 : (left < right)) (PreH18 : (0 <= n)) (PreH19 : (n <= 50000)) (PreH20 : (0 <= left)) (PreH21 : ((-1) <= right)) (PreH22 : (right < n)) (PreH23 : (((@Zlength Point) (pts_l)) = n)) (PreH24 : (points_in_bound pts_l )) (PreH25 : (point_in_bound (point_mk (gx) (gy)) )) (PreH26 : (leftmost (point_mk (gx) (gy)) pts_l )),
  (PointArray.full pts n pts_out_2 )
|--
  “ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= (retval + 1 )) ”
  &&  “ ((-1) <= right) ”
  &&  “ (right < n) ”
  &&  “ (((@Zlength Point) (pts_out_2)) = n) ”
  &&  “ (points_in_bound pts_out_2 ) ”
  &&  “ (point_in_bound (point_mk (gx) (gy)) ) ”
  &&  “ (leftmost (point_mk (gx) (gy)) pts_out_2 ) ”
  &&  “ (retval < right) ”
  &&  “ (((@Zlength Point) (pts_out_2)) = n) ”
  &&  “ (points_in_bound pts_out_2 ) ”
  &&  “ (leftmost (point_mk (gx) (gy)) pts_out_2 ) ”
  &&  “ (point_permutation pts_out pts_out_2 ) ”
  &&  “ (point_same_outside_range pts_out pts_out_2 left (retval - 1 ) ) ”
  &&  “ (point_sorted_range (point_mk (gx) (gy)) pts_out_2 left (retval - 1 ) ) ”
  &&  “ (retval > left) ”
  &&  “ (left <= retval) ”
  &&  “ (retval <= right) ”
  &&  “ (((@Zlength Point) (pts_out)) = n) ”
  &&  “ (points_in_bound pts_out ) ”
  &&  “ (leftmost (point_mk (gx) (gy)) pts_out ) ”
  &&  “ (point_permutation pts_l pts_out ) ”
  &&  “ (point_same_outside_range pts_l pts_out left right ) ”
  &&  “ (point_polar_partitioned_at (point_mk (gx) (gy)) pts_out left right retval ) ”
  &&  “ (left < right) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= left) ”
  &&  “ ((-1) <= right) ”
  &&  “ (right < n) ”
  &&  “ (((@Zlength Point) (pts_l)) = n) ”
  &&  “ (points_in_bound pts_l ) ”
  &&  “ (point_in_bound (point_mk (gx) (gy)) ) ”
  &&  “ (leftmost (point_mk (gx) (gy)) pts_l ) ”
  &&  (PointArray.full pts n pts_out_2 )
.

Definition quicksort_polar_points_partial_solve_wit_4 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (left: Z) (right: Z) (gx: Z) (gy: Z) (retval: Z) (pts_out: (@list Point))  (PreH1 : (retval < right)) (PreH2 : (retval <= left)) (PreH3 : (left <= retval)) (PreH4 : (retval <= right)) (PreH5 : (((@Zlength Point) (pts_out)) = n)) (PreH6 : (points_in_bound pts_out )) (PreH7 : (leftmost (point_mk (gx) (gy)) pts_out )) (PreH8 : (point_permutation pts_l pts_out )) (PreH9 : (point_same_outside_range pts_l pts_out left right )) (PreH10 : (point_polar_partitioned_at (point_mk (gx) (gy)) pts_out left right retval )) (PreH11 : (left < right)) (PreH12 : (0 <= n)) (PreH13 : (n <= 50000)) (PreH14 : (0 <= left)) (PreH15 : ((-1) <= right)) (PreH16 : (right < n)) (PreH17 : (((@Zlength Point) (pts_l)) = n)) (PreH18 : (points_in_bound pts_l )) (PreH19 : (point_in_bound (point_mk (gx) (gy)) )) (PreH20 : (leftmost (point_mk (gx) (gy)) pts_l )),
  (PointArray.full pts n pts_out )
|--
  “ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= (retval + 1 )) ”
  &&  “ ((-1) <= right) ”
  &&  “ (right < n) ”
  &&  “ (((@Zlength Point) (pts_out)) = n) ”
  &&  “ (points_in_bound pts_out ) ”
  &&  “ (point_in_bound (point_mk (gx) (gy)) ) ”
  &&  “ (leftmost (point_mk (gx) (gy)) pts_out ) ”
  &&  “ (retval < right) ”
  &&  “ (retval <= left) ”
  &&  “ (left <= retval) ”
  &&  “ (retval <= right) ”
  &&  “ (((@Zlength Point) (pts_out)) = n) ”
  &&  “ (points_in_bound pts_out ) ”
  &&  “ (leftmost (point_mk (gx) (gy)) pts_out ) ”
  &&  “ (point_permutation pts_l pts_out ) ”
  &&  “ (point_same_outside_range pts_l pts_out left right ) ”
  &&  “ (point_polar_partitioned_at (point_mk (gx) (gy)) pts_out left right retval ) ”
  &&  “ (left < right) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= left) ”
  &&  “ ((-1) <= right) ”
  &&  “ (right < n) ”
  &&  “ (((@Zlength Point) (pts_l)) = n) ”
  &&  “ (points_in_bound pts_l ) ”
  &&  “ (point_in_bound (point_mk (gx) (gy)) ) ”
  &&  “ (leftmost (point_mk (gx) (gy)) pts_l ) ”
  &&  (PointArray.full pts n pts_out )
.

(*----- Function graham_scan -----*)

Definition graham_scan_safety_wit_1 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (hull: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 50000)) (PreH3 : (((@Zlength Point) (pts_l)) = n)) (PreH4 : (points_in_bound pts_l )),
  ((( &( "pivot_idx" ) )) # Int  |->_)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  (PointArray.full pts n pts_l )
  **  (PointArray.undef_full hull n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition graham_scan_safety_wit_2 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (hull: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 50000)) (PreH3 : (((@Zlength Point) (pts_l)) = n)) (PreH4 : (points_in_bound pts_l )),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "pivot_idx" ) )) # Int  |-> 0)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  (PointArray.full pts n pts_l )
  **  (PointArray.undef_full hull n )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition graham_scan_safety_wit_3 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (hull: Z) (i: Z) (pivot_idx: Z) (retval: Z)  `(Inhabited Point) (PreH1 : (retval = (point_cmp_leftdown ((point_mk ((point_x ((Znth i pts_l inhabitant)))) ((point_y ((Znth i pts_l inhabitant)))))) ((point_mk ((point_x ((Znth pivot_idx pts_l inhabitant)))) ((point_y ((Znth pivot_idx pts_l inhabitant))))))))) (PreH2 : (i < n)) (PreH3 : (2 <= n)) (PreH4 : (0 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= pivot_idx)) (PreH9 : (pivot_idx < i)) (PreH10 : (point_leftmost_prefix pts_l pivot_idx i )) (PreH11 : (((@Zlength Point) (pts_l)) = n)) (PreH12 : (points_in_bound pts_l )),
  (PointArray.full pts n pts_l )
  **  ((( &( "b_y" ) )) # Int  |-> (point_y ((Znth pivot_idx pts_l inhabitant))))
  **  ((( &( "bx" ) )) # Int  |-> (point_x ((Znth pivot_idx pts_l inhabitant))))
  **  ((( &( "ay" ) )) # Int  |-> (point_y ((Znth i pts_l inhabitant))))
  **  ((( &( "ax" ) )) # Int  |-> (point_x ((Znth i pts_l inhabitant))))
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "pivot_idx" ) )) # Int  |-> pivot_idx)
  **  (PointArray.undef_full hull n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition graham_scan_safety_wit_4 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (hull: Z) (i: Z) (pivot_idx: Z) (retval: Z)  `(Inhabited Point) (PreH1 : (retval < 0)) (PreH2 : (retval = (point_cmp_leftdown ((point_mk ((point_x ((Znth i pts_l inhabitant)))) ((point_y ((Znth i pts_l inhabitant)))))) ((point_mk ((point_x ((Znth pivot_idx pts_l inhabitant)))) ((point_y ((Znth pivot_idx pts_l inhabitant))))))))) (PreH3 : (i < n)) (PreH4 : (2 <= n)) (PreH5 : (0 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= pivot_idx)) (PreH10 : (pivot_idx < i)) (PreH11 : (point_leftmost_prefix pts_l pivot_idx i )) (PreH12 : (((@Zlength Point) (pts_l)) = n)) (PreH13 : (points_in_bound pts_l )),
  (PointArray.full pts n pts_l )
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "pivot_idx" ) )) # Int  |-> i)
  **  (PointArray.undef_full hull n )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition graham_scan_safety_wit_5 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (hull: Z) (i: Z) (pivot_idx: Z) (retval: Z)  `(Inhabited Point) (PreH1 : (retval < 0)) (PreH2 : (retval = (point_cmp_leftdown ((point_mk ((point_x ((Znth i pts_l inhabitant)))) ((point_y ((Znth i pts_l inhabitant)))))) ((point_mk ((point_x ((Znth pivot_idx pts_l inhabitant)))) ((point_y ((Znth pivot_idx pts_l inhabitant))))))))) (PreH3 : (i < n)) (PreH4 : (2 <= n)) (PreH5 : (0 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= pivot_idx)) (PreH10 : (pivot_idx < i)) (PreH11 : (point_leftmost_prefix pts_l pivot_idx i )) (PreH12 : (((@Zlength Point) (pts_l)) = n)) (PreH13 : (points_in_bound pts_l )),
  (PointArray.full pts n pts_l )
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "pivot_idx" ) )) # Int  |-> i)
  **  (PointArray.undef_full hull n )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition graham_scan_safety_wit_6 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (hull: Z) (i: Z) (pivot_idx: Z) (retval: Z)  `(Inhabited Point) (PreH1 : (retval >= 0)) (PreH2 : (retval = (point_cmp_leftdown ((point_mk ((point_x ((Znth i pts_l inhabitant)))) ((point_y ((Znth i pts_l inhabitant)))))) ((point_mk ((point_x ((Znth pivot_idx pts_l inhabitant)))) ((point_y ((Znth pivot_idx pts_l inhabitant))))))))) (PreH3 : (i < n)) (PreH4 : (2 <= n)) (PreH5 : (0 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= pivot_idx)) (PreH10 : (pivot_idx < i)) (PreH11 : (point_leftmost_prefix pts_l pivot_idx i )) (PreH12 : (((@Zlength Point) (pts_l)) = n)) (PreH13 : (points_in_bound pts_l )),
  (PointArray.full pts n pts_l )
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "pivot_idx" ) )) # Int  |-> pivot_idx)
  **  (PointArray.undef_full hull n )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition graham_scan_safety_wit_7 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (hull: Z) (i: Z) (pivot_idx: Z) (retval: Z)  `(Inhabited Point) (PreH1 : (retval >= 0)) (PreH2 : (retval = (point_cmp_leftdown ((point_mk ((point_x ((Znth i pts_l inhabitant)))) ((point_y ((Znth i pts_l inhabitant)))))) ((point_mk ((point_x ((Znth pivot_idx pts_l inhabitant)))) ((point_y ((Znth pivot_idx pts_l inhabitant))))))))) (PreH3 : (i < n)) (PreH4 : (2 <= n)) (PreH5 : (0 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= pivot_idx)) (PreH10 : (pivot_idx < i)) (PreH11 : (point_leftmost_prefix pts_l pivot_idx i )) (PreH12 : (((@Zlength Point) (pts_l)) = n)) (PreH13 : (points_in_bound pts_l )),
  (PointArray.full pts n pts_l )
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "pivot_idx" ) )) # Int  |-> pivot_idx)
  **  (PointArray.undef_full hull n )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition graham_scan_safety_wit_8 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (hull: Z) (i: Z) (pivot_idx: Z)  (PreH1 : (i >= n)) (PreH2 : (2 <= n)) (PreH3 : (0 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (0 <= pivot_idx)) (PreH8 : (pivot_idx < i)) (PreH9 : (point_leftmost_prefix pts_l pivot_idx i )) (PreH10 : (((@Zlength Point) (pts_l)) = n)) (PreH11 : (points_in_bound pts_l )),
  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pivot_idx" ) )) # Int  |-> pivot_idx)
  **  (PointArray.full pts n pts_l )
  **  (PointArray.undef_full hull n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition graham_scan_safety_wit_9 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (hull: Z) (i: Z) (pivot_idx: Z)  (PreH1 : (pivot_idx <> 0)) (PreH2 : (i >= n)) (PreH3 : (2 <= n)) (PreH4 : (0 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= pivot_idx)) (PreH9 : (pivot_idx < i)) (PreH10 : (point_leftmost_prefix pts_l pivot_idx i )) (PreH11 : (((@Zlength Point) (pts_l)) = n)) (PreH12 : (points_in_bound pts_l )),
  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pivot_idx" ) )) # Int  |-> pivot_idx)
  **  (PointArray.full pts n pts_l )
  **  (PointArray.undef_full hull n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition graham_scan_safety_wit_10 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (hull: Z) (i: Z) (pivot_idx: Z)  (PreH1 : (((@Zlength Point) (pts_l)) = n)) (PreH2 : (pivot_idx <> 0)) (PreH3 : (i >= n)) (PreH4 : (2 <= n)) (PreH5 : (0 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= pivot_idx)) (PreH10 : (pivot_idx < i)) (PreH11 : (point_leftmost_prefix pts_l pivot_idx i )) (PreH12 : (((@Zlength Point) (pts_l)) = n)) (PreH13 : (points_in_bound pts_l )),
  ((( &( "gx" ) )) # Int  |->_)
  **  (PointArray.full pts n (point_swap (pts_l) (0) (pivot_idx)) )
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pivot_idx" ) )) # Int  |-> pivot_idx)
  **  (PointArray.undef_full hull n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition graham_scan_safety_wit_11 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (hull: Z) (i: Z) (pivot_idx: Z)  (PreH1 : (pivot_idx = 0)) (PreH2 : (i >= n)) (PreH3 : (2 <= n)) (PreH4 : (0 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= pivot_idx)) (PreH9 : (pivot_idx < i)) (PreH10 : (point_leftmost_prefix pts_l pivot_idx i )) (PreH11 : (((@Zlength Point) (pts_l)) = n)) (PreH12 : (points_in_bound pts_l )),
  ((( &( "gx" ) )) # Int  |->_)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pivot_idx" ) )) # Int  |-> pivot_idx)
  **  (PointArray.full pts n pts_l )
  **  (PointArray.undef_full hull n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition graham_scan_safety_wit_12 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (hull: Z) (i: Z) (pivot_idx: Z)  `(Inhabited Point) (PreH1 : (((@Zlength Point) (pts_l)) = n)) (PreH2 : (pivot_idx <> 0)) (PreH3 : (i >= n)) (PreH4 : (2 <= n)) (PreH5 : (0 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= pivot_idx)) (PreH10 : (pivot_idx < i)) (PreH11 : (point_leftmost_prefix pts_l pivot_idx i )) (PreH12 : (((@Zlength Point) (pts_l)) = n)) (PreH13 : (points_in_bound pts_l )),
  ((( &( "gy" ) )) # Int  |->_)
  **  (PointArray.full pts n (point_swap (pts_l) (0) (pivot_idx)) )
  **  ((( &( "gx" ) )) # Int  |-> (point_x ((Znth 0 (point_swap (pts_l) (0) (pivot_idx)) inhabitant))))
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pivot_idx" ) )) # Int  |-> pivot_idx)
  **  (PointArray.undef_full hull n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition graham_scan_safety_wit_13 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (hull: Z) (i: Z) (pivot_idx: Z)  `(Inhabited Point) (PreH1 : (pivot_idx = 0)) (PreH2 : (i >= n)) (PreH3 : (2 <= n)) (PreH4 : (0 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= pivot_idx)) (PreH9 : (pivot_idx < i)) (PreH10 : (point_leftmost_prefix pts_l pivot_idx i )) (PreH11 : (((@Zlength Point) (pts_l)) = n)) (PreH12 : (points_in_bound pts_l )),
  ((( &( "gy" ) )) # Int  |->_)
  **  (PointArray.full pts n pts_l )
  **  ((( &( "gx" ) )) # Int  |-> (point_x ((Znth 0 pts_l inhabitant))))
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pivot_idx" ) )) # Int  |-> pivot_idx)
  **  (PointArray.undef_full hull n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition graham_scan_safety_wit_14 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (hull: Z) (i: Z) (pivot_idx: Z)  `(Inhabited Point) (PreH1 : (((@Zlength Point) (pts_l)) = n)) (PreH2 : (pivot_idx <> 0)) (PreH3 : (i >= n)) (PreH4 : (2 <= n)) (PreH5 : (0 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= pivot_idx)) (PreH10 : (pivot_idx < i)) (PreH11 : (point_leftmost_prefix pts_l pivot_idx i )) (PreH12 : (((@Zlength Point) (pts_l)) = n)) (PreH13 : (points_in_bound pts_l )),
  (PointArray.full pts n (point_swap (pts_l) (0) (pivot_idx)) )
  **  ((( &( "gy" ) )) # Int  |-> (point_y ((Znth 0 (point_swap (pts_l) (0) (pivot_idx)) inhabitant))))
  **  ((( &( "gx" ) )) # Int  |-> (point_x ((Znth 0 (point_swap (pts_l) (0) (pivot_idx)) inhabitant))))
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pivot_idx" ) )) # Int  |-> pivot_idx)
  **  (PointArray.undef_full hull n )
|--
  “ ((n - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n - 1 )) ”
.

Definition graham_scan_safety_wit_15 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (hull: Z) (i: Z) (pivot_idx: Z)  `(Inhabited Point) (PreH1 : (((@Zlength Point) (pts_l)) = n)) (PreH2 : (pivot_idx <> 0)) (PreH3 : (i >= n)) (PreH4 : (2 <= n)) (PreH5 : (0 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= pivot_idx)) (PreH10 : (pivot_idx < i)) (PreH11 : (point_leftmost_prefix pts_l pivot_idx i )) (PreH12 : (((@Zlength Point) (pts_l)) = n)) (PreH13 : (points_in_bound pts_l )),
  (PointArray.full pts n (point_swap (pts_l) (0) (pivot_idx)) )
  **  ((( &( "gy" ) )) # Int  |-> (point_y ((Znth 0 (point_swap (pts_l) (0) (pivot_idx)) inhabitant))))
  **  ((( &( "gx" ) )) # Int  |-> (point_x ((Znth 0 (point_swap (pts_l) (0) (pivot_idx)) inhabitant))))
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pivot_idx" ) )) # Int  |-> pivot_idx)
  **  (PointArray.undef_full hull n )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition graham_scan_safety_wit_16 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (hull: Z) (i: Z) (pivot_idx: Z)  `(Inhabited Point) (PreH1 : (((@Zlength Point) (pts_l)) = n)) (PreH2 : (pivot_idx <> 0)) (PreH3 : (i >= n)) (PreH4 : (2 <= n)) (PreH5 : (0 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= pivot_idx)) (PreH10 : (pivot_idx < i)) (PreH11 : (point_leftmost_prefix pts_l pivot_idx i )) (PreH12 : (((@Zlength Point) (pts_l)) = n)) (PreH13 : (points_in_bound pts_l )),
  (PointArray.full pts n (point_swap (pts_l) (0) (pivot_idx)) )
  **  ((( &( "gy" ) )) # Int  |-> (point_y ((Znth 0 (point_swap (pts_l) (0) (pivot_idx)) inhabitant))))
  **  ((( &( "gx" ) )) # Int  |-> (point_x ((Znth 0 (point_swap (pts_l) (0) (pivot_idx)) inhabitant))))
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pivot_idx" ) )) # Int  |-> pivot_idx)
  **  (PointArray.undef_full hull n )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition graham_scan_safety_wit_17 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (hull: Z) (i: Z) (pivot_idx: Z)  `(Inhabited Point) (PreH1 : (pivot_idx = 0)) (PreH2 : (i >= n)) (PreH3 : (2 <= n)) (PreH4 : (0 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= pivot_idx)) (PreH9 : (pivot_idx < i)) (PreH10 : (point_leftmost_prefix pts_l pivot_idx i )) (PreH11 : (((@Zlength Point) (pts_l)) = n)) (PreH12 : (points_in_bound pts_l )),
  (PointArray.full pts n pts_l )
  **  ((( &( "gy" ) )) # Int  |-> (point_y ((Znth 0 pts_l inhabitant))))
  **  ((( &( "gx" ) )) # Int  |-> (point_x ((Znth 0 pts_l inhabitant))))
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pivot_idx" ) )) # Int  |-> pivot_idx)
  **  (PointArray.undef_full hull n )
|--
  “ ((n - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n - 1 )) ”
.

Definition graham_scan_safety_wit_18 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (hull: Z) (i: Z) (pivot_idx: Z)  `(Inhabited Point) (PreH1 : (pivot_idx = 0)) (PreH2 : (i >= n)) (PreH3 : (2 <= n)) (PreH4 : (0 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= pivot_idx)) (PreH9 : (pivot_idx < i)) (PreH10 : (point_leftmost_prefix pts_l pivot_idx i )) (PreH11 : (((@Zlength Point) (pts_l)) = n)) (PreH12 : (points_in_bound pts_l )),
  (PointArray.full pts n pts_l )
  **  ((( &( "gy" ) )) # Int  |-> (point_y ((Znth 0 pts_l inhabitant))))
  **  ((( &( "gx" ) )) # Int  |-> (point_x ((Znth 0 pts_l inhabitant))))
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pivot_idx" ) )) # Int  |-> pivot_idx)
  **  (PointArray.undef_full hull n )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition graham_scan_safety_wit_19 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (hull: Z) (i: Z) (pivot_idx: Z)  `(Inhabited Point) (PreH1 : (pivot_idx = 0)) (PreH2 : (i >= n)) (PreH3 : (2 <= n)) (PreH4 : (0 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= pivot_idx)) (PreH9 : (pivot_idx < i)) (PreH10 : (point_leftmost_prefix pts_l pivot_idx i )) (PreH11 : (((@Zlength Point) (pts_l)) = n)) (PreH12 : (points_in_bound pts_l )),
  (PointArray.full pts n pts_l )
  **  ((( &( "gy" ) )) # Int  |-> (point_y ((Znth 0 pts_l inhabitant))))
  **  ((( &( "gx" ) )) # Int  |-> (point_x ((Znth 0 pts_l inhabitant))))
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pivot_idx" ) )) # Int  |-> pivot_idx)
  **  (PointArray.undef_full hull n )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition graham_scan_safety_wit_20 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (hull: Z) (i: Z) (pivot_idx: Z) (pts_out: (@list Point))  `(Inhabited Point) (PreH1 : (((@Zlength Point) (pts_out)) = n)) (PreH2 : (points_in_bound pts_out )) (PreH3 : (leftmost (point_mk ((point_x ((Znth 0 (point_swap (pts_l) (0) (pivot_idx)) inhabitant)))) ((point_y ((Znth 0 (point_swap (pts_l) (0) (pivot_idx)) inhabitant))))) pts_out )) (PreH4 : (point_permutation (point_swap (pts_l) (0) (pivot_idx)) pts_out )) (PreH5 : (point_same_outside_range (point_swap (pts_l) (0) (pivot_idx)) pts_out 1 (n - 1 ) )) (PreH6 : (point_sorted_range (point_mk ((point_x ((Znth 0 (point_swap (pts_l) (0) (pivot_idx)) inhabitant)))) ((point_y ((Znth 0 (point_swap (pts_l) (0) (pivot_idx)) inhabitant))))) pts_out 1 (n - 1 ) )) (PreH7 : (((@Zlength Point) (pts_l)) = n)) (PreH8 : (pivot_idx <> 0)) (PreH9 : (i >= n)) (PreH10 : (2 <= n)) (PreH11 : (0 <= n)) (PreH12 : (n <= 50000)) (PreH13 : (1 <= i)) (PreH14 : (i <= n)) (PreH15 : (0 <= pivot_idx)) (PreH16 : (pivot_idx < i)) (PreH17 : (point_leftmost_prefix pts_l pivot_idx i )) (PreH18 : (((@Zlength Point) (pts_l)) = n)) (PreH19 : (points_in_bound pts_l )),
  ((( &( "tail" ) )) # Ptr  |->_)
  **  (PointArray.full pts n pts_out )
  **  ((( &( "gy" ) )) # Int  |-> (point_y ((Znth 0 (point_swap (pts_l) (0) (pivot_idx)) inhabitant))))
  **  ((( &( "gx" ) )) # Int  |-> (point_x ((Znth 0 (point_swap (pts_l) (0) (pivot_idx)) inhabitant))))
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pivot_idx" ) )) # Int  |-> pivot_idx)
  **  (PointArray.undef_full hull n )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition graham_scan_safety_wit_21 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (hull: Z) (i: Z) (pivot_idx: Z) (pts_out: (@list Point))  `(Inhabited Point) (PreH1 : (((@Zlength Point) (pts_out)) = n)) (PreH2 : (points_in_bound pts_out )) (PreH3 : (leftmost (point_mk ((point_x ((Znth 0 pts_l inhabitant)))) ((point_y ((Znth 0 pts_l inhabitant))))) pts_out )) (PreH4 : (point_permutation pts_l pts_out )) (PreH5 : (point_same_outside_range pts_l pts_out 1 (n - 1 ) )) (PreH6 : (point_sorted_range (point_mk ((point_x ((Znth 0 pts_l inhabitant)))) ((point_y ((Znth 0 pts_l inhabitant))))) pts_out 1 (n - 1 ) )) (PreH7 : (pivot_idx = 0)) (PreH8 : (i >= n)) (PreH9 : (2 <= n)) (PreH10 : (0 <= n)) (PreH11 : (n <= 50000)) (PreH12 : (1 <= i)) (PreH13 : (i <= n)) (PreH14 : (0 <= pivot_idx)) (PreH15 : (pivot_idx < i)) (PreH16 : (point_leftmost_prefix pts_l pivot_idx i )) (PreH17 : (((@Zlength Point) (pts_l)) = n)) (PreH18 : (points_in_bound pts_l )),
  ((( &( "tail" ) )) # Ptr  |->_)
  **  (PointArray.full pts n pts_out )
  **  ((( &( "gy" ) )) # Int  |-> (point_y ((Znth 0 pts_l inhabitant))))
  **  ((( &( "gx" ) )) # Int  |-> (point_x ((Znth 0 pts_l inhabitant))))
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pivot_idx" ) )) # Int  |-> pivot_idx)
  **  (PointArray.undef_full hull n )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition graham_scan_safety_wit_22 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (hull: Z) (pts_pivot: (@list Point)) (pts_sorted: (@list Point)) (tail_sorted: (@list Point)) (pivot0: Point) (tail: Z) (gy: Z) (gx: Z) (pivot_idx: Z)  `(Inhabited Point) (PreH1 : (tail = (pts + (1 * sizeof( "Point" ))))) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (pivot0 = (point_mk (gx) (gy)))) (PreH5 : (pts_pivot = (point_swap (pts_l) (0) (pivot_idx)))) (PreH6 : (((@Zlength Point) (pts_sorted)) = n)) (PreH7 : (((@Zlength Point) (tail_sorted)) = (n - 1 ))) (PreH8 : (tail_sorted = ((@sublist Point) (1) (n) (pts_sorted)))) (PreH9 : (points_in_bound pts_sorted )) (PreH10 : (points_in_bound tail_sorted )) (PreH11 : (point_in_bound pivot0 )) (PreH12 : (point_leftmost_prefix pts_l pivot_idx n )) (PreH13 : (leftmost pivot0 pts_sorted )) (PreH14 : (point_permutation pts_pivot pts_sorted )) (PreH15 : (point_sorted_range (point_mk (gx) (gy)) pts_sorted 1 (n - 1 ) )) (PreH16 : (point_polar_sorted pivot0 tail_sorted )) (PreH17 : (leftmost pivot0 ((@rev Point) (tail_sorted)) )) (PreH18 : (((Znth 0 pts_sorted inhabitant).(x) ) = gx)) (PreH19 : (((Znth 0 pts_sorted inhabitant).(y) ) = gy)),
  ((( &( "ret" ) )) # Int  |->_)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "tail" ) )) # Ptr  |-> tail)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "pivot_idx" ) )) # Int  |-> pivot_idx)
  **  (store_point pts pivot0 )
  **  (PointArray.full tail (n - 1 ) tail_sorted )
  **  (PointArray.undef_full hull ((n - 1 ) + 1 ) )
|--
  “ ((n - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n - 1 )) ”
.

Definition graham_scan_safety_wit_23 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (hull: Z) (pts_pivot: (@list Point)) (pts_sorted: (@list Point)) (tail_sorted: (@list Point)) (pivot0: Point) (tail: Z) (gy: Z) (gx: Z) (pivot_idx: Z)  `(Inhabited Point) (PreH1 : (tail = (pts + (1 * sizeof( "Point" ))))) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (pivot0 = (point_mk (gx) (gy)))) (PreH5 : (pts_pivot = (point_swap (pts_l) (0) (pivot_idx)))) (PreH6 : (((@Zlength Point) (pts_sorted)) = n)) (PreH7 : (((@Zlength Point) (tail_sorted)) = (n - 1 ))) (PreH8 : (tail_sorted = ((@sublist Point) (1) (n) (pts_sorted)))) (PreH9 : (points_in_bound pts_sorted )) (PreH10 : (points_in_bound tail_sorted )) (PreH11 : (point_in_bound pivot0 )) (PreH12 : (point_leftmost_prefix pts_l pivot_idx n )) (PreH13 : (leftmost pivot0 pts_sorted )) (PreH14 : (point_permutation pts_pivot pts_sorted )) (PreH15 : (point_sorted_range (point_mk (gx) (gy)) pts_sorted 1 (n - 1 ) )) (PreH16 : (point_polar_sorted pivot0 tail_sorted )) (PreH17 : (leftmost pivot0 ((@rev Point) (tail_sorted)) )) (PreH18 : (((Znth 0 pts_sorted inhabitant).(x) ) = gx)) (PreH19 : (((Znth 0 pts_sorted inhabitant).(y) ) = gy)),
  ((( &( "ret" ) )) # Int  |->_)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "tail" ) )) # Ptr  |-> tail)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "pivot_idx" ) )) # Int  |-> pivot_idx)
  **  (store_point pts pivot0 )
  **  (PointArray.full tail (n - 1 ) tail_sorted )
  **  (PointArray.undef_full hull ((n - 1 ) + 1 ) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition graham_scan_entail_wit_1 :=
(
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (hull: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 50000)) (PreH3 : (((@Zlength Point) (pts_l)) = n)) (PreH4 : (points_in_bound pts_l )),
  (PointArray.full pts n pts_l )
  **  (PointArray.undef_full hull n )
|--
  “ (2 <= n) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 < 1) ”
  &&  “ (point_leftmost_prefix pts_l 0 1 ) ”
  &&  “ (((@Zlength Point) (pts_l)) = n) ”
  &&  “ (points_in_bound pts_l ) ”
  &&  (PointArray.full pts n pts_l )
  **  (PointArray.undef_full hull n )
) \/
(
forall (pts_l: (@list Point)) (n: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 50000)) (PreH3 : (((@Zlength Point) (pts_l)) = n)) (PreH4 : (points_in_bound pts_l )),
  TT && emp 
|--
  “ (point_leftmost_prefix pts_l 0 1 ) ”
  &&  emp
).

Definition graham_scan_entail_wit_1_split_goal_1 :=
forall (pts_l: (@list Point)) (n: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 50000)) (PreH3 : (((@Zlength Point) (pts_l)) = n)) (PreH4 : (points_in_bound pts_l )),
  (point_leftmost_prefix pts_l 0 1 )
.

Definition graham_scan_entail_wit_2_1 :=
(
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (hull: Z) (i: Z) (pivot_idx: Z) (retval: Z)  `(Inhabited Point) (PreH1 : (retval < 0)) (PreH2 : (retval = (point_cmp_leftdown ((point_mk ((point_x ((Znth i pts_l inhabitant)))) ((point_y ((Znth i pts_l inhabitant)))))) ((point_mk ((point_x ((Znth pivot_idx pts_l inhabitant)))) ((point_y ((Znth pivot_idx pts_l inhabitant))))))))) (PreH3 : (i < n)) (PreH4 : (2 <= n)) (PreH5 : (0 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= pivot_idx)) (PreH10 : (pivot_idx < i)) (PreH11 : (point_leftmost_prefix pts_l pivot_idx i )) (PreH12 : (((@Zlength Point) (pts_l)) = n)) (PreH13 : (points_in_bound pts_l )),
  (PointArray.full pts n pts_l )
  **  (PointArray.undef_full hull n )
|--
  “ (2 <= n) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (1 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < (i + 1 )) ”
  &&  “ (point_leftmost_prefix pts_l i (i + 1 ) ) ”
  &&  “ (((@Zlength Point) (pts_l)) = n) ”
  &&  “ (points_in_bound pts_l ) ”
  &&  (PointArray.full pts n pts_l )
  **  (PointArray.undef_full hull n )
) \/
(
forall (pts_l: (@list Point)) (n: Z) (i: Z) (pivot_idx: Z) (retval: Z)  `(Inhabited Point) (PreH1 : (retval < 0)) (PreH2 : (retval = (point_cmp_leftdown ((point_mk ((point_x ((Znth i pts_l inhabitant)))) ((point_y ((Znth i pts_l inhabitant)))))) ((point_mk ((point_x ((Znth pivot_idx pts_l inhabitant)))) ((point_y ((Znth pivot_idx pts_l inhabitant))))))))) (PreH3 : (i < n)) (PreH4 : (2 <= n)) (PreH5 : (0 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= pivot_idx)) (PreH10 : (pivot_idx < i)) (PreH11 : (point_leftmost_prefix pts_l pivot_idx i )) (PreH12 : (((@Zlength Point) (pts_l)) = n)) (PreH13 : (points_in_bound pts_l )),
  TT && emp 
|--
  “ (point_leftmost_prefix pts_l i (i + 1 ) ) ”
  &&  emp
).

Definition graham_scan_entail_wit_2_1_split_goal_1 :=
forall (pts_l: (@list Point)) (n: Z) (i: Z) (pivot_idx: Z) (retval: Z)  `(Inhabited Point) (PreH1 : (retval < 0)) (PreH2 : (retval = (point_cmp_leftdown ((point_mk ((point_x ((Znth i pts_l inhabitant)))) ((point_y ((Znth i pts_l inhabitant)))))) ((point_mk ((point_x ((Znth pivot_idx pts_l inhabitant)))) ((point_y ((Znth pivot_idx pts_l inhabitant))))))))) (PreH3 : (i < n)) (PreH4 : (2 <= n)) (PreH5 : (0 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= pivot_idx)) (PreH10 : (pivot_idx < i)) (PreH11 : (point_leftmost_prefix pts_l pivot_idx i )) (PreH12 : (((@Zlength Point) (pts_l)) = n)) (PreH13 : (points_in_bound pts_l )),
  (point_leftmost_prefix pts_l i (i + 1 ) )
.

Definition graham_scan_entail_wit_2_2 :=
(
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (hull: Z) (i: Z) (pivot_idx: Z) (retval: Z)  `(Inhabited Point) (PreH1 : (retval >= 0)) (PreH2 : (retval = (point_cmp_leftdown ((point_mk ((point_x ((Znth i pts_l inhabitant)))) ((point_y ((Znth i pts_l inhabitant)))))) ((point_mk ((point_x ((Znth pivot_idx pts_l inhabitant)))) ((point_y ((Znth pivot_idx pts_l inhabitant))))))))) (PreH3 : (i < n)) (PreH4 : (2 <= n)) (PreH5 : (0 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= pivot_idx)) (PreH10 : (pivot_idx < i)) (PreH11 : (point_leftmost_prefix pts_l pivot_idx i )) (PreH12 : (((@Zlength Point) (pts_l)) = n)) (PreH13 : (points_in_bound pts_l )),
  (PointArray.full pts n pts_l )
  **  (PointArray.undef_full hull n )
|--
  “ (2 <= n) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (1 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= pivot_idx) ”
  &&  “ (pivot_idx < (i + 1 )) ”
  &&  “ (point_leftmost_prefix pts_l pivot_idx (i + 1 ) ) ”
  &&  “ (((@Zlength Point) (pts_l)) = n) ”
  &&  “ (points_in_bound pts_l ) ”
  &&  (PointArray.full pts n pts_l )
  **  (PointArray.undef_full hull n )
) \/
(
forall (pts_l: (@list Point)) (n: Z) (i: Z) (pivot_idx: Z) (retval: Z)  `(Inhabited Point) (PreH1 : (retval >= 0)) (PreH2 : (retval = (point_cmp_leftdown ((point_mk ((point_x ((Znth i pts_l inhabitant)))) ((point_y ((Znth i pts_l inhabitant)))))) ((point_mk ((point_x ((Znth pivot_idx pts_l inhabitant)))) ((point_y ((Znth pivot_idx pts_l inhabitant))))))))) (PreH3 : (i < n)) (PreH4 : (2 <= n)) (PreH5 : (0 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= pivot_idx)) (PreH10 : (pivot_idx < i)) (PreH11 : (point_leftmost_prefix pts_l pivot_idx i )) (PreH12 : (((@Zlength Point) (pts_l)) = n)) (PreH13 : (points_in_bound pts_l )),
  TT && emp 
|--
  “ (point_leftmost_prefix pts_l pivot_idx (i + 1 ) ) ”
  &&  emp
).

Definition graham_scan_entail_wit_2_2_split_goal_1 :=
forall (pts_l: (@list Point)) (n: Z) (i: Z) (pivot_idx: Z) (retval: Z)  `(Inhabited Point) (PreH1 : (retval >= 0)) (PreH2 : (retval = (point_cmp_leftdown ((point_mk ((point_x ((Znth i pts_l inhabitant)))) ((point_y ((Znth i pts_l inhabitant)))))) ((point_mk ((point_x ((Znth pivot_idx pts_l inhabitant)))) ((point_y ((Znth pivot_idx pts_l inhabitant))))))))) (PreH3 : (i < n)) (PreH4 : (2 <= n)) (PreH5 : (0 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= pivot_idx)) (PreH10 : (pivot_idx < i)) (PreH11 : (point_leftmost_prefix pts_l pivot_idx i )) (PreH12 : (((@Zlength Point) (pts_l)) = n)) (PreH13 : (points_in_bound pts_l )),
  (point_leftmost_prefix pts_l pivot_idx (i + 1 ) )
.

Definition graham_scan_entail_wit_3_1 :=
(
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (hull: Z) (i: Z) (pivot_idx: Z) (pts_out: (@list Point))  `(Inhabited Point) (PreH1 : (((@Zlength Point) (pts_out)) = n)) (PreH2 : (points_in_bound pts_out )) (PreH3 : (leftmost (point_mk ((point_x ((Znth 0 (point_swap (pts_l) (0) (pivot_idx)) inhabitant)))) ((point_y ((Znth 0 (point_swap (pts_l) (0) (pivot_idx)) inhabitant))))) pts_out )) (PreH4 : (point_permutation (point_swap (pts_l) (0) (pivot_idx)) pts_out )) (PreH5 : (point_same_outside_range (point_swap (pts_l) (0) (pivot_idx)) pts_out 1 (n - 1 ) )) (PreH6 : (point_sorted_range (point_mk ((point_x ((Znth 0 (point_swap (pts_l) (0) (pivot_idx)) inhabitant)))) ((point_y ((Znth 0 (point_swap (pts_l) (0) (pivot_idx)) inhabitant))))) pts_out 1 (n - 1 ) )) (PreH7 : (((@Zlength Point) (pts_l)) = n)) (PreH8 : (pivot_idx <> 0)) (PreH9 : (i >= n)) (PreH10 : (2 <= n)) (PreH11 : (0 <= n)) (PreH12 : (n <= 50000)) (PreH13 : (1 <= i)) (PreH14 : (i <= n)) (PreH15 : (0 <= pivot_idx)) (PreH16 : (pivot_idx < i)) (PreH17 : (point_leftmost_prefix pts_l pivot_idx i )) (PreH18 : (((@Zlength Point) (pts_l)) = n)) (PreH19 : (points_in_bound pts_l )),
  (PointArray.full pts n pts_out )
  **  (PointArray.undef_full hull n )
|--
  EX (pts_pivot: (@list Point))  (pts_sorted: (@list Point))  (tail_sorted: (@list Point))  (pivot0: Point) ,
  “ ((pts + (1 * sizeof( "Point" ))) = (pts + (1 * sizeof( "Point" )))) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (pivot0 = (point_mk ((point_x ((Znth 0 (point_swap (pts_l) (0) (pivot_idx)) inhabitant)))) ((point_y ((Znth 0 (point_swap (pts_l) (0) (pivot_idx)) inhabitant)))))) ”
  &&  “ (pts_pivot = (point_swap (pts_l) (0) (pivot_idx))) ”
  &&  “ (((@Zlength Point) (pts_sorted)) = n) ”
  &&  “ (((@Zlength Point) (tail_sorted)) = (n - 1 )) ”
  &&  “ (tail_sorted = ((@sublist Point) (1) (n) (pts_sorted))) ”
  &&  “ (points_in_bound pts_sorted ) ”
  &&  “ (points_in_bound tail_sorted ) ”
  &&  “ (point_in_bound pivot0 ) ”
  &&  “ (point_leftmost_prefix pts_l pivot_idx n ) ”
  &&  “ (leftmost pivot0 pts_sorted ) ”
  &&  “ (point_permutation pts_pivot pts_sorted ) ”
  &&  “ (point_sorted_range (point_mk ((point_x ((Znth 0 (point_swap (pts_l) (0) (pivot_idx)) inhabitant)))) ((point_y ((Znth 0 (point_swap (pts_l) (0) (pivot_idx)) inhabitant))))) pts_sorted 1 (n - 1 ) ) ”
  &&  “ (point_polar_sorted pivot0 tail_sorted ) ”
  &&  “ (leftmost pivot0 ((@rev Point) (tail_sorted)) ) ”
  &&  “ (((Znth 0 pts_sorted inhabitant).(x) ) = (point_x ((Znth 0 (point_swap (pts_l) (0) (pivot_idx)) inhabitant)))) ”
  &&  “ (((Znth 0 pts_sorted inhabitant).(y) ) = (point_y ((Znth 0 (point_swap (pts_l) (0) (pivot_idx)) inhabitant)))) ”
  &&  (store_point pts pivot0 )
  **  (PointArray.full (pts + (1 * sizeof( "Point" ))) (n - 1 ) tail_sorted )
  **  (PointArray.undef_full hull ((n - 1 ) + 1 ) )
) \/
(
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (i: Z) (pivot_idx: Z) (pts_out: (@list Point))  `(Inhabited Point) (PreH1 : (((@Zlength Point) (pts_out)) = n)) (PreH2 : (points_in_bound pts_out )) (PreH3 : (leftmost (point_mk ((point_x ((Znth 0 (point_swap (pts_l) (0) (pivot_idx)) inhabitant)))) ((point_y ((Znth 0 (point_swap (pts_l) (0) (pivot_idx)) inhabitant))))) pts_out )) (PreH4 : (point_permutation (point_swap (pts_l) (0) (pivot_idx)) pts_out )) (PreH5 : (point_same_outside_range (point_swap (pts_l) (0) (pivot_idx)) pts_out 1 (n - 1 ) )) (PreH6 : (point_sorted_range (point_mk ((point_x ((Znth 0 (point_swap (pts_l) (0) (pivot_idx)) inhabitant)))) ((point_y ((Znth 0 (point_swap (pts_l) (0) (pivot_idx)) inhabitant))))) pts_out 1 (n - 1 ) )) (PreH7 : (((@Zlength Point) (pts_l)) = n)) (PreH8 : (pivot_idx <> 0)) (PreH9 : (i >= n)) (PreH10 : (2 <= n)) (PreH11 : (0 <= n)) (PreH12 : (n <= 50000)) (PreH13 : (1 <= i)) (PreH14 : (i <= n)) (PreH15 : (0 <= pivot_idx)) (PreH16 : (pivot_idx < i)) (PreH17 : (point_leftmost_prefix pts_l pivot_idx i )) (PreH18 : (((@Zlength Point) (pts_l)) = n)) (PreH19 : (points_in_bound pts_l )),
  (PointArray.full pts n pts_out )
|--
  EX (pts_sorted: (@list Point)) ,
  “ (2 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (((@Zlength Point) (pts_sorted)) = n) ”
  &&  “ (((@Zlength Point) (((@sublist Point) (1) (n) (pts_sorted)))) = (n - 1 )) ”
  &&  “ (points_in_bound pts_sorted ) ”
  &&  “ (points_in_bound ((@sublist Point) (1) (n) (pts_sorted)) ) ”
  &&  “ (point_in_bound (point_mk ((point_x ((Znth 0 (point_swap (pts_l) (0) (pivot_idx)) inhabitant)))) ((point_y ((Znth 0 (point_swap (pts_l) (0) (pivot_idx)) inhabitant))))) ) ”
  &&  “ (point_leftmost_prefix pts_l pivot_idx n ) ”
  &&  “ (leftmost (point_mk ((point_x ((Znth 0 (point_swap (pts_l) (0) (pivot_idx)) inhabitant)))) ((point_y ((Znth 0 (point_swap (pts_l) (0) (pivot_idx)) inhabitant))))) pts_sorted ) ”
  &&  “ (point_permutation (point_swap (pts_l) (0) (pivot_idx)) pts_sorted ) ”
  &&  “ (point_sorted_range (point_mk ((point_x ((Znth 0 (point_swap (pts_l) (0) (pivot_idx)) inhabitant)))) ((point_y ((Znth 0 (point_swap (pts_l) (0) (pivot_idx)) inhabitant))))) pts_sorted 1 (n - 1 ) ) ”
  &&  “ (point_polar_sorted (point_mk ((point_x ((Znth 0 (point_swap (pts_l) (0) (pivot_idx)) inhabitant)))) ((point_y ((Znth 0 (point_swap (pts_l) (0) (pivot_idx)) inhabitant))))) ((@sublist Point) (1) (n) (pts_sorted)) ) ”
  &&  “ (leftmost (point_mk ((point_x ((Znth 0 (point_swap (pts_l) (0) (pivot_idx)) inhabitant)))) ((point_y ((Znth 0 (point_swap (pts_l) (0) (pivot_idx)) inhabitant))))) ((@rev Point) (((@sublist Point) (1) (n) (pts_sorted)))) ) ”
  &&  “ (((Znth 0 pts_sorted inhabitant).(x) ) = (point_x ((Znth 0 (point_swap (pts_l) (0) (pivot_idx)) inhabitant)))) ”
  &&  “ (((Znth 0 pts_sorted inhabitant).(y) ) = (point_y ((Znth 0 (point_swap (pts_l) (0) (pivot_idx)) inhabitant)))) ”
  &&  (store_point pts (point_mk ((point_x ((Znth 0 (point_swap (pts_l) (0) (pivot_idx)) inhabitant)))) ((point_y ((Znth 0 (point_swap (pts_l) (0) (pivot_idx)) inhabitant))))) )
  **  (PointArray.full (pts + (1 * sizeof( "Point" ))) (n - 1 ) ((@sublist Point) (1) (n) (pts_sorted)) )
).

Definition graham_scan_entail_wit_3_2 :=
(
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (hull: Z) (i: Z) (pivot_idx: Z) (pts_out: (@list Point))  `(Inhabited Point) (PreH1 : (((@Zlength Point) (pts_out)) = n)) (PreH2 : (points_in_bound pts_out )) (PreH3 : (leftmost (point_mk ((point_x ((Znth 0 pts_l inhabitant)))) ((point_y ((Znth 0 pts_l inhabitant))))) pts_out )) (PreH4 : (point_permutation pts_l pts_out )) (PreH5 : (point_same_outside_range pts_l pts_out 1 (n - 1 ) )) (PreH6 : (point_sorted_range (point_mk ((point_x ((Znth 0 pts_l inhabitant)))) ((point_y ((Znth 0 pts_l inhabitant))))) pts_out 1 (n - 1 ) )) (PreH7 : (pivot_idx = 0)) (PreH8 : (i >= n)) (PreH9 : (2 <= n)) (PreH10 : (0 <= n)) (PreH11 : (n <= 50000)) (PreH12 : (1 <= i)) (PreH13 : (i <= n)) (PreH14 : (0 <= pivot_idx)) (PreH15 : (pivot_idx < i)) (PreH16 : (point_leftmost_prefix pts_l pivot_idx i )) (PreH17 : (((@Zlength Point) (pts_l)) = n)) (PreH18 : (points_in_bound pts_l )),
  (PointArray.full pts n pts_out )
  **  (PointArray.undef_full hull n )
|--
  EX (pts_pivot: (@list Point))  (pts_sorted: (@list Point))  (tail_sorted: (@list Point))  (pivot0: Point) ,
  “ ((pts + (1 * sizeof( "Point" ))) = (pts + (1 * sizeof( "Point" )))) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (pivot0 = (point_mk ((point_x ((Znth 0 pts_l inhabitant)))) ((point_y ((Znth 0 pts_l inhabitant)))))) ”
  &&  “ (pts_pivot = (point_swap (pts_l) (0) (pivot_idx))) ”
  &&  “ (((@Zlength Point) (pts_sorted)) = n) ”
  &&  “ (((@Zlength Point) (tail_sorted)) = (n - 1 )) ”
  &&  “ (tail_sorted = ((@sublist Point) (1) (n) (pts_sorted))) ”
  &&  “ (points_in_bound pts_sorted ) ”
  &&  “ (points_in_bound tail_sorted ) ”
  &&  “ (point_in_bound pivot0 ) ”
  &&  “ (point_leftmost_prefix pts_l pivot_idx n ) ”
  &&  “ (leftmost pivot0 pts_sorted ) ”
  &&  “ (point_permutation pts_pivot pts_sorted ) ”
  &&  “ (point_sorted_range (point_mk ((point_x ((Znth 0 pts_l inhabitant)))) ((point_y ((Znth 0 pts_l inhabitant))))) pts_sorted 1 (n - 1 ) ) ”
  &&  “ (point_polar_sorted pivot0 tail_sorted ) ”
  &&  “ (leftmost pivot0 ((@rev Point) (tail_sorted)) ) ”
  &&  “ (((Znth 0 pts_sorted inhabitant).(x) ) = (point_x ((Znth 0 pts_l inhabitant)))) ”
  &&  “ (((Znth 0 pts_sorted inhabitant).(y) ) = (point_y ((Znth 0 pts_l inhabitant)))) ”
  &&  (store_point pts pivot0 )
  **  (PointArray.full (pts + (1 * sizeof( "Point" ))) (n - 1 ) tail_sorted )
  **  (PointArray.undef_full hull ((n - 1 ) + 1 ) )
) \/
(
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (i: Z) (pivot_idx: Z) (pts_out: (@list Point))  `(Inhabited Point) (PreH1 : (((@Zlength Point) (pts_out)) = n)) (PreH2 : (points_in_bound pts_out )) (PreH3 : (leftmost (point_mk ((point_x ((Znth 0 pts_l inhabitant)))) ((point_y ((Znth 0 pts_l inhabitant))))) pts_out )) (PreH4 : (point_permutation pts_l pts_out )) (PreH5 : (point_same_outside_range pts_l pts_out 1 (n - 1 ) )) (PreH6 : (point_sorted_range (point_mk ((point_x ((Znth 0 pts_l inhabitant)))) ((point_y ((Znth 0 pts_l inhabitant))))) pts_out 1 (n - 1 ) )) (PreH7 : (pivot_idx = 0)) (PreH8 : (i >= n)) (PreH9 : (2 <= n)) (PreH10 : (0 <= n)) (PreH11 : (n <= 50000)) (PreH12 : (1 <= i)) (PreH13 : (i <= n)) (PreH14 : (0 <= pivot_idx)) (PreH15 : (pivot_idx < i)) (PreH16 : (point_leftmost_prefix pts_l pivot_idx i )) (PreH17 : (((@Zlength Point) (pts_l)) = n)) (PreH18 : (points_in_bound pts_l )),
  (PointArray.full pts n pts_out )
|--
  EX (pts_sorted: (@list Point)) ,
  “ (2 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (((@Zlength Point) (pts_sorted)) = n) ”
  &&  “ (((@Zlength Point) (((@sublist Point) (1) (n) (pts_sorted)))) = (n - 1 )) ”
  &&  “ (points_in_bound pts_sorted ) ”
  &&  “ (points_in_bound ((@sublist Point) (1) (n) (pts_sorted)) ) ”
  &&  “ (point_in_bound (point_mk ((point_x ((Znth 0 pts_l inhabitant)))) ((point_y ((Znth 0 pts_l inhabitant))))) ) ”
  &&  “ (point_leftmost_prefix pts_l pivot_idx n ) ”
  &&  “ (leftmost (point_mk ((point_x ((Znth 0 pts_l inhabitant)))) ((point_y ((Znth 0 pts_l inhabitant))))) pts_sorted ) ”
  &&  “ (point_permutation (point_swap (pts_l) (0) (pivot_idx)) pts_sorted ) ”
  &&  “ (point_sorted_range (point_mk ((point_x ((Znth 0 pts_l inhabitant)))) ((point_y ((Znth 0 pts_l inhabitant))))) pts_sorted 1 (n - 1 ) ) ”
  &&  “ (point_polar_sorted (point_mk ((point_x ((Znth 0 pts_l inhabitant)))) ((point_y ((Znth 0 pts_l inhabitant))))) ((@sublist Point) (1) (n) (pts_sorted)) ) ”
  &&  “ (leftmost (point_mk ((point_x ((Znth 0 pts_l inhabitant)))) ((point_y ((Znth 0 pts_l inhabitant))))) ((@rev Point) (((@sublist Point) (1) (n) (pts_sorted)))) ) ”
  &&  “ (((Znth 0 pts_sorted inhabitant).(x) ) = (point_x ((Znth 0 pts_l inhabitant)))) ”
  &&  “ (((Znth 0 pts_sorted inhabitant).(y) ) = (point_y ((Znth 0 pts_l inhabitant)))) ”
  &&  (store_point pts (point_mk ((point_x ((Znth 0 pts_l inhabitant)))) ((point_y ((Znth 0 pts_l inhabitant))))) )
  **  (PointArray.full (pts + (1 * sizeof( "Point" ))) (n - 1 ) ((@sublist Point) (1) (n) (pts_sorted)) )
).

Definition graham_scan_return_wit_1 :=
(
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (hull: Z) (pts_pivot: (@list Point)) (pts_sorted: (@list Point)) (tail_sorted: (@list Point)) (pivot0: Point) (tail: Z) (gy: Z) (gx: Z) (pivot_idx: Z) (retval: Z) (hull_out: (@list Point))  `(Inhabited Point) (PreH1 : (retval = ((@Zlength Point) (hull_out)))) (PreH2 : (point_in_bound pivot0 )) (PreH3 : (points_in_bound tail_sorted )) (PreH4 : (is_convex_hull ((@cons Point) (pivot0) (tail_sorted)) hull_out )) (PreH5 : (tail = (pts + (1 * sizeof( "Point" ))))) (PreH6 : (2 <= n)) (PreH7 : (n <= 50000)) (PreH8 : (pivot0 = (point_mk (gx) (gy)))) (PreH9 : (pts_pivot = (point_swap (pts_l) (0) (pivot_idx)))) (PreH10 : (((@Zlength Point) (pts_sorted)) = n)) (PreH11 : (((@Zlength Point) (tail_sorted)) = (n - 1 ))) (PreH12 : (tail_sorted = ((@sublist Point) (1) (n) (pts_sorted)))) (PreH13 : (points_in_bound pts_sorted )) (PreH14 : (points_in_bound tail_sorted )) (PreH15 : (point_in_bound pivot0 )) (PreH16 : (point_leftmost_prefix pts_l pivot_idx n )) (PreH17 : (leftmost pivot0 pts_sorted )) (PreH18 : (point_permutation pts_pivot pts_sorted )) (PreH19 : (point_sorted_range (point_mk (gx) (gy)) pts_sorted 1 (n - 1 ) )) (PreH20 : (point_polar_sorted pivot0 tail_sorted )) (PreH21 : (leftmost pivot0 ((@rev Point) (tail_sorted)) )) (PreH22 : (((Znth 0 pts_sorted inhabitant).(x) ) = gx)) (PreH23 : (((Znth 0 pts_sorted inhabitant).(y) ) = gy)),
  (store_point pts pivot0 )
  **  (PointArray.full tail (n - 1 ) tail_sorted )
  **  (PointArray.seg hull 0 retval hull_out )
  **  (PointArray.undef_seg hull retval ((n - 1 ) + 1 ) )
|--
  EX (pts_out: (@list Point))  (hull_out_2: (@list Point)) ,
  “ (((@Zlength Point) (pts_out)) = n) ”
  &&  “ (((@Zlength Point) (hull_out_2)) <= n) ”
  &&  “ (((@Zlength Point) (hull_out_2)) >= 1) ”
  &&  “ (points_in_bound pts_out ) ”
  &&  “ (point_permutation pts_l pts_out ) ”
  &&  “ (is_convex_hull pts_l hull_out_2 ) ”
  &&  “ (retval = ((@Zlength Point) (hull_out_2))) ”
  &&  (PointArray.full pts n pts_out )
  **  (PointArray.seg hull 0 retval hull_out_2 )
  **  (PointArray.undef_seg hull retval n )
) \/
(
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (hull: Z) (pts_pivot: (@list Point)) (pts_sorted: (@list Point)) (tail_sorted: (@list Point)) (pivot0: Point) (tail: Z) (gy: Z) (gx: Z) (pivot_idx: Z) (retval: Z) (hull_out: (@list Point))  `(Inhabited Point) (PreH1 : ((point_x (pivot0)) <= INT_MAX)) (PreH2 : ((point_y (pivot0)) <= INT_MAX)) (PreH3 : ((point_x (pivot0)) >= INT_MIN)) (PreH4 : ((point_y (pivot0)) >= INT_MIN)) (PreH5 : (retval = ((@Zlength Point) (hull_out)))) (PreH6 : (point_in_bound pivot0 )) (PreH7 : (points_in_bound tail_sorted )) (PreH8 : (is_convex_hull ((@cons Point) (pivot0) (tail_sorted)) hull_out )) (PreH9 : (tail = (pts + (1 * sizeof( "Point" ))))) (PreH10 : (2 <= n)) (PreH11 : (n <= 50000)) (PreH12 : (pivot0 = (point_mk (gx) (gy)))) (PreH13 : (pts_pivot = (point_swap (pts_l) (0) (pivot_idx)))) (PreH14 : (((@Zlength Point) (pts_sorted)) = n)) (PreH15 : (((@Zlength Point) (tail_sorted)) = (n - 1 ))) (PreH16 : (tail_sorted = ((@sublist Point) (1) (n) (pts_sorted)))) (PreH17 : (points_in_bound pts_sorted )) (PreH18 : (points_in_bound tail_sorted )) (PreH19 : (point_in_bound pivot0 )) (PreH20 : (point_leftmost_prefix pts_l pivot_idx n )) (PreH21 : (leftmost pivot0 pts_sorted )) (PreH22 : (point_permutation pts_pivot pts_sorted )) (PreH23 : (point_sorted_range (point_mk (gx) (gy)) pts_sorted 1 (n - 1 ) )) (PreH24 : (point_polar_sorted pivot0 tail_sorted )) (PreH25 : (leftmost pivot0 ((@rev Point) (tail_sorted)) )) (PreH26 : (((Znth 0 pts_sorted inhabitant).(x) ) = gx)) (PreH27 : (((Znth 0 pts_sorted inhabitant).(y) ) = gy)),
  ((&((pts)  # "Point" ->ₛ "y")) # Int  |-> (point_y (pivot0)))
  **  ((&((pts)  # "Point" ->ₛ "x")) # Int  |-> (point_x (pivot0)))
  **  (PointArray.full tail (n - 1 ) tail_sorted )
  **  (PointArray.undef_seg hull retval ((n - 1 ) + 1 ) )
|--
  EX (pts_out: (@list Point)) ,
  “ (((@Zlength Point) (pts_out)) = n) ”
  &&  “ (((@Zlength Point) (hull_out)) <= n) ”
  &&  “ (((@Zlength Point) (hull_out)) >= 1) ”
  &&  “ (points_in_bound pts_out ) ”
  &&  “ (point_permutation pts_l pts_out ) ”
  &&  “ (is_convex_hull pts_l hull_out ) ”
  &&  “ (retval = ((@Zlength Point) (hull_out))) ”
  &&  (PointArray.full pts n pts_out )
  **  (PointArray.undef_seg hull retval n )
).

Definition graham_scan_partial_solve_wit_1 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (hull: Z) (i: Z) (pivot_idx: Z)  `(Inhabited Point) (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (0 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (0 <= pivot_idx)) (PreH8 : (pivot_idx < i)) (PreH9 : (point_leftmost_prefix pts_l pivot_idx i )) (PreH10 : (((@Zlength Point) (pts_l)) = n)) (PreH11 : (points_in_bound pts_l )),
  (PointArray.full pts n pts_l )
  **  (PointArray.undef_full hull n )
|--
  “ (i < n) ”
  &&  “ (2 <= n) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= pivot_idx) ”
  &&  “ (pivot_idx < i) ”
  &&  “ (point_leftmost_prefix pts_l pivot_idx i ) ”
  &&  “ (((@Zlength Point) (pts_l)) = n) ”
  &&  “ (points_in_bound pts_l ) ”
  &&  ((&(((pts + (i * sizeof( "Point" ))))  # "Point" ->ₛ "x")) # Int  |-> (point_x ((Znth i pts_l inhabitant))))
  **  (PointArray.missing_i pts i 0 n pts_l )
  **  ((&(((pts + (i * sizeof( "Point" ))))  # "Point" ->ₛ "y")) # Int  |-> (point_y ((Znth i pts_l inhabitant))))
  **  (PointArray.undef_full hull n )
.

Definition graham_scan_partial_solve_wit_2 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (hull: Z) (i: Z) (pivot_idx: Z)  `(Inhabited Point) (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (0 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (0 <= pivot_idx)) (PreH8 : (pivot_idx < i)) (PreH9 : (point_leftmost_prefix pts_l pivot_idx i )) (PreH10 : (((@Zlength Point) (pts_l)) = n)) (PreH11 : (points_in_bound pts_l )),
  (PointArray.full pts n pts_l )
  **  (PointArray.undef_full hull n )
|--
  “ (i < n) ”
  &&  “ (2 <= n) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= pivot_idx) ”
  &&  “ (pivot_idx < i) ”
  &&  “ (point_leftmost_prefix pts_l pivot_idx i ) ”
  &&  “ (((@Zlength Point) (pts_l)) = n) ”
  &&  “ (points_in_bound pts_l ) ”
  &&  ((&(((pts + (i * sizeof( "Point" ))))  # "Point" ->ₛ "y")) # Int  |-> (point_y ((Znth i pts_l inhabitant))))
  **  (PointArray.missing_i pts i 0 n pts_l )
  **  ((&(((pts + (i * sizeof( "Point" ))))  # "Point" ->ₛ "x")) # Int  |-> (point_x ((Znth i pts_l inhabitant))))
  **  (PointArray.undef_full hull n )
.

Definition graham_scan_partial_solve_wit_3 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (hull: Z) (i: Z) (pivot_idx: Z)  `(Inhabited Point) (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (0 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (0 <= pivot_idx)) (PreH8 : (pivot_idx < i)) (PreH9 : (point_leftmost_prefix pts_l pivot_idx i )) (PreH10 : (((@Zlength Point) (pts_l)) = n)) (PreH11 : (points_in_bound pts_l )),
  (PointArray.full pts n pts_l )
  **  (PointArray.undef_full hull n )
|--
  “ (i < n) ”
  &&  “ (2 <= n) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= pivot_idx) ”
  &&  “ (pivot_idx < i) ”
  &&  “ (point_leftmost_prefix pts_l pivot_idx i ) ”
  &&  “ (((@Zlength Point) (pts_l)) = n) ”
  &&  “ (points_in_bound pts_l ) ”
  &&  ((&(((pts + (pivot_idx * sizeof( "Point" ))))  # "Point" ->ₛ "x")) # Int  |-> (point_x ((Znth pivot_idx pts_l inhabitant))))
  **  (PointArray.missing_i pts pivot_idx 0 n pts_l )
  **  ((&(((pts + (pivot_idx * sizeof( "Point" ))))  # "Point" ->ₛ "y")) # Int  |-> (point_y ((Znth pivot_idx pts_l inhabitant))))
  **  (PointArray.undef_full hull n )
.

Definition graham_scan_partial_solve_wit_4 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (hull: Z) (i: Z) (pivot_idx: Z)  `(Inhabited Point) (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (0 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (0 <= pivot_idx)) (PreH8 : (pivot_idx < i)) (PreH9 : (point_leftmost_prefix pts_l pivot_idx i )) (PreH10 : (((@Zlength Point) (pts_l)) = n)) (PreH11 : (points_in_bound pts_l )),
  (PointArray.full pts n pts_l )
  **  (PointArray.undef_full hull n )
|--
  “ (i < n) ”
  &&  “ (2 <= n) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= pivot_idx) ”
  &&  “ (pivot_idx < i) ”
  &&  “ (point_leftmost_prefix pts_l pivot_idx i ) ”
  &&  “ (((@Zlength Point) (pts_l)) = n) ”
  &&  “ (points_in_bound pts_l ) ”
  &&  ((&(((pts + (pivot_idx * sizeof( "Point" ))))  # "Point" ->ₛ "y")) # Int  |-> (point_y ((Znth pivot_idx pts_l inhabitant))))
  **  (PointArray.missing_i pts pivot_idx 0 n pts_l )
  **  ((&(((pts + (pivot_idx * sizeof( "Point" ))))  # "Point" ->ₛ "x")) # Int  |-> (point_x ((Znth pivot_idx pts_l inhabitant))))
  **  (PointArray.undef_full hull n )
.

Definition graham_scan_partial_solve_wit_5 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (hull: Z) (i: Z) (pivot_idx: Z)  (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (0 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (0 <= pivot_idx)) (PreH8 : (pivot_idx < i)) (PreH9 : (point_leftmost_prefix pts_l pivot_idx i )) (PreH10 : (((@Zlength Point) (pts_l)) = n)) (PreH11 : (points_in_bound pts_l )),
  (PointArray.full pts n pts_l )
  **  (PointArray.undef_full hull n )
|--
  “ (i < n) ”
  &&  “ (2 <= n) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= pivot_idx) ”
  &&  “ (pivot_idx < i) ”
  &&  “ (point_leftmost_prefix pts_l pivot_idx i ) ”
  &&  “ (((@Zlength Point) (pts_l)) = n) ”
  &&  “ (points_in_bound pts_l ) ”
  &&  (PointArray.full pts n pts_l )
  **  (PointArray.undef_full hull n )
.

Definition graham_scan_partial_solve_wit_6 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (hull: Z) (i: Z) (pivot_idx: Z)  (PreH1 : (pivot_idx <> 0)) (PreH2 : (i >= n)) (PreH3 : (2 <= n)) (PreH4 : (0 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= pivot_idx)) (PreH9 : (pivot_idx < i)) (PreH10 : (point_leftmost_prefix pts_l pivot_idx i )) (PreH11 : (((@Zlength Point) (pts_l)) = n)) (PreH12 : (points_in_bound pts_l )),
  (PointArray.full pts n pts_l )
  **  (PointArray.undef_full hull n )
|--
  “ (0 <= 0) ”
  &&  “ (0 < n) ”
  &&  “ (0 <= pivot_idx) ”
  &&  “ (pivot_idx < n) ”
  &&  “ (0 <> pivot_idx) ”
  &&  “ (((@Zlength Point) (pts_l)) = n) ”
  &&  “ (pivot_idx <> 0) ”
  &&  “ (i >= n) ”
  &&  “ (2 <= n) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= pivot_idx) ”
  &&  “ (pivot_idx < i) ”
  &&  “ (point_leftmost_prefix pts_l pivot_idx i ) ”
  &&  “ (((@Zlength Point) (pts_l)) = n) ”
  &&  “ (points_in_bound pts_l ) ”
  &&  (PointArray.full pts n pts_l )
  **  (PointArray.undef_full hull n )
.

Definition graham_scan_partial_solve_wit_7 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (hull: Z) (i: Z) (pivot_idx: Z)  `(Inhabited Point) (PreH1 : (((@Zlength Point) (pts_l)) = n)) (PreH2 : (pivot_idx <> 0)) (PreH3 : (i >= n)) (PreH4 : (2 <= n)) (PreH5 : (0 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= pivot_idx)) (PreH10 : (pivot_idx < i)) (PreH11 : (point_leftmost_prefix pts_l pivot_idx i )) (PreH12 : (((@Zlength Point) (pts_l)) = n)) (PreH13 : (points_in_bound pts_l )),
  (PointArray.full pts n (point_swap (pts_l) (0) (pivot_idx)) )
  **  (PointArray.undef_full hull n )
|--
  “ (((@Zlength Point) (pts_l)) = n) ”
  &&  “ (pivot_idx <> 0) ”
  &&  “ (i >= n) ”
  &&  “ (2 <= n) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= pivot_idx) ”
  &&  “ (pivot_idx < i) ”
  &&  “ (point_leftmost_prefix pts_l pivot_idx i ) ”
  &&  “ (((@Zlength Point) (pts_l)) = n) ”
  &&  “ (points_in_bound pts_l ) ”
  &&  ((&(((pts + (0 * sizeof( "Point" ))))  # "Point" ->ₛ "x")) # Int  |-> (point_x ((Znth 0 (point_swap (pts_l) (0) (pivot_idx)) inhabitant))))
  **  (PointArray.missing_i pts 0 0 n (point_swap (pts_l) (0) (pivot_idx)) )
  **  ((&(((pts + (0 * sizeof( "Point" ))))  # "Point" ->ₛ "y")) # Int  |-> (point_y ((Znth 0 (point_swap (pts_l) (0) (pivot_idx)) inhabitant))))
  **  (PointArray.undef_full hull n )
.

Definition graham_scan_partial_solve_wit_8 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (hull: Z) (i: Z) (pivot_idx: Z)  `(Inhabited Point) (PreH1 : (pivot_idx = 0)) (PreH2 : (i >= n)) (PreH3 : (2 <= n)) (PreH4 : (0 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= pivot_idx)) (PreH9 : (pivot_idx < i)) (PreH10 : (point_leftmost_prefix pts_l pivot_idx i )) (PreH11 : (((@Zlength Point) (pts_l)) = n)) (PreH12 : (points_in_bound pts_l )),
  (PointArray.full pts n pts_l )
  **  (PointArray.undef_full hull n )
|--
  “ (pivot_idx = 0) ”
  &&  “ (i >= n) ”
  &&  “ (2 <= n) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= pivot_idx) ”
  &&  “ (pivot_idx < i) ”
  &&  “ (point_leftmost_prefix pts_l pivot_idx i ) ”
  &&  “ (((@Zlength Point) (pts_l)) = n) ”
  &&  “ (points_in_bound pts_l ) ”
  &&  ((&(((pts + (0 * sizeof( "Point" ))))  # "Point" ->ₛ "x")) # Int  |-> (point_x ((Znth 0 pts_l inhabitant))))
  **  (PointArray.missing_i pts 0 0 n pts_l )
  **  ((&(((pts + (0 * sizeof( "Point" ))))  # "Point" ->ₛ "y")) # Int  |-> (point_y ((Znth 0 pts_l inhabitant))))
  **  (PointArray.undef_full hull n )
.

Definition graham_scan_partial_solve_wit_9 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (hull: Z) (i: Z) (pivot_idx: Z)  `(Inhabited Point) (PreH1 : (((@Zlength Point) (pts_l)) = n)) (PreH2 : (pivot_idx <> 0)) (PreH3 : (i >= n)) (PreH4 : (2 <= n)) (PreH5 : (0 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= pivot_idx)) (PreH10 : (pivot_idx < i)) (PreH11 : (point_leftmost_prefix pts_l pivot_idx i )) (PreH12 : (((@Zlength Point) (pts_l)) = n)) (PreH13 : (points_in_bound pts_l )),
  (PointArray.full pts n (point_swap (pts_l) (0) (pivot_idx)) )
  **  (PointArray.undef_full hull n )
|--
  “ (((@Zlength Point) (pts_l)) = n) ”
  &&  “ (pivot_idx <> 0) ”
  &&  “ (i >= n) ”
  &&  “ (2 <= n) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= pivot_idx) ”
  &&  “ (pivot_idx < i) ”
  &&  “ (point_leftmost_prefix pts_l pivot_idx i ) ”
  &&  “ (((@Zlength Point) (pts_l)) = n) ”
  &&  “ (points_in_bound pts_l ) ”
  &&  ((&(((pts + (0 * sizeof( "Point" ))))  # "Point" ->ₛ "y")) # Int  |-> (point_y ((Znth 0 (point_swap (pts_l) (0) (pivot_idx)) inhabitant))))
  **  (PointArray.missing_i pts 0 0 n (point_swap (pts_l) (0) (pivot_idx)) )
  **  ((&(((pts + (0 * sizeof( "Point" ))))  # "Point" ->ₛ "x")) # Int  |-> (point_x ((Znth 0 (point_swap (pts_l) (0) (pivot_idx)) inhabitant))))
  **  (PointArray.undef_full hull n )
.

Definition graham_scan_partial_solve_wit_10 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (hull: Z) (i: Z) (pivot_idx: Z)  `(Inhabited Point) (PreH1 : (pivot_idx = 0)) (PreH2 : (i >= n)) (PreH3 : (2 <= n)) (PreH4 : (0 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= pivot_idx)) (PreH9 : (pivot_idx < i)) (PreH10 : (point_leftmost_prefix pts_l pivot_idx i )) (PreH11 : (((@Zlength Point) (pts_l)) = n)) (PreH12 : (points_in_bound pts_l )),
  (PointArray.full pts n pts_l )
  **  (PointArray.undef_full hull n )
|--
  “ (pivot_idx = 0) ”
  &&  “ (i >= n) ”
  &&  “ (2 <= n) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= pivot_idx) ”
  &&  “ (pivot_idx < i) ”
  &&  “ (point_leftmost_prefix pts_l pivot_idx i ) ”
  &&  “ (((@Zlength Point) (pts_l)) = n) ”
  &&  “ (points_in_bound pts_l ) ”
  &&  ((&(((pts + (0 * sizeof( "Point" ))))  # "Point" ->ₛ "y")) # Int  |-> (point_y ((Znth 0 pts_l inhabitant))))
  **  (PointArray.missing_i pts 0 0 n pts_l )
  **  ((&(((pts + (0 * sizeof( "Point" ))))  # "Point" ->ₛ "x")) # Int  |-> (point_x ((Znth 0 pts_l inhabitant))))
  **  (PointArray.undef_full hull n )
.

Definition graham_scan_partial_solve_wit_11_pure :=
(
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (hull: Z) (i: Z) (pivot_idx: Z)  `(Inhabited Point) (PreH1 : (((@Zlength Point) (pts_l)) = n)) (PreH2 : (pivot_idx <> 0)) (PreH3 : (i >= n)) (PreH4 : (2 <= n)) (PreH5 : (0 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= pivot_idx)) (PreH10 : (pivot_idx < i)) (PreH11 : (point_leftmost_prefix pts_l pivot_idx i )) (PreH12 : (((@Zlength Point) (pts_l)) = n)) (PreH13 : (points_in_bound pts_l )),
  (PointArray.full pts n (point_swap (pts_l) (0) (pivot_idx)) )
  **  ((( &( "gy" ) )) # Int  |-> (point_y ((Znth 0 (point_swap (pts_l) (0) (pivot_idx)) inhabitant))))
  **  ((( &( "gx" ) )) # Int  |-> (point_x ((Znth 0 (point_swap (pts_l) (0) (pivot_idx)) inhabitant))))
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pivot_idx" ) )) # Int  |-> pivot_idx)
  **  (PointArray.undef_full hull n )
|--
  “ (leftmost (point_mk ((point_x ((Znth 0 (point_swap (pts_l) (0) (pivot_idx)) inhabitant)))) ((point_y ((Znth 0 (point_swap (pts_l) (0) (pivot_idx)) inhabitant))))) (point_swap (pts_l) (0) (pivot_idx)) ) ”
  &&  “ (point_in_bound (point_mk ((point_x ((Znth 0 (point_swap (pts_l) (0) (pivot_idx)) inhabitant)))) ((point_y ((Znth 0 (point_swap (pts_l) (0) (pivot_idx)) inhabitant))))) ) ”
  &&  “ (points_in_bound (point_swap (pts_l) (0) (pivot_idx)) ) ”
  &&  “ (((@Zlength Point) ((point_swap (pts_l) (0) (pivot_idx)))) = n) ”
) \/
(
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (hull: Z) (i: Z) (pivot_idx: Z)  `(Inhabited Point) (PreH1 : (pivot_idx <= INT_MAX)) (PreH2 : (n <= INT_MAX)) (PreH3 : ((point_x ((Znth 0 (point_swap (pts_l) (0) (pivot_idx)) inhabitant))) <= INT_MAX)) (PreH4 : ((point_y ((Znth 0 (point_swap (pts_l) (0) (pivot_idx)) inhabitant))) <= INT_MAX)) (PreH5 : (pivot_idx >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : ((point_x ((Znth 0 (point_swap (pts_l) (0) (pivot_idx)) inhabitant))) >= INT_MIN)) (PreH8 : ((point_y ((Znth 0 (point_swap (pts_l) (0) (pivot_idx)) inhabitant))) >= INT_MIN)) (PreH9 : (((@Zlength Point) (pts_l)) = n)) (PreH10 : (pivot_idx <> 0)) (PreH11 : (i >= n)) (PreH12 : (2 <= n)) (PreH13 : (0 <= n)) (PreH14 : (n <= 50000)) (PreH15 : (1 <= i)) (PreH16 : (i <= n)) (PreH17 : (0 <= pivot_idx)) (PreH18 : (pivot_idx < i)) (PreH19 : (point_leftmost_prefix pts_l pivot_idx i )) (PreH20 : (((@Zlength Point) (pts_l)) = n)) (PreH21 : (points_in_bound pts_l )),
  (PointArray.full pts n (point_swap (pts_l) (0) (pivot_idx)) )
  **  ((( &( "gy" ) )) # Int  |-> (point_y ((Znth 0 (point_swap (pts_l) (0) (pivot_idx)) inhabitant))))
  **  ((( &( "gx" ) )) # Int  |-> (point_x ((Znth 0 (point_swap (pts_l) (0) (pivot_idx)) inhabitant))))
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pivot_idx" ) )) # Int  |-> pivot_idx)
  **  (PointArray.undef_full hull n )
|--
  “ (((@Zlength Point) ((point_swap (pts_l) (0) (pivot_idx)))) = n) ”
  &&  “ (points_in_bound (point_swap (pts_l) (0) (pivot_idx)) ) ”
  &&  “ (point_in_bound (point_mk ((point_x ((Znth 0 (point_swap (pts_l) (0) (pivot_idx)) inhabitant)))) ((point_y ((Znth 0 (point_swap (pts_l) (0) (pivot_idx)) inhabitant))))) ) ”
  &&  “ (leftmost (point_mk ((point_x ((Znth 0 (point_swap (pts_l) (0) (pivot_idx)) inhabitant)))) ((point_y ((Znth 0 (point_swap (pts_l) (0) (pivot_idx)) inhabitant))))) (point_swap (pts_l) (0) (pivot_idx)) ) ”
).

Definition graham_scan_partial_solve_wit_11_pure_split_goal_1 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (hull: Z) (i: Z) (pivot_idx: Z)  `(Inhabited Point) (PreH1 : (pivot_idx <= INT_MAX)) (PreH2 : (n <= INT_MAX)) (PreH3 : ((point_x ((Znth 0 (point_swap (pts_l) (0) (pivot_idx)) inhabitant))) <= INT_MAX)) (PreH4 : ((point_y ((Znth 0 (point_swap (pts_l) (0) (pivot_idx)) inhabitant))) <= INT_MAX)) (PreH5 : (pivot_idx >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : ((point_x ((Znth 0 (point_swap (pts_l) (0) (pivot_idx)) inhabitant))) >= INT_MIN)) (PreH8 : ((point_y ((Znth 0 (point_swap (pts_l) (0) (pivot_idx)) inhabitant))) >= INT_MIN)) (PreH9 : (((@Zlength Point) (pts_l)) = n)) (PreH10 : (pivot_idx <> 0)) (PreH11 : (i >= n)) (PreH12 : (2 <= n)) (PreH13 : (0 <= n)) (PreH14 : (n <= 50000)) (PreH15 : (1 <= i)) (PreH16 : (i <= n)) (PreH17 : (0 <= pivot_idx)) (PreH18 : (pivot_idx < i)) (PreH19 : (point_leftmost_prefix pts_l pivot_idx i )) (PreH20 : (((@Zlength Point) (pts_l)) = n)) (PreH21 : (points_in_bound pts_l )),
  (PointArray.full pts n (point_swap (pts_l) (0) (pivot_idx)) )
  **  ((( &( "gy" ) )) # Int  |-> (point_y ((Znth 0 (point_swap (pts_l) (0) (pivot_idx)) inhabitant))))
  **  ((( &( "gx" ) )) # Int  |-> (point_x ((Znth 0 (point_swap (pts_l) (0) (pivot_idx)) inhabitant))))
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pivot_idx" ) )) # Int  |-> pivot_idx)
  **  (PointArray.undef_full hull n )
|--
  “ (((@Zlength Point) ((point_swap (pts_l) (0) (pivot_idx)))) = n) ”
.

Definition graham_scan_partial_solve_wit_11_pure_split_goal_2 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (hull: Z) (i: Z) (pivot_idx: Z)  `(Inhabited Point) (PreH1 : (pivot_idx <= INT_MAX)) (PreH2 : (n <= INT_MAX)) (PreH3 : ((point_x ((Znth 0 (point_swap (pts_l) (0) (pivot_idx)) inhabitant))) <= INT_MAX)) (PreH4 : ((point_y ((Znth 0 (point_swap (pts_l) (0) (pivot_idx)) inhabitant))) <= INT_MAX)) (PreH5 : (pivot_idx >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : ((point_x ((Znth 0 (point_swap (pts_l) (0) (pivot_idx)) inhabitant))) >= INT_MIN)) (PreH8 : ((point_y ((Znth 0 (point_swap (pts_l) (0) (pivot_idx)) inhabitant))) >= INT_MIN)) (PreH9 : (((@Zlength Point) (pts_l)) = n)) (PreH10 : (pivot_idx <> 0)) (PreH11 : (i >= n)) (PreH12 : (2 <= n)) (PreH13 : (0 <= n)) (PreH14 : (n <= 50000)) (PreH15 : (1 <= i)) (PreH16 : (i <= n)) (PreH17 : (0 <= pivot_idx)) (PreH18 : (pivot_idx < i)) (PreH19 : (point_leftmost_prefix pts_l pivot_idx i )) (PreH20 : (((@Zlength Point) (pts_l)) = n)) (PreH21 : (points_in_bound pts_l )),
  (PointArray.full pts n (point_swap (pts_l) (0) (pivot_idx)) )
  **  ((( &( "gy" ) )) # Int  |-> (point_y ((Znth 0 (point_swap (pts_l) (0) (pivot_idx)) inhabitant))))
  **  ((( &( "gx" ) )) # Int  |-> (point_x ((Znth 0 (point_swap (pts_l) (0) (pivot_idx)) inhabitant))))
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pivot_idx" ) )) # Int  |-> pivot_idx)
  **  (PointArray.undef_full hull n )
|--
  “ (points_in_bound (point_swap (pts_l) (0) (pivot_idx)) ) ”
.

Definition graham_scan_partial_solve_wit_11_pure_split_goal_3 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (hull: Z) (i: Z) (pivot_idx: Z)  `(Inhabited Point) (PreH1 : (pivot_idx <= INT_MAX)) (PreH2 : (n <= INT_MAX)) (PreH3 : ((point_x ((Znth 0 (point_swap (pts_l) (0) (pivot_idx)) inhabitant))) <= INT_MAX)) (PreH4 : ((point_y ((Znth 0 (point_swap (pts_l) (0) (pivot_idx)) inhabitant))) <= INT_MAX)) (PreH5 : (pivot_idx >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : ((point_x ((Znth 0 (point_swap (pts_l) (0) (pivot_idx)) inhabitant))) >= INT_MIN)) (PreH8 : ((point_y ((Znth 0 (point_swap (pts_l) (0) (pivot_idx)) inhabitant))) >= INT_MIN)) (PreH9 : (((@Zlength Point) (pts_l)) = n)) (PreH10 : (pivot_idx <> 0)) (PreH11 : (i >= n)) (PreH12 : (2 <= n)) (PreH13 : (0 <= n)) (PreH14 : (n <= 50000)) (PreH15 : (1 <= i)) (PreH16 : (i <= n)) (PreH17 : (0 <= pivot_idx)) (PreH18 : (pivot_idx < i)) (PreH19 : (point_leftmost_prefix pts_l pivot_idx i )) (PreH20 : (((@Zlength Point) (pts_l)) = n)) (PreH21 : (points_in_bound pts_l )),
  (PointArray.full pts n (point_swap (pts_l) (0) (pivot_idx)) )
  **  ((( &( "gy" ) )) # Int  |-> (point_y ((Znth 0 (point_swap (pts_l) (0) (pivot_idx)) inhabitant))))
  **  ((( &( "gx" ) )) # Int  |-> (point_x ((Znth 0 (point_swap (pts_l) (0) (pivot_idx)) inhabitant))))
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pivot_idx" ) )) # Int  |-> pivot_idx)
  **  (PointArray.undef_full hull n )
|--
  “ (point_in_bound (point_mk ((point_x ((Znth 0 (point_swap (pts_l) (0) (pivot_idx)) inhabitant)))) ((point_y ((Znth 0 (point_swap (pts_l) (0) (pivot_idx)) inhabitant))))) ) ”
.

Definition graham_scan_partial_solve_wit_11_pure_split_goal_4 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (hull: Z) (i: Z) (pivot_idx: Z)  `(Inhabited Point) (PreH1 : (pivot_idx <= INT_MAX)) (PreH2 : (n <= INT_MAX)) (PreH3 : ((point_x ((Znth 0 (point_swap (pts_l) (0) (pivot_idx)) inhabitant))) <= INT_MAX)) (PreH4 : ((point_y ((Znth 0 (point_swap (pts_l) (0) (pivot_idx)) inhabitant))) <= INT_MAX)) (PreH5 : (pivot_idx >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : ((point_x ((Znth 0 (point_swap (pts_l) (0) (pivot_idx)) inhabitant))) >= INT_MIN)) (PreH8 : ((point_y ((Znth 0 (point_swap (pts_l) (0) (pivot_idx)) inhabitant))) >= INT_MIN)) (PreH9 : (((@Zlength Point) (pts_l)) = n)) (PreH10 : (pivot_idx <> 0)) (PreH11 : (i >= n)) (PreH12 : (2 <= n)) (PreH13 : (0 <= n)) (PreH14 : (n <= 50000)) (PreH15 : (1 <= i)) (PreH16 : (i <= n)) (PreH17 : (0 <= pivot_idx)) (PreH18 : (pivot_idx < i)) (PreH19 : (point_leftmost_prefix pts_l pivot_idx i )) (PreH20 : (((@Zlength Point) (pts_l)) = n)) (PreH21 : (points_in_bound pts_l )),
  (PointArray.full pts n (point_swap (pts_l) (0) (pivot_idx)) )
  **  ((( &( "gy" ) )) # Int  |-> (point_y ((Znth 0 (point_swap (pts_l) (0) (pivot_idx)) inhabitant))))
  **  ((( &( "gx" ) )) # Int  |-> (point_x ((Znth 0 (point_swap (pts_l) (0) (pivot_idx)) inhabitant))))
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pivot_idx" ) )) # Int  |-> pivot_idx)
  **  (PointArray.undef_full hull n )
|--
  “ (leftmost (point_mk ((point_x ((Znth 0 (point_swap (pts_l) (0) (pivot_idx)) inhabitant)))) ((point_y ((Znth 0 (point_swap (pts_l) (0) (pivot_idx)) inhabitant))))) (point_swap (pts_l) (0) (pivot_idx)) ) ”
.

Definition graham_scan_partial_solve_wit_11_aux :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (hull: Z) (i: Z) (pivot_idx: Z)  `(Inhabited Point) (PreH1 : (((@Zlength Point) (pts_l)) = n)) (PreH2 : (pivot_idx <> 0)) (PreH3 : (i >= n)) (PreH4 : (2 <= n)) (PreH5 : (0 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= pivot_idx)) (PreH10 : (pivot_idx < i)) (PreH11 : (point_leftmost_prefix pts_l pivot_idx i )) (PreH12 : (((@Zlength Point) (pts_l)) = n)) (PreH13 : (points_in_bound pts_l )),
  (PointArray.full pts n (point_swap (pts_l) (0) (pivot_idx)) )
  **  (PointArray.undef_full hull n )
|--
  “ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= 1) ”
  &&  “ ((-1) <= (n - 1 )) ”
  &&  “ ((n - 1 ) < n) ”
  &&  “ (((@Zlength Point) ((point_swap (pts_l) (0) (pivot_idx)))) = n) ”
  &&  “ (points_in_bound (point_swap (pts_l) (0) (pivot_idx)) ) ”
  &&  “ (point_in_bound (point_mk ((point_x ((Znth 0 (point_swap (pts_l) (0) (pivot_idx)) inhabitant)))) ((point_y ((Znth 0 (point_swap (pts_l) (0) (pivot_idx)) inhabitant))))) ) ”
  &&  “ (leftmost (point_mk ((point_x ((Znth 0 (point_swap (pts_l) (0) (pivot_idx)) inhabitant)))) ((point_y ((Znth 0 (point_swap (pts_l) (0) (pivot_idx)) inhabitant))))) (point_swap (pts_l) (0) (pivot_idx)) ) ”
  &&  “ (((@Zlength Point) (pts_l)) = n) ”
  &&  “ (pivot_idx <> 0) ”
  &&  “ (i >= n) ”
  &&  “ (2 <= n) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= pivot_idx) ”
  &&  “ (pivot_idx < i) ”
  &&  “ (point_leftmost_prefix pts_l pivot_idx i ) ”
  &&  “ (((@Zlength Point) (pts_l)) = n) ”
  &&  “ (points_in_bound pts_l ) ”
  &&  (PointArray.full pts n (point_swap (pts_l) (0) (pivot_idx)) )
  **  (PointArray.undef_full hull n )
.

Definition graham_scan_partial_solve_wit_11 := graham_scan_partial_solve_wit_11_pure -> graham_scan_partial_solve_wit_11_aux.

Definition graham_scan_partial_solve_wit_12_pure :=
(
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (hull: Z) (i: Z) (pivot_idx: Z)  `(Inhabited Point) (PreH1 : (pivot_idx = 0)) (PreH2 : (i >= n)) (PreH3 : (2 <= n)) (PreH4 : (0 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= pivot_idx)) (PreH9 : (pivot_idx < i)) (PreH10 : (point_leftmost_prefix pts_l pivot_idx i )) (PreH11 : (((@Zlength Point) (pts_l)) = n)) (PreH12 : (points_in_bound pts_l )),
  (PointArray.full pts n pts_l )
  **  ((( &( "gy" ) )) # Int  |-> (point_y ((Znth 0 pts_l inhabitant))))
  **  ((( &( "gx" ) )) # Int  |-> (point_x ((Znth 0 pts_l inhabitant))))
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pivot_idx" ) )) # Int  |-> pivot_idx)
  **  (PointArray.undef_full hull n )
|--
  “ (leftmost (point_mk ((point_x ((Znth 0 pts_l inhabitant)))) ((point_y ((Znth 0 pts_l inhabitant))))) pts_l ) ”
  &&  “ (point_in_bound (point_mk ((point_x ((Znth 0 pts_l inhabitant)))) ((point_y ((Znth 0 pts_l inhabitant))))) ) ”
) \/
(
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (hull: Z) (i: Z) (pivot_idx: Z)  `(Inhabited Point) (PreH1 : (pivot_idx <= INT_MAX)) (PreH2 : (n <= INT_MAX)) (PreH3 : ((point_x ((Znth 0 pts_l inhabitant))) <= INT_MAX)) (PreH4 : ((point_y ((Znth 0 pts_l inhabitant))) <= INT_MAX)) (PreH5 : (pivot_idx >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : ((point_x ((Znth 0 pts_l inhabitant))) >= INT_MIN)) (PreH8 : ((point_y ((Znth 0 pts_l inhabitant))) >= INT_MIN)) (PreH9 : (pivot_idx = 0)) (PreH10 : (i >= n)) (PreH11 : (2 <= n)) (PreH12 : (0 <= n)) (PreH13 : (n <= 50000)) (PreH14 : (1 <= i)) (PreH15 : (i <= n)) (PreH16 : (0 <= pivot_idx)) (PreH17 : (pivot_idx < i)) (PreH18 : (point_leftmost_prefix pts_l pivot_idx i )) (PreH19 : (((@Zlength Point) (pts_l)) = n)) (PreH20 : (points_in_bound pts_l )),
  (PointArray.full pts n pts_l )
  **  ((( &( "gy" ) )) # Int  |-> (point_y ((Znth 0 pts_l inhabitant))))
  **  ((( &( "gx" ) )) # Int  |-> (point_x ((Znth 0 pts_l inhabitant))))
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pivot_idx" ) )) # Int  |-> pivot_idx)
  **  (PointArray.undef_full hull n )
|--
  “ (point_in_bound (point_mk ((point_x ((Znth 0 pts_l inhabitant)))) ((point_y ((Znth 0 pts_l inhabitant))))) ) ”
  &&  “ (leftmost (point_mk ((point_x ((Znth 0 pts_l inhabitant)))) ((point_y ((Znth 0 pts_l inhabitant))))) pts_l ) ”
).

Definition graham_scan_partial_solve_wit_12_pure_split_goal_1 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (hull: Z) (i: Z) (pivot_idx: Z)  `(Inhabited Point) (PreH1 : (pivot_idx <= INT_MAX)) (PreH2 : (n <= INT_MAX)) (PreH3 : ((point_x ((Znth 0 pts_l inhabitant))) <= INT_MAX)) (PreH4 : ((point_y ((Znth 0 pts_l inhabitant))) <= INT_MAX)) (PreH5 : (pivot_idx >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : ((point_x ((Znth 0 pts_l inhabitant))) >= INT_MIN)) (PreH8 : ((point_y ((Znth 0 pts_l inhabitant))) >= INT_MIN)) (PreH9 : (pivot_idx = 0)) (PreH10 : (i >= n)) (PreH11 : (2 <= n)) (PreH12 : (0 <= n)) (PreH13 : (n <= 50000)) (PreH14 : (1 <= i)) (PreH15 : (i <= n)) (PreH16 : (0 <= pivot_idx)) (PreH17 : (pivot_idx < i)) (PreH18 : (point_leftmost_prefix pts_l pivot_idx i )) (PreH19 : (((@Zlength Point) (pts_l)) = n)) (PreH20 : (points_in_bound pts_l )),
  (PointArray.full pts n pts_l )
  **  ((( &( "gy" ) )) # Int  |-> (point_y ((Znth 0 pts_l inhabitant))))
  **  ((( &( "gx" ) )) # Int  |-> (point_x ((Znth 0 pts_l inhabitant))))
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pivot_idx" ) )) # Int  |-> pivot_idx)
  **  (PointArray.undef_full hull n )
|--
  “ (point_in_bound (point_mk ((point_x ((Znth 0 pts_l inhabitant)))) ((point_y ((Znth 0 pts_l inhabitant))))) ) ”
.

Definition graham_scan_partial_solve_wit_12_pure_split_goal_2 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (hull: Z) (i: Z) (pivot_idx: Z)  `(Inhabited Point) (PreH1 : (pivot_idx <= INT_MAX)) (PreH2 : (n <= INT_MAX)) (PreH3 : ((point_x ((Znth 0 pts_l inhabitant))) <= INT_MAX)) (PreH4 : ((point_y ((Znth 0 pts_l inhabitant))) <= INT_MAX)) (PreH5 : (pivot_idx >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : ((point_x ((Znth 0 pts_l inhabitant))) >= INT_MIN)) (PreH8 : ((point_y ((Znth 0 pts_l inhabitant))) >= INT_MIN)) (PreH9 : (pivot_idx = 0)) (PreH10 : (i >= n)) (PreH11 : (2 <= n)) (PreH12 : (0 <= n)) (PreH13 : (n <= 50000)) (PreH14 : (1 <= i)) (PreH15 : (i <= n)) (PreH16 : (0 <= pivot_idx)) (PreH17 : (pivot_idx < i)) (PreH18 : (point_leftmost_prefix pts_l pivot_idx i )) (PreH19 : (((@Zlength Point) (pts_l)) = n)) (PreH20 : (points_in_bound pts_l )),
  (PointArray.full pts n pts_l )
  **  ((( &( "gy" ) )) # Int  |-> (point_y ((Znth 0 pts_l inhabitant))))
  **  ((( &( "gx" ) )) # Int  |-> (point_x ((Znth 0 pts_l inhabitant))))
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pivot_idx" ) )) # Int  |-> pivot_idx)
  **  (PointArray.undef_full hull n )
|--
  “ (leftmost (point_mk ((point_x ((Znth 0 pts_l inhabitant)))) ((point_y ((Znth 0 pts_l inhabitant))))) pts_l ) ”
.

Definition graham_scan_partial_solve_wit_12_aux :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (hull: Z) (i: Z) (pivot_idx: Z)  `(Inhabited Point) (PreH1 : (pivot_idx = 0)) (PreH2 : (i >= n)) (PreH3 : (2 <= n)) (PreH4 : (0 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= pivot_idx)) (PreH9 : (pivot_idx < i)) (PreH10 : (point_leftmost_prefix pts_l pivot_idx i )) (PreH11 : (((@Zlength Point) (pts_l)) = n)) (PreH12 : (points_in_bound pts_l )),
  (PointArray.full pts n pts_l )
  **  (PointArray.undef_full hull n )
|--
  “ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= 1) ”
  &&  “ ((-1) <= (n - 1 )) ”
  &&  “ ((n - 1 ) < n) ”
  &&  “ (((@Zlength Point) (pts_l)) = n) ”
  &&  “ (points_in_bound pts_l ) ”
  &&  “ (point_in_bound (point_mk ((point_x ((Znth 0 pts_l inhabitant)))) ((point_y ((Znth 0 pts_l inhabitant))))) ) ”
  &&  “ (leftmost (point_mk ((point_x ((Znth 0 pts_l inhabitant)))) ((point_y ((Znth 0 pts_l inhabitant))))) pts_l ) ”
  &&  “ (pivot_idx = 0) ”
  &&  “ (i >= n) ”
  &&  “ (2 <= n) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= pivot_idx) ”
  &&  “ (pivot_idx < i) ”
  &&  “ (point_leftmost_prefix pts_l pivot_idx i ) ”
  &&  “ (((@Zlength Point) (pts_l)) = n) ”
  &&  “ (points_in_bound pts_l ) ”
  &&  (PointArray.full pts n pts_l )
  **  (PointArray.undef_full hull n )
.

Definition graham_scan_partial_solve_wit_12 := graham_scan_partial_solve_wit_12_pure -> graham_scan_partial_solve_wit_12_aux.

Definition graham_scan_partial_solve_wit_13 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (hull: Z) (pts_pivot: (@list Point)) (pts_sorted: (@list Point)) (tail_sorted: (@list Point)) (pivot0: Point) (tail: Z) (gy: Z) (gx: Z) (pivot_idx: Z)  `(Inhabited Point) (PreH1 : (tail = (pts + (1 * sizeof( "Point" ))))) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (pivot0 = (point_mk (gx) (gy)))) (PreH5 : (pts_pivot = (point_swap (pts_l) (0) (pivot_idx)))) (PreH6 : (((@Zlength Point) (pts_sorted)) = n)) (PreH7 : (((@Zlength Point) (tail_sorted)) = (n - 1 ))) (PreH8 : (tail_sorted = ((@sublist Point) (1) (n) (pts_sorted)))) (PreH9 : (points_in_bound pts_sorted )) (PreH10 : (points_in_bound tail_sorted )) (PreH11 : (point_in_bound pivot0 )) (PreH12 : (point_leftmost_prefix pts_l pivot_idx n )) (PreH13 : (leftmost pivot0 pts_sorted )) (PreH14 : (point_permutation pts_pivot pts_sorted )) (PreH15 : (point_sorted_range (point_mk (gx) (gy)) pts_sorted 1 (n - 1 ) )) (PreH16 : (point_polar_sorted pivot0 tail_sorted )) (PreH17 : (leftmost pivot0 ((@rev Point) (tail_sorted)) )) (PreH18 : (((Znth 0 pts_sorted inhabitant).(x) ) = gx)) (PreH19 : (((Znth 0 pts_sorted inhabitant).(y) ) = gy)),
  (store_point pts pivot0 )
  **  (PointArray.full tail (n - 1 ) tail_sorted )
  **  (PointArray.undef_full hull ((n - 1 ) + 1 ) )
|--
  “ (1 <= (n - 1 )) ”
  &&  “ ((n - 1 ) < INT_MAX) ”
  &&  “ ((n - 1 ) = ((@Zlength Point) (tail_sorted))) ”
  &&  “ (point_polar_sorted pivot0 tail_sorted ) ”
  &&  “ (leftmost pivot0 ((@rev Point) (tail_sorted)) ) ”
  &&  “ (point_in_bound pivot0 ) ”
  &&  “ (points_in_bound tail_sorted ) ”
  &&  “ (tail = (pts + (1 * sizeof( "Point" )))) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (pivot0 = (point_mk (gx) (gy))) ”
  &&  “ (pts_pivot = (point_swap (pts_l) (0) (pivot_idx))) ”
  &&  “ (((@Zlength Point) (pts_sorted)) = n) ”
  &&  “ (((@Zlength Point) (tail_sorted)) = (n - 1 )) ”
  &&  “ (tail_sorted = ((@sublist Point) (1) (n) (pts_sorted))) ”
  &&  “ (points_in_bound pts_sorted ) ”
  &&  “ (points_in_bound tail_sorted ) ”
  &&  “ (point_in_bound pivot0 ) ”
  &&  “ (point_leftmost_prefix pts_l pivot_idx n ) ”
  &&  “ (leftmost pivot0 pts_sorted ) ”
  &&  “ (point_permutation pts_pivot pts_sorted ) ”
  &&  “ (point_sorted_range (point_mk (gx) (gy)) pts_sorted 1 (n - 1 ) ) ”
  &&  “ (point_polar_sorted pivot0 tail_sorted ) ”
  &&  “ (leftmost pivot0 ((@rev Point) (tail_sorted)) ) ”
  &&  “ (((Znth 0 pts_sorted inhabitant).(x) ) = gx) ”
  &&  “ (((Znth 0 pts_sorted inhabitant).(y) ) = gy) ”
  &&  (store_point pts pivot0 )
  **  (PointArray.full tail (n - 1 ) tail_sorted )
  **  (PointArray.undef_full hull ((n - 1 ) + 1 ) )
.

(* Shallow FunAssertion specs for build_hull_from_sorted_tail. *)
Definition build_hull_from_sorted_tail_sig : FuncSig := ([ * struct "Point";  * struct "Point"; i32;  * struct "Point"], i32)%ctype.

Definition build_hull_from_sorted_tail_low_level_spec : naive_C_Rules.Spec build_hull_from_sorted_tail_sig :=
  fun F =>
ALL (pivot0: Point),
ALL (l: (@list Point)),
ALL (X: (unit -> ((@list Point) -> Prop))),
HoareFun ([ * struct "Point";  * struct "Point"; i32;  * struct "Point"], i32)%ctype
  (fun '((_ as pivot), ((_ as sorted_tail), ((_ as tail_n), (_ as hull)))) =>
  (“ (1 <= tail_n) ”
  &&  “ (tail_n < INT_MAX) ”
  &&  “ (tail_n = ((@Zlength Point) (l))) ”
  &&  “ (point_polar_sorted pivot0 l ) ”
  &&  “ (leftmost pivot0 ((@rev Point) (l)) ) ”
  &&  “ (point_in_bound pivot0 ) ”
  &&  “ (points_in_bound l ) ”
  &&  “ ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (empty_point_stack)) (build_hull (pivot0) (l)) X ) ”
  &&  (store_point pivot pivot0 )
  **  (PointArray.full sorted_tail tail_n l )
  **  (PointArray.undef_full hull (tail_n + 1 ) )))
  (fun '((_ as pivot), ((_ as sorted_tail), ((_ as tail_n), (_ as hull)))) retval =>
  (EX (stk: (@list Point)) ,
  “ (retval = ((@Zlength Point) (((@rev Point) (stk))))) ”
  &&  “ (point_in_bound pivot0 ) ”
  &&  “ (points_in_bound l ) ”
  &&  “ (points_in_bound ((@rev Point) (stk)) ) ”
  &&  “ ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) ((@Monad.ret ( StateRelMonad.M  (@list Point)) _ unit) (tt)) X ) ”
  &&  (store_point pivot pivot0 )
  **  (PointArray.full sorted_tail tail_n l )
  **  (PointArray.seg hull 0 retval ((@rev Point) (stk)) )
  **  (PointArray.undef_seg hull retval (tail_n + 1 ) )))
  F.

Definition build_hull_from_sorted_tail_high_level_spec : naive_C_Rules.Spec build_hull_from_sorted_tail_sig :=
  fun F =>
ALL (pivot0: Point),
ALL (l: (@list Point)),
HoareFun ([ * struct "Point";  * struct "Point"; i32;  * struct "Point"], i32)%ctype
  (fun '((_ as pivot), ((_ as sorted_tail), ((_ as tail_n), (_ as hull)))) =>
  (“ (1 <= tail_n) ”
  &&  “ (tail_n < INT_MAX) ”
  &&  “ (tail_n = ((@Zlength Point) (l))) ”
  &&  “ (point_polar_sorted pivot0 l ) ”
  &&  “ (leftmost pivot0 ((@rev Point) (l)) ) ”
  &&  “ (point_in_bound pivot0 ) ”
  &&  “ (points_in_bound l ) ”
  &&  (store_point pivot pivot0 )
  **  (PointArray.full sorted_tail tail_n l )
  **  (PointArray.undef_full hull (tail_n + 1 ) )))
  (fun '((_ as pivot), ((_ as sorted_tail), ((_ as tail_n), (_ as hull)))) retval =>
  (EX (hull_out: (@list Point)) ,
  “ (retval = ((@Zlength Point) (hull_out))) ”
  &&  “ (point_in_bound pivot0 ) ”
  &&  “ (points_in_bound l ) ”
  &&  “ (is_convex_hull ((@cons Point) (pivot0) (l)) hull_out ) ”
  &&  (store_point pivot pivot0 )
  **  (PointArray.full sorted_tail tail_n l )
  **  (PointArray.seg hull 0 retval hull_out )
  **  (PointArray.undef_seg hull retval (tail_n + 1 ) )))
  F.

Definition build_hull_from_sorted_tail_low_level_spec_entail_high_level_spec :=
forall (pivot0: Point) (l: (@list Point)) (pivot: Z) (sorted_tail: Z) (tail_n: Z) (hull: Z) ,
  (“ (1 <= tail_n) ”
  &&  “ (tail_n < INT_MAX) ”
  &&  “ (tail_n = ((@Zlength Point) (l))) ”
  &&  “ (point_polar_sorted pivot0 l ) ”
  &&  “ (leftmost pivot0 ((@rev Point) (l)) ) ”
  &&  “ (point_in_bound pivot0 ) ”
  &&  “ (points_in_bound l ) ”
  &&  (store_point pivot pivot0 )
  **  (PointArray.full sorted_tail tail_n l )
  **  (PointArray.undef_full hull (tail_n + 1 ) ))
|--
EX (pivot0_2: Point) (l_2: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) ,
  (“ (1 <= tail_n) ”
  &&  “ (tail_n < INT_MAX) ”
  &&  “ (tail_n = ((@Zlength Point) (l_2))) ”
  &&  “ (point_polar_sorted pivot0_2 l_2 ) ”
  &&  “ (leftmost pivot0_2 ((@rev Point) (l_2)) ) ”
  &&  “ (point_in_bound pivot0_2 ) ”
  &&  “ (points_in_bound l_2 ) ”
  &&  “ ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (empty_point_stack)) (build_hull (pivot0_2) (l_2)) X ) ”
  &&  (store_point pivot pivot0_2 )
  **  (PointArray.full sorted_tail tail_n l_2 )
  **  (PointArray.undef_full hull (tail_n + 1 ) ))
  **
  (ALL (retval: Z),
  (EX (stk: (@list Point)) ,
  “ (retval = ((@Zlength Point) (((@rev Point) (stk))))) ”
  &&  “ (point_in_bound pivot0_2 ) ”
  &&  “ (points_in_bound l_2 ) ”
  &&  “ (points_in_bound ((@rev Point) (stk)) ) ”
  &&  “ ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) ((@Monad.ret ( StateRelMonad.M  (@list Point)) _ unit) (tt)) X ) ”
  &&  (store_point pivot pivot0_2 )
  **  (PointArray.full sorted_tail tail_n l_2 )
  **  (PointArray.seg hull 0 retval ((@rev Point) (stk)) )
  **  (PointArray.undef_seg hull retval (tail_n + 1 ) ))
  -*
  (EX (hull_out: (@list Point)) ,
  “ (retval = ((@Zlength Point) (hull_out))) ”
  &&  “ (point_in_bound pivot0 ) ”
  &&  “ (points_in_bound l ) ”
  &&  “ (is_convex_hull ((@cons Point) (pivot0) (l)) hull_out ) ”
  &&  (store_point pivot pivot0 )
  **  (PointArray.full sorted_tail tail_n l )
  **  (PointArray.seg hull 0 retval hull_out )
  **  (PointArray.undef_seg hull retval (tail_n + 1 ) )))
.

Module Type VC_Correct.

Include point_array_Strategy_Correct.
Include safeexec_Strategy_Correct.

Axiom proof_of_leftdown_safety_wit_1 : leftdown_safety_wit_1.
Axiom proof_of_leftdown_safety_wit_2 : leftdown_safety_wit_2.
Axiom proof_of_leftdown_safety_wit_3 : leftdown_safety_wit_3.
Axiom proof_of_leftdown_safety_wit_4 : leftdown_safety_wit_4.
Axiom proof_of_leftdown_safety_wit_5 : leftdown_safety_wit_5.
Axiom proof_of_leftdown_safety_wit_6 : leftdown_safety_wit_6.
Axiom proof_of_leftdown_safety_wit_7 : leftdown_safety_wit_7.
Axiom proof_of_leftdown_entail_wit_1 : leftdown_entail_wit_1.
Axiom proof_of_leftdown_return_wit_1 : leftdown_return_wit_1.
Axiom proof_of_leftdown_return_wit_2 : leftdown_return_wit_2.
Axiom proof_of_leftdown_return_wit_3 : leftdown_return_wit_3.
Axiom proof_of_leftdown_return_wit_4 : leftdown_return_wit_4.
Axiom proof_of_leftdown_return_wit_5 : leftdown_return_wit_5.
Axiom proof_of_cross_prod_safety_wit_1 : cross_prod_safety_wit_1.
Axiom proof_of_cross_prod_safety_wit_2 : cross_prod_safety_wit_2.
Axiom proof_of_cross_prod_safety_wit_3 : cross_prod_safety_wit_3.
Axiom proof_of_cross_prod_safety_wit_4 : cross_prod_safety_wit_4.
Axiom proof_of_cross_prod_safety_wit_5 : cross_prod_safety_wit_5.
Axiom proof_of_cross_prod_safety_wit_6 : cross_prod_safety_wit_6.
Axiom proof_of_cross_prod_safety_wit_7 : cross_prod_safety_wit_7.
Axiom proof_of_cross_prod_entail_wit_1 : cross_prod_entail_wit_1.
Axiom proof_of_cross_prod_return_wit_1 : cross_prod_return_wit_1.
Axiom proof_of_dot_prod_safety_wit_1 : dot_prod_safety_wit_1.
Axiom proof_of_dot_prod_safety_wit_2 : dot_prod_safety_wit_2.
Axiom proof_of_dot_prod_safety_wit_3 : dot_prod_safety_wit_3.
Axiom proof_of_dot_prod_safety_wit_4 : dot_prod_safety_wit_4.
Axiom proof_of_dot_prod_safety_wit_5 : dot_prod_safety_wit_5.
Axiom proof_of_dot_prod_safety_wit_6 : dot_prod_safety_wit_6.
Axiom proof_of_dot_prod_safety_wit_7 : dot_prod_safety_wit_7.
Axiom proof_of_dot_prod_entail_wit_1 : dot_prod_entail_wit_1.
Axiom proof_of_dot_prod_return_wit_1 : dot_prod_return_wit_1.
Axiom proof_of_cmp_polar_safety_wit_1 : cmp_polar_safety_wit_1.
Axiom proof_of_cmp_polar_safety_wit_2 : cmp_polar_safety_wit_2.
Axiom proof_of_cmp_polar_safety_wit_3 : cmp_polar_safety_wit_3.
Axiom proof_of_cmp_polar_safety_wit_4 : cmp_polar_safety_wit_4.
Axiom proof_of_cmp_polar_safety_wit_5 : cmp_polar_safety_wit_5.
Axiom proof_of_cmp_polar_safety_wit_6 : cmp_polar_safety_wit_6.
Axiom proof_of_cmp_polar_safety_wit_7 : cmp_polar_safety_wit_7.
Axiom proof_of_cmp_polar_safety_wit_8 : cmp_polar_safety_wit_8.
Axiom proof_of_cmp_polar_safety_wit_9 : cmp_polar_safety_wit_9.
Axiom proof_of_cmp_polar_safety_wit_10 : cmp_polar_safety_wit_10.
Axiom proof_of_cmp_polar_safety_wit_11 : cmp_polar_safety_wit_11.
Axiom proof_of_cmp_polar_safety_wit_12 : cmp_polar_safety_wit_12.
Axiom proof_of_cmp_polar_safety_wit_13 : cmp_polar_safety_wit_13.
Axiom proof_of_cmp_polar_safety_wit_14 : cmp_polar_safety_wit_14.
Axiom proof_of_cmp_polar_safety_wit_15 : cmp_polar_safety_wit_15.
Axiom proof_of_cmp_polar_safety_wit_16 : cmp_polar_safety_wit_16.
Axiom proof_of_cmp_polar_safety_wit_17 : cmp_polar_safety_wit_17.
Axiom proof_of_cmp_polar_entail_wit_1 : cmp_polar_entail_wit_1.
Axiom proof_of_cmp_polar_entail_wit_2 : cmp_polar_entail_wit_2.
Axiom proof_of_cmp_polar_entail_wit_3 : cmp_polar_entail_wit_3.
Axiom proof_of_cmp_polar_return_wit_1 : cmp_polar_return_wit_1.
Axiom proof_of_cmp_polar_return_wit_2 : cmp_polar_return_wit_2.
Axiom proof_of_cmp_polar_return_wit_3 : cmp_polar_return_wit_3.
Axiom proof_of_cmp_polar_return_wit_4 : cmp_polar_return_wit_4.
Axiom proof_of_cmp_polar_return_wit_5 : cmp_polar_return_wit_5.
Axiom proof_of_cmp_polar_partial_solve_wit_1_pure : cmp_polar_partial_solve_wit_1_pure.
Axiom proof_of_cmp_polar_partial_solve_wit_1 : cmp_polar_partial_solve_wit_1.
Axiom proof_of_cmp_polar_partial_solve_wit_2 : cmp_polar_partial_solve_wit_2.
Axiom proof_of_build_hull_from_sorted_tail_safety_wit_1 : build_hull_from_sorted_tail_safety_wit_1.
Axiom proof_of_build_hull_from_sorted_tail_safety_wit_2 : build_hull_from_sorted_tail_safety_wit_2.
Axiom proof_of_build_hull_from_sorted_tail_safety_wit_3 : build_hull_from_sorted_tail_safety_wit_3.
Axiom proof_of_build_hull_from_sorted_tail_safety_wit_4 : build_hull_from_sorted_tail_safety_wit_4.
Axiom proof_of_build_hull_from_sorted_tail_safety_wit_5 : build_hull_from_sorted_tail_safety_wit_5.
Axiom proof_of_build_hull_from_sorted_tail_safety_wit_6 : build_hull_from_sorted_tail_safety_wit_6.
Axiom proof_of_build_hull_from_sorted_tail_safety_wit_7 : build_hull_from_sorted_tail_safety_wit_7.
Axiom proof_of_build_hull_from_sorted_tail_safety_wit_8 : build_hull_from_sorted_tail_safety_wit_8.
Axiom proof_of_build_hull_from_sorted_tail_safety_wit_9 : build_hull_from_sorted_tail_safety_wit_9.
Axiom proof_of_build_hull_from_sorted_tail_safety_wit_10 : build_hull_from_sorted_tail_safety_wit_10.
Axiom proof_of_build_hull_from_sorted_tail_safety_wit_11 : build_hull_from_sorted_tail_safety_wit_11.
Axiom proof_of_build_hull_from_sorted_tail_safety_wit_12 : build_hull_from_sorted_tail_safety_wit_12.
Axiom proof_of_build_hull_from_sorted_tail_safety_wit_13 : build_hull_from_sorted_tail_safety_wit_13.
Axiom proof_of_build_hull_from_sorted_tail_safety_wit_14 : build_hull_from_sorted_tail_safety_wit_14.
Axiom proof_of_build_hull_from_sorted_tail_safety_wit_15 : build_hull_from_sorted_tail_safety_wit_15.
Axiom proof_of_build_hull_from_sorted_tail_safety_wit_16 : build_hull_from_sorted_tail_safety_wit_16.
Axiom proof_of_build_hull_from_sorted_tail_safety_wit_17 : build_hull_from_sorted_tail_safety_wit_17.
Axiom proof_of_build_hull_from_sorted_tail_safety_wit_18 : build_hull_from_sorted_tail_safety_wit_18.
Axiom proof_of_build_hull_from_sorted_tail_safety_wit_19 : build_hull_from_sorted_tail_safety_wit_19.
Axiom proof_of_build_hull_from_sorted_tail_safety_wit_20 : build_hull_from_sorted_tail_safety_wit_20.
Axiom proof_of_build_hull_from_sorted_tail_safety_wit_21 : build_hull_from_sorted_tail_safety_wit_21.
Axiom proof_of_build_hull_from_sorted_tail_safety_wit_22 : build_hull_from_sorted_tail_safety_wit_22.
Axiom proof_of_build_hull_from_sorted_tail_entail_wit_1 : build_hull_from_sorted_tail_entail_wit_1.
Axiom proof_of_build_hull_from_sorted_tail_entail_wit_2 : build_hull_from_sorted_tail_entail_wit_2.
Axiom proof_of_build_hull_from_sorted_tail_entail_wit_3 : build_hull_from_sorted_tail_entail_wit_3.
Axiom proof_of_build_hull_from_sorted_tail_entail_wit_4_1 : build_hull_from_sorted_tail_entail_wit_4_1.
Axiom proof_of_build_hull_from_sorted_tail_entail_wit_4_2 : build_hull_from_sorted_tail_entail_wit_4_2.
Axiom proof_of_build_hull_from_sorted_tail_return_wit_1 : build_hull_from_sorted_tail_return_wit_1.
Axiom proof_of_build_hull_from_sorted_tail_partial_solve_wit_1 : build_hull_from_sorted_tail_partial_solve_wit_1.
Axiom proof_of_build_hull_from_sorted_tail_partial_solve_wit_2 : build_hull_from_sorted_tail_partial_solve_wit_2.
Axiom proof_of_build_hull_from_sorted_tail_partial_solve_wit_3 : build_hull_from_sorted_tail_partial_solve_wit_3.
Axiom proof_of_build_hull_from_sorted_tail_partial_solve_wit_4 : build_hull_from_sorted_tail_partial_solve_wit_4.
Axiom proof_of_build_hull_from_sorted_tail_partial_solve_wit_5 : build_hull_from_sorted_tail_partial_solve_wit_5.
Axiom proof_of_build_hull_from_sorted_tail_partial_solve_wit_6 : build_hull_from_sorted_tail_partial_solve_wit_6.
Axiom proof_of_build_hull_from_sorted_tail_partial_solve_wit_7 : build_hull_from_sorted_tail_partial_solve_wit_7.
Axiom proof_of_build_hull_from_sorted_tail_partial_solve_wit_8 : build_hull_from_sorted_tail_partial_solve_wit_8.
Axiom proof_of_build_hull_from_sorted_tail_partial_solve_wit_9_pure : build_hull_from_sorted_tail_partial_solve_wit_9_pure.
Axiom proof_of_build_hull_from_sorted_tail_partial_solve_wit_9 : build_hull_from_sorted_tail_partial_solve_wit_9.
Axiom proof_of_build_hull_from_sorted_tail_partial_solve_wit_10 : build_hull_from_sorted_tail_partial_solve_wit_10.
Axiom proof_of_build_hull_from_sorted_tail_partial_solve_wit_11 : build_hull_from_sorted_tail_partial_solve_wit_11.
Axiom proof_of_build_hull_from_sorted_tail_partial_solve_wit_12 : build_hull_from_sorted_tail_partial_solve_wit_12.
Axiom proof_of_build_hull_from_sorted_tail_partial_solve_wit_13 : build_hull_from_sorted_tail_partial_solve_wit_13.
Axiom proof_of_build_hull_from_sorted_tail_partial_solve_wit_14 : build_hull_from_sorted_tail_partial_solve_wit_14.
Axiom proof_of_build_hull_from_sorted_tail_partial_solve_wit_15 : build_hull_from_sorted_tail_partial_solve_wit_15.
Axiom proof_of_swap_points_return_wit_1 : swap_points_return_wit_1.
Axiom proof_of_swap_points_partial_solve_wit_1 : swap_points_partial_solve_wit_1.
Axiom proof_of_swap_points_partial_solve_wit_2 : swap_points_partial_solve_wit_2.
Axiom proof_of_swap_points_partial_solve_wit_3 : swap_points_partial_solve_wit_3.
Axiom proof_of_swap_points_partial_solve_wit_4 : swap_points_partial_solve_wit_4.
Axiom proof_of_swap_points_partial_solve_wit_5 : swap_points_partial_solve_wit_5.
Axiom proof_of_swap_points_partial_solve_wit_6 : swap_points_partial_solve_wit_6.
Axiom proof_of_swap_points_partial_solve_wit_7 : swap_points_partial_solve_wit_7.
Axiom proof_of_swap_points_partial_solve_wit_8 : swap_points_partial_solve_wit_8.
Axiom proof_of_partition_polar_points_safety_wit_1 : partition_polar_points_safety_wit_1.
Axiom proof_of_partition_polar_points_safety_wit_2 : partition_polar_points_safety_wit_2.
Axiom proof_of_partition_polar_points_safety_wit_3 : partition_polar_points_safety_wit_3.
Axiom proof_of_partition_polar_points_safety_wit_4 : partition_polar_points_safety_wit_4.
Axiom proof_of_partition_polar_points_safety_wit_5 : partition_polar_points_safety_wit_5.
Axiom proof_of_partition_polar_points_safety_wit_6 : partition_polar_points_safety_wit_6.
Axiom proof_of_partition_polar_points_safety_wit_7 : partition_polar_points_safety_wit_7.
Axiom proof_of_partition_polar_points_safety_wit_8 : partition_polar_points_safety_wit_8.
Axiom proof_of_partition_polar_points_safety_wit_9 : partition_polar_points_safety_wit_9.
Axiom proof_of_partition_polar_points_safety_wit_10 : partition_polar_points_safety_wit_10.
Axiom proof_of_partition_polar_points_safety_wit_11 : partition_polar_points_safety_wit_11.
Axiom proof_of_partition_polar_points_safety_wit_12 : partition_polar_points_safety_wit_12.
Axiom proof_of_partition_polar_points_safety_wit_13 : partition_polar_points_safety_wit_13.
Axiom proof_of_partition_polar_points_safety_wit_14 : partition_polar_points_safety_wit_14.
Axiom proof_of_partition_polar_points_safety_wit_15 : partition_polar_points_safety_wit_15.
Axiom proof_of_partition_polar_points_safety_wit_16 : partition_polar_points_safety_wit_16.
Axiom proof_of_partition_polar_points_safety_wit_17 : partition_polar_points_safety_wit_17.
Axiom proof_of_partition_polar_points_safety_wit_18 : partition_polar_points_safety_wit_18.
Axiom proof_of_partition_polar_points_safety_wit_19 : partition_polar_points_safety_wit_19.
Axiom proof_of_partition_polar_points_entail_wit_1 : partition_polar_points_entail_wit_1.
Axiom proof_of_partition_polar_points_entail_wit_2_1 : partition_polar_points_entail_wit_2_1.
Axiom proof_of_partition_polar_points_entail_wit_2_2 : partition_polar_points_entail_wit_2_2.
Axiom proof_of_partition_polar_points_entail_wit_2_3 : partition_polar_points_entail_wit_2_3.
Axiom proof_of_partition_polar_points_return_wit_1 : partition_polar_points_return_wit_1.
Axiom proof_of_partition_polar_points_return_wit_2 : partition_polar_points_return_wit_2.
Axiom proof_of_partition_polar_points_partial_solve_wit_1 : partition_polar_points_partial_solve_wit_1.
Axiom proof_of_partition_polar_points_partial_solve_wit_2 : partition_polar_points_partial_solve_wit_2.
Axiom proof_of_partition_polar_points_partial_solve_wit_3 : partition_polar_points_partial_solve_wit_3.
Axiom proof_of_partition_polar_points_partial_solve_wit_4 : partition_polar_points_partial_solve_wit_4.
Axiom proof_of_partition_polar_points_partial_solve_wit_5_pure : partition_polar_points_partial_solve_wit_5_pure.
Axiom proof_of_partition_polar_points_partial_solve_wit_5 : partition_polar_points_partial_solve_wit_5.
Axiom proof_of_partition_polar_points_partial_solve_wit_6 : partition_polar_points_partial_solve_wit_6.
Axiom proof_of_partition_polar_points_partial_solve_wit_7 : partition_polar_points_partial_solve_wit_7.
Axiom proof_of_quicksort_polar_points_safety_wit_1 : quicksort_polar_points_safety_wit_1.
Axiom proof_of_quicksort_polar_points_safety_wit_2 : quicksort_polar_points_safety_wit_2.
Axiom proof_of_quicksort_polar_points_safety_wit_3 : quicksort_polar_points_safety_wit_3.
Axiom proof_of_quicksort_polar_points_safety_wit_4 : quicksort_polar_points_safety_wit_4.
Axiom proof_of_quicksort_polar_points_safety_wit_5 : quicksort_polar_points_safety_wit_5.
Axiom proof_of_quicksort_polar_points_safety_wit_6 : quicksort_polar_points_safety_wit_6.
Axiom proof_of_quicksort_polar_points_safety_wit_7 : quicksort_polar_points_safety_wit_7.
Axiom proof_of_quicksort_polar_points_return_wit_1 : quicksort_polar_points_return_wit_1.
Axiom proof_of_quicksort_polar_points_return_wit_2 : quicksort_polar_points_return_wit_2.
Axiom proof_of_quicksort_polar_points_return_wit_3 : quicksort_polar_points_return_wit_3.
Axiom proof_of_quicksort_polar_points_return_wit_4 : quicksort_polar_points_return_wit_4.
Axiom proof_of_quicksort_polar_points_partial_solve_wit_1 : quicksort_polar_points_partial_solve_wit_1.
Axiom proof_of_quicksort_polar_points_partial_solve_wit_2 : quicksort_polar_points_partial_solve_wit_2.
Axiom proof_of_quicksort_polar_points_partial_solve_wit_3 : quicksort_polar_points_partial_solve_wit_3.
Axiom proof_of_quicksort_polar_points_partial_solve_wit_4 : quicksort_polar_points_partial_solve_wit_4.
Axiom proof_of_graham_scan_safety_wit_1 : graham_scan_safety_wit_1.
Axiom proof_of_graham_scan_safety_wit_2 : graham_scan_safety_wit_2.
Axiom proof_of_graham_scan_safety_wit_3 : graham_scan_safety_wit_3.
Axiom proof_of_graham_scan_safety_wit_4 : graham_scan_safety_wit_4.
Axiom proof_of_graham_scan_safety_wit_5 : graham_scan_safety_wit_5.
Axiom proof_of_graham_scan_safety_wit_6 : graham_scan_safety_wit_6.
Axiom proof_of_graham_scan_safety_wit_7 : graham_scan_safety_wit_7.
Axiom proof_of_graham_scan_safety_wit_8 : graham_scan_safety_wit_8.
Axiom proof_of_graham_scan_safety_wit_9 : graham_scan_safety_wit_9.
Axiom proof_of_graham_scan_safety_wit_10 : graham_scan_safety_wit_10.
Axiom proof_of_graham_scan_safety_wit_11 : graham_scan_safety_wit_11.
Axiom proof_of_graham_scan_safety_wit_12 : graham_scan_safety_wit_12.
Axiom proof_of_graham_scan_safety_wit_13 : graham_scan_safety_wit_13.
Axiom proof_of_graham_scan_safety_wit_14 : graham_scan_safety_wit_14.
Axiom proof_of_graham_scan_safety_wit_15 : graham_scan_safety_wit_15.
Axiom proof_of_graham_scan_safety_wit_16 : graham_scan_safety_wit_16.
Axiom proof_of_graham_scan_safety_wit_17 : graham_scan_safety_wit_17.
Axiom proof_of_graham_scan_safety_wit_18 : graham_scan_safety_wit_18.
Axiom proof_of_graham_scan_safety_wit_19 : graham_scan_safety_wit_19.
Axiom proof_of_graham_scan_safety_wit_20 : graham_scan_safety_wit_20.
Axiom proof_of_graham_scan_safety_wit_21 : graham_scan_safety_wit_21.
Axiom proof_of_graham_scan_safety_wit_22 : graham_scan_safety_wit_22.
Axiom proof_of_graham_scan_safety_wit_23 : graham_scan_safety_wit_23.
Axiom proof_of_graham_scan_entail_wit_1 : graham_scan_entail_wit_1.
Axiom proof_of_graham_scan_entail_wit_2_1 : graham_scan_entail_wit_2_1.
Axiom proof_of_graham_scan_entail_wit_2_2 : graham_scan_entail_wit_2_2.
Axiom proof_of_graham_scan_entail_wit_3_1 : graham_scan_entail_wit_3_1.
Axiom proof_of_graham_scan_entail_wit_3_2 : graham_scan_entail_wit_3_2.
Axiom proof_of_graham_scan_return_wit_1 : graham_scan_return_wit_1.
Axiom proof_of_graham_scan_partial_solve_wit_1 : graham_scan_partial_solve_wit_1.
Axiom proof_of_graham_scan_partial_solve_wit_2 : graham_scan_partial_solve_wit_2.
Axiom proof_of_graham_scan_partial_solve_wit_3 : graham_scan_partial_solve_wit_3.
Axiom proof_of_graham_scan_partial_solve_wit_4 : graham_scan_partial_solve_wit_4.
Axiom proof_of_graham_scan_partial_solve_wit_5 : graham_scan_partial_solve_wit_5.
Axiom proof_of_graham_scan_partial_solve_wit_6 : graham_scan_partial_solve_wit_6.
Axiom proof_of_graham_scan_partial_solve_wit_7 : graham_scan_partial_solve_wit_7.
Axiom proof_of_graham_scan_partial_solve_wit_8 : graham_scan_partial_solve_wit_8.
Axiom proof_of_graham_scan_partial_solve_wit_9 : graham_scan_partial_solve_wit_9.
Axiom proof_of_graham_scan_partial_solve_wit_10 : graham_scan_partial_solve_wit_10.
Axiom proof_of_graham_scan_partial_solve_wit_11_pure : graham_scan_partial_solve_wit_11_pure.
Axiom proof_of_graham_scan_partial_solve_wit_11 : graham_scan_partial_solve_wit_11.
Axiom proof_of_graham_scan_partial_solve_wit_12_pure : graham_scan_partial_solve_wit_12_pure.
Axiom proof_of_graham_scan_partial_solve_wit_12 : graham_scan_partial_solve_wit_12.
Axiom proof_of_graham_scan_partial_solve_wit_13 : graham_scan_partial_solve_wit_13.
Axiom proof_of_build_hull_from_sorted_tail_low_level_spec_entail_high_level_spec : build_hull_from_sorted_tail_low_level_spec_entail_high_level_spec.

End VC_Correct.
