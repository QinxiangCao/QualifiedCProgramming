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
Module graham_scan_dedup.
Definition default : naive_C_Rules.Spec ([ * struct "Point"; i32;  * struct "Point"], i32)%ctype :=
  fun F =>
ALL (pts_l: (@list Point)),
HoareFun ([ * struct "Point"; i32;  * struct "Point"], i32)%ctype
  (fun '((_ as pts), ((_ as n), (_ as hull))) =>
  (“ (2 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (((@Zlength Point) (pts_l)) = n) ”
  &&  “ (points_in_bound pts_l ) ”
  &&  “ (points_not_all_same pts_l ) ”
  &&  (PointArray.full pts n pts_l )
  **  (PointArray.undef_full hull n )))
  (fun '((_ as pts), ((_ as n), (_ as hull))) retval =>
  (EX (pts_out: (@list Point))  (hull_out: (@list Point)) ,
  “ (((@Zlength Point) (pts_out)) = n) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= n) ”
  &&  “ (((@Zlength Point) (hull_out)) = retval) ”
  &&  “ (points_in_bound pts_out ) ”
  &&  “ (is_convex_hull pts_l hull_out ) ”
  &&  (PointArray.full pts n pts_out )
  **  (PointArray.seg hull 0 retval hull_out )
  **  (PointArray.undef_seg hull retval n )))
  F.
End graham_scan_dedup.
Module dedup_points_and_find_leftmost.
Definition default : naive_C_Rules.Spec ([ * struct "Point"; i32;  * i32], i32)%ctype :=
  fun F =>
ALL (pts_l: (@list Point)),
ALL (pivot0: Z),
HoareFun ([ * struct "Point"; i32;  * i32], i32)%ctype
  (fun '((_ as pts), ((_ as n), (_ as pivot_idx))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (((@Zlength Point) (pts_l)) = n) ”
  &&  “ (0 <= pivot0) ”
  &&  “ (pivot0 < n) ”
  &&  “ (points_in_bound pts_l ) ”
  &&  (PointArray.full pts n pts_l )
  **  ((pivot_idx) # Int  |-> pivot0)))
  (fun '((_ as pts), ((_ as n), (_ as pivot_idx))) retval =>
  (EX (pts_out: (@list Point))  (pivot_out: Z) ,
  “ (1 <= retval) ”
  &&  “ (retval <= n) ”
  &&  “ (((@Zlength Point) (pts_out)) = n) ”
  &&  “ (0 <= pivot_out) ”
  &&  “ (pivot_out < retval) ”
  &&  “ (points_in_bound pts_out ) ”
  &&  “ (point_dedup_result pts_l pts_out retval pivot_out ) ”
  &&  (PointArray.full pts n pts_out )
  **  ((pivot_idx) # Int  |-> pivot_out)))
  F.
End dedup_points_and_find_leftmost.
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
  &&  “ (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_l left right ) ”
  &&  (PointArray.full pts n pts_l )))
  (fun '((_ as pts), ((_ as n), ((_ as left), ((_ as right), ((_ as gx), (_ as gy)))))) (_ : unit) =>
  (EX (pts_out: (@list Point)) ,
  “ (((@Zlength Point) (pts_out)) = n) ”
  &&  “ (points_in_bound pts_out ) ”
  &&  “ (leftmost (point_mk (gx) (gy)) pts_out ) ”
  &&  “ (point_permutation pts_l pts_out ) ”
  &&  “ (point_same_outside_range pts_l pts_out left right ) ”
  &&  “ (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_out left right ) ”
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
  &&  “ (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_l low high ) ”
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
  &&  “ (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_out low high ) ”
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
Module build_hull_from_sorted_tail_dedup.
Definition low_level_spec : naive_C_Rules.Spec ([ * struct "Point";  * struct "Point"; i32;  * struct "Point"], i32)%ctype :=
  fun F =>
ALL (pivot0: Point),
ALL (l: (@list Point)),
ALL (n_full: Z),
ALL (X: (unit -> ((@list Point) -> Prop))),
HoareFun ([ * struct "Point";  * struct "Point"; i32;  * struct "Point"], i32)%ctype
  (fun '((_ as pivot), ((_ as sorted_tail), ((_ as tail_n), (_ as hull)))) =>
  (“ (1 <= tail_n) ”
  &&  “ (tail_n < INT_MAX) ”
  &&  “ ((tail_n + 1 ) <= n_full) ”
  &&  “ (tail_n = ((@Zlength Point) (l))) ”
  &&  “ (point_polar_sorted pivot0 l ) ”
  &&  “ (leftmost pivot0 ((@rev Point) (l)) ) ”
  &&  “ (point_in_bound pivot0 ) ”
  &&  “ (points_in_bound l ) ”
  &&  “ ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (empty_point_stack)) (build_hull (pivot0) (l)) X ) ”
  &&  (store_point pivot pivot0 )
  **  (PointArray.full sorted_tail tail_n l )
  **  (PointArray.undef_seg hull 0 (tail_n + 1 ) )
  **  (PointArray.undef_seg hull (tail_n + 1 ) n_full )))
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
  **  (PointArray.undef_seg hull retval (tail_n + 1 ) )
  **  (PointArray.undef_seg hull (tail_n + 1 ) n_full )))
  F.
Definition high_level_spec : naive_C_Rules.Spec ([ * struct "Point";  * struct "Point"; i32;  * struct "Point"], i32)%ctype :=
  fun F =>
ALL (pivot0: Point),
ALL (l: (@list Point)),
ALL (n_full: Z),
HoareFun ([ * struct "Point";  * struct "Point"; i32;  * struct "Point"], i32)%ctype
  (fun '((_ as pivot), ((_ as sorted_tail), ((_ as tail_n), (_ as hull)))) =>
  (“ (1 <= tail_n) ”
  &&  “ (tail_n < INT_MAX) ”
  &&  “ ((tail_n + 1 ) <= n_full) ”
  &&  “ (tail_n = ((@Zlength Point) (l))) ”
  &&  “ (point_polar_sorted pivot0 l ) ”
  &&  “ (leftmost pivot0 ((@rev Point) (l)) ) ”
  &&  “ (point_in_bound pivot0 ) ”
  &&  “ (points_in_bound l ) ”
  &&  (store_point pivot pivot0 )
  **  (PointArray.full sorted_tail tail_n l )
  **  (PointArray.undef_seg hull 0 (tail_n + 1 ) )
  **  (PointArray.undef_seg hull (tail_n + 1 ) n_full )))
  (fun '((_ as pivot), ((_ as sorted_tail), ((_ as tail_n), (_ as hull)))) retval =>
  (EX (hull_out: (@list Point)) ,
  “ (retval = ((@Zlength Point) (hull_out))) ”
  &&  “ (point_in_bound pivot0 ) ”
  &&  “ (points_in_bound l ) ”
  &&  “ (is_convex_hull ((@cons Point) (pivot0) (l)) hull_out ) ”
  &&  (store_point pivot pivot0 )
  **  (PointArray.full sorted_tail tail_n l )
  **  (PointArray.seg hull 0 retval hull_out )
  **  (PointArray.undef_seg hull retval (tail_n + 1 ) )
  **  (PointArray.undef_seg hull (tail_n + 1 ) n_full )))
  F.
End build_hull_from_sorted_tail_dedup.
Module cmp_polar.
Definition default : naive_C_Rules.Spec ([i32; i32; i32; i32; i32; i32], i32)%ctype :=
  fun F =>
HoareFun ([i32; i32; i32; i32; i32; i32], i32)%ctype
  (fun '((_ as gp_x), ((_ as gp_y), ((_ as a_x), ((_ as a_y), ((_ as b_x), (_ as b_y)))))) =>
  (“ (point_in_bound (point_mk (gp_x) (gp_y)) ) ”
  &&  “ (point_in_bound (point_mk (a_x) (a_y)) ) ”
  &&  “ (point_in_bound (point_mk (b_x) (b_y)) ) ”
  &&  “ (point_polar_cmp_safe_pair (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) ) ”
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
Module leftdown_dedup.
Definition default : naive_C_Rules.Spec ([i32; i32; i32; i32], i32)%ctype :=
  fun F =>
HoareFun ([i32; i32; i32; i32], i32)%ctype
  (fun '((_ as a_x), ((_ as a_y), ((_ as b_x), (_ as b_y)))) =>
  (TT && emp ))
  (fun '((_ as a_x), ((_ as a_y), ((_ as b_x), (_ as b_y)))) retval =>
  (“ (retval = (point_cmp_leftdown ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y))))) ”
  &&  emp))
  F.
End leftdown_dedup.
End Specs.

Module FnPtrSpec.
Module graham_scan_dedup.
Definition default : Assertion :=
  func_ptr_spec ( &( "graham_scan_dedup" ) ) Specs.graham_scan_dedup.default.
End graham_scan_dedup.
Module dedup_points_and_find_leftmost.
Definition default : Assertion :=
  func_ptr_spec ( &( "dedup_points_and_find_leftmost" ) ) Specs.dedup_points_and_find_leftmost.default.
End dedup_points_and_find_leftmost.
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
Module build_hull_from_sorted_tail_dedup.
Definition low_level_spec : Assertion :=
  func_ptr_spec ( &( "build_hull_from_sorted_tail_dedup" ) ) Specs.build_hull_from_sorted_tail_dedup.low_level_spec.
Definition high_level_spec : Assertion :=
  func_ptr_spec ( &( "build_hull_from_sorted_tail_dedup" ) ) Specs.build_hull_from_sorted_tail_dedup.high_level_spec.
End build_hull_from_sorted_tail_dedup.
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
Module leftdown_dedup.
Definition default : Assertion :=
  func_ptr_spec ( &( "leftdown_dedup" ) ) Specs.leftdown_dedup.default.
End leftdown_dedup.
End FnPtrSpec.

(*----- Function leftdown_dedup -----*)

Definition leftdown_dedup_safety_wit_1 :=
forall (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_x < b_x)),
  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (1 <> (INT_MIN)) ”
.

Definition leftdown_dedup_safety_wit_2 :=
forall (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_x < b_x)),
  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition leftdown_dedup_safety_wit_3 :=
forall (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_x > b_x)) (PreH2 : (a_x >= b_x)),
  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition leftdown_dedup_safety_wit_4 :=
forall (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_y < b_y)) (PreH2 : (a_x <= b_x)) (PreH3 : (a_x >= b_x)),
  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (1 <> (INT_MIN)) ”
.

Definition leftdown_dedup_safety_wit_5 :=
forall (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_y < b_y)) (PreH2 : (a_x <= b_x)) (PreH3 : (a_x >= b_x)),
  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition leftdown_dedup_safety_wit_6 :=
forall (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_y > b_y)) (PreH2 : (a_y >= b_y)) (PreH3 : (a_x <= b_x)) (PreH4 : (a_x >= b_x)),
  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition leftdown_dedup_safety_wit_7 :=
forall (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_y <= b_y)) (PreH2 : (a_y >= b_y)) (PreH3 : (a_x <= b_x)) (PreH4 : (a_x >= b_x)),
  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition leftdown_dedup_entail_wit_1 :=
  TT && emp 
|--
  TT && emp 
.

Definition leftdown_dedup_return_wit_1 :=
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

Definition leftdown_dedup_return_wit_1_split_goal_1 :=
forall (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_y <= b_y)) (PreH2 : (a_y >= b_y)) (PreH3 : (a_x <= b_x)) (PreH4 : (a_x >= b_x)),
  (0 = (point_cmp_leftdown ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y)))))
.

Definition leftdown_dedup_return_wit_2 :=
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

Definition leftdown_dedup_return_wit_2_split_goal_1 :=
forall (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_y > b_y)) (PreH2 : (a_y >= b_y)) (PreH3 : (a_x <= b_x)) (PreH4 : (a_x >= b_x)),
  (1 = (point_cmp_leftdown ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y)))))
.

Definition leftdown_dedup_return_wit_3 :=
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

Definition leftdown_dedup_return_wit_3_split_goal_1 :=
forall (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_y < b_y)) (PreH2 : (a_x <= b_x)) (PreH3 : (a_x >= b_x)),
  ((-1) = (point_cmp_leftdown ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y)))))
.

Definition leftdown_dedup_return_wit_4 :=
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

Definition leftdown_dedup_return_wit_4_split_goal_1 :=
forall (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_x > b_x)) (PreH2 : (a_x >= b_x)),
  (1 = (point_cmp_leftdown ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y)))))
.

Definition leftdown_dedup_return_wit_5 :=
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

Definition leftdown_dedup_return_wit_5_split_goal_1 :=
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
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (retval: Z)  (PreH1 : (retval = (point_cross_by_value (gp_x) (gp_y) (a_x) (a_y) (b_x) (b_y)))) (PreH2 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH3 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH4 : (point_in_bound (point_mk (b_x) (b_y)) )) (PreH5 : (point_polar_cmp_safe_pair (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )),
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
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (retval: Z)  (PreH1 : (retval > 0)) (PreH2 : (retval = (point_cross_by_value (gp_x) (gp_y) (a_x) (a_y) (b_x) (b_y)))) (PreH3 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH4 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH5 : (point_in_bound (point_mk (b_x) (b_y)) )) (PreH6 : (point_polar_cmp_safe_pair (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )),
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
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (retval: Z)  (PreH1 : (retval > 0)) (PreH2 : (retval = (point_cross_by_value (gp_x) (gp_y) (a_x) (a_y) (b_x) (b_y)))) (PreH3 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH4 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH5 : (point_in_bound (point_mk (b_x) (b_y)) )) (PreH6 : (point_polar_cmp_safe_pair (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )),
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
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (retval: Z)  (PreH1 : (retval <= 0)) (PreH2 : (retval = (point_cross_by_value (gp_x) (gp_y) (a_x) (a_y) (b_x) (b_y)))) (PreH3 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH4 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH5 : (point_in_bound (point_mk (b_x) (b_y)) )) (PreH6 : (point_polar_cmp_safe_pair (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )),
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
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (retval: Z)  (PreH1 : (retval < 0)) (PreH2 : (retval <= 0)) (PreH3 : (retval = (point_cross_by_value (gp_x) (gp_y) (a_x) (a_y) (b_x) (b_y)))) (PreH4 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH5 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH6 : (point_in_bound (point_mk (b_x) (b_y)) )) (PreH7 : (point_polar_cmp_safe_pair (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )),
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
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (mid: Z) (cr: Z)  (PreH1 : (mid = (point_at_mid ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y)))))) (PreH2 : (cr = (point_cross ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y)))))) (PreH3 : (point_colinear (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )) (PreH4 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH5 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH6 : (point_in_bound (point_mk (b_x) (b_y)) )) (PreH7 : (point_polar_cmp_safe_pair (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )),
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

Definition cmp_polar_safety_wit_7 :=
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (mid: Z) (cr: Z)  (PreH1 : (mid > 0)) (PreH2 : (mid = (point_at_mid ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y)))))) (PreH3 : (cr = (point_cross ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y)))))) (PreH4 : (point_colinear (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )) (PreH5 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH6 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH7 : (point_in_bound (point_mk (b_x) (b_y)) )) (PreH8 : (point_polar_cmp_safe_pair (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )),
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

Definition cmp_polar_safety_wit_8 :=
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (mid: Z) (cr: Z)  (PreH1 : (mid <= 0)) (PreH2 : (mid = (point_at_mid ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y)))))) (PreH3 : (cr = (point_cross ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y)))))) (PreH4 : (point_colinear (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )) (PreH5 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH6 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH7 : (point_in_bound (point_mk (b_x) (b_y)) )) (PreH8 : (point_polar_cmp_safe_pair (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )),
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

Definition cmp_polar_safety_wit_9 :=
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (mid: Z) (cr: Z)  (PreH1 : (mid < 0)) (PreH2 : (mid <= 0)) (PreH3 : (mid = (point_at_mid ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y)))))) (PreH4 : (cr = (point_cross ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y)))))) (PreH5 : (point_colinear (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )) (PreH6 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH7 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH8 : (point_in_bound (point_mk (b_x) (b_y)) )) (PreH9 : (point_polar_cmp_safe_pair (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )),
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

Definition cmp_polar_safety_wit_10 :=
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (mid: Z) (cr: Z)  (PreH1 : (mid < 0)) (PreH2 : (mid <= 0)) (PreH3 : (mid = (point_at_mid ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y)))))) (PreH4 : (cr = (point_cross ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y)))))) (PreH5 : (point_colinear (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )) (PreH6 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH7 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH8 : (point_in_bound (point_mk (b_x) (b_y)) )) (PreH9 : (point_polar_cmp_safe_pair (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )),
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

Definition cmp_polar_safety_wit_11 :=
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (mid: Z) (cr: Z)  (PreH1 : (mid >= 0)) (PreH2 : (mid <= 0)) (PreH3 : (mid = (point_at_mid ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y)))))) (PreH4 : (cr = (point_cross ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y)))))) (PreH5 : (point_colinear (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )) (PreH6 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH7 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH8 : (point_in_bound (point_mk (b_x) (b_y)) )) (PreH9 : (point_polar_cmp_safe_pair (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )),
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

Definition cmp_polar_entail_wit_1 :=
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH2 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH3 : (point_in_bound (point_mk (b_x) (b_y)) )) (PreH4 : (point_polar_cmp_safe_pair (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )),
  TT && emp 
|--
  “ (point_in_bound (point_mk (gp_x) (gp_y)) ) ”
  &&  “ (point_in_bound (point_mk (a_x) (a_y)) ) ”
  &&  “ (point_in_bound (point_mk (b_x) (b_y)) ) ”
  &&  “ (point_polar_cmp_safe_pair (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) ) ”
  &&  emp
.

Definition cmp_polar_entail_wit_2 :=
(
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (retval: Z)  (PreH1 : (retval >= 0)) (PreH2 : (retval <= 0)) (PreH3 : (retval = (point_cross_by_value (gp_x) (gp_y) (a_x) (a_y) (b_x) (b_y)))) (PreH4 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH5 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH6 : (point_in_bound (point_mk (b_x) (b_y)) )) (PreH7 : (point_polar_cmp_safe_pair (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )),
  TT && emp 
|--
  “ (retval = (point_cross ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y))))) ”
  &&  “ (retval >= 0) ”
  &&  “ (retval <= 0) ”
  &&  “ (point_colinear (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) ) ”
  &&  “ (point_in_bound (point_mk (gp_x) (gp_y)) ) ”
  &&  “ (point_in_bound (point_mk (a_x) (a_y)) ) ”
  &&  “ (point_in_bound (point_mk (b_x) (b_y)) ) ”
  &&  “ (point_polar_cmp_safe_pair (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) ) ”
  &&  emp
) \/
(
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (retval: Z)  (PreH1 : (retval >= 0)) (PreH2 : (retval <= 0)) (PreH3 : (retval = (point_cross_by_value (gp_x) (gp_y) (a_x) (a_y) (b_x) (b_y)))) (PreH4 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH5 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH6 : (point_in_bound (point_mk (b_x) (b_y)) )) (PreH7 : (point_polar_cmp_safe_pair (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )),
  TT && emp 
|--
  “ (point_colinear (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) ) ”
  &&  “ (retval = (point_cross ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y))))) ”
  &&  emp
).

Definition cmp_polar_entail_wit_2_split_goal_1 :=
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (retval: Z)  (PreH1 : (retval >= 0)) (PreH2 : (retval <= 0)) (PreH3 : (retval = (point_cross_by_value (gp_x) (gp_y) (a_x) (a_y) (b_x) (b_y)))) (PreH4 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH5 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH6 : (point_in_bound (point_mk (b_x) (b_y)) )) (PreH7 : (point_polar_cmp_safe_pair (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )),
  (point_colinear (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )
.

Definition cmp_polar_entail_wit_2_split_goal_2 :=
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (retval: Z)  (PreH1 : (retval >= 0)) (PreH2 : (retval <= 0)) (PreH3 : (retval = (point_cross_by_value (gp_x) (gp_y) (a_x) (a_y) (b_x) (b_y)))) (PreH4 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH5 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH6 : (point_in_bound (point_mk (b_x) (b_y)) )) (PreH7 : (point_polar_cmp_safe_pair (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )),
  (retval = (point_cross ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y)))))
.

Definition cmp_polar_entail_wit_3 :=
(
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (cr: Z) (retval: Z)  (PreH1 : (retval = (point_dot_by_value (a_x) (a_y) (b_x) (b_y) (gp_x) (gp_y)))) (PreH2 : (cr = (point_cross ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y)))))) (PreH3 : (cr >= 0)) (PreH4 : (cr <= 0)) (PreH5 : (point_colinear (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )) (PreH6 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH7 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH8 : (point_in_bound (point_mk (b_x) (b_y)) )) (PreH9 : (point_polar_cmp_safe_pair (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )),
  TT && emp 
|--
  “ (retval = (point_at_mid ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y))))) ”
  &&  “ (cr = (point_cross ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y))))) ”
  &&  “ (point_colinear (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) ) ”
  &&  “ (point_in_bound (point_mk (gp_x) (gp_y)) ) ”
  &&  “ (point_in_bound (point_mk (a_x) (a_y)) ) ”
  &&  “ (point_in_bound (point_mk (b_x) (b_y)) ) ”
  &&  “ (point_polar_cmp_safe_pair (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) ) ”
  &&  emp
) \/
(
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (cr: Z) (retval: Z)  (PreH1 : (retval = (point_dot_by_value (a_x) (a_y) (b_x) (b_y) (gp_x) (gp_y)))) (PreH2 : (cr = (point_cross ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y)))))) (PreH3 : (cr >= 0)) (PreH4 : (cr <= 0)) (PreH5 : (point_colinear (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )) (PreH6 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH7 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH8 : (point_in_bound (point_mk (b_x) (b_y)) )) (PreH9 : (point_polar_cmp_safe_pair (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )),
  TT && emp 
|--
  “ (retval = (point_at_mid ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y))))) ”
  &&  emp
).

Definition cmp_polar_entail_wit_3_split_goal_1 :=
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (cr: Z) (retval: Z)  (PreH1 : (retval = (point_dot_by_value (a_x) (a_y) (b_x) (b_y) (gp_x) (gp_y)))) (PreH2 : (cr = (point_cross ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y)))))) (PreH3 : (cr >= 0)) (PreH4 : (cr <= 0)) (PreH5 : (point_colinear (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )) (PreH6 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH7 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH8 : (point_in_bound (point_mk (b_x) (b_y)) )) (PreH9 : (point_polar_cmp_safe_pair (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )),
  (retval = (point_at_mid ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y)))))
.

Definition cmp_polar_return_wit_1 :=
(
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (mid: Z) (cr: Z)  (PreH1 : (mid >= 0)) (PreH2 : (mid <= 0)) (PreH3 : (mid = (point_at_mid ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y)))))) (PreH4 : (cr = (point_cross ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y)))))) (PreH5 : (point_colinear (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )) (PreH6 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH7 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH8 : (point_in_bound (point_mk (b_x) (b_y)) )) (PreH9 : (point_polar_cmp_safe_pair (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )),
  TT && emp 
|--
  “ (0 = (point_cmp_polar ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y))))) ”
  &&  emp
) \/
(
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (mid: Z) (cr: Z)  (PreH1 : (mid >= 0)) (PreH2 : (mid <= 0)) (PreH3 : (mid = (point_at_mid ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y)))))) (PreH4 : (cr = (point_cross ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y)))))) (PreH5 : (point_colinear (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )) (PreH6 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH7 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH8 : (point_in_bound (point_mk (b_x) (b_y)) )) (PreH9 : (point_polar_cmp_safe_pair (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )),
  TT && emp 
|--
  “ (0 = (point_cmp_polar ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y))))) ”
  &&  emp
).

Definition cmp_polar_return_wit_1_split_goal_1 :=
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (mid: Z) (cr: Z)  (PreH1 : (mid >= 0)) (PreH2 : (mid <= 0)) (PreH3 : (mid = (point_at_mid ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y)))))) (PreH4 : (cr = (point_cross ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y)))))) (PreH5 : (point_colinear (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )) (PreH6 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH7 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH8 : (point_in_bound (point_mk (b_x) (b_y)) )) (PreH9 : (point_polar_cmp_safe_pair (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )),
  (0 = (point_cmp_polar ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y)))))
.

Definition cmp_polar_return_wit_2 :=
(
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (mid: Z) (cr: Z)  (PreH1 : (mid < 0)) (PreH2 : (mid <= 0)) (PreH3 : (mid = (point_at_mid ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y)))))) (PreH4 : (cr = (point_cross ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y)))))) (PreH5 : (point_colinear (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )) (PreH6 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH7 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH8 : (point_in_bound (point_mk (b_x) (b_y)) )) (PreH9 : (point_polar_cmp_safe_pair (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )),
  TT && emp 
|--
  “ ((-1) = (point_cmp_polar ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y))))) ”
  &&  emp
) \/
(
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (mid: Z) (cr: Z)  (PreH1 : (mid < 0)) (PreH2 : (mid <= 0)) (PreH3 : (mid = (point_at_mid ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y)))))) (PreH4 : (cr = (point_cross ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y)))))) (PreH5 : (point_colinear (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )) (PreH6 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH7 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH8 : (point_in_bound (point_mk (b_x) (b_y)) )) (PreH9 : (point_polar_cmp_safe_pair (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )),
  TT && emp 
|--
  “ ((-1) = (point_cmp_polar ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y))))) ”
  &&  emp
).

Definition cmp_polar_return_wit_2_split_goal_1 :=
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (mid: Z) (cr: Z)  (PreH1 : (mid < 0)) (PreH2 : (mid <= 0)) (PreH3 : (mid = (point_at_mid ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y)))))) (PreH4 : (cr = (point_cross ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y)))))) (PreH5 : (point_colinear (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )) (PreH6 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH7 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH8 : (point_in_bound (point_mk (b_x) (b_y)) )) (PreH9 : (point_polar_cmp_safe_pair (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )),
  ((-1) = (point_cmp_polar ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y)))))
.

Definition cmp_polar_return_wit_3 :=
(
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (mid: Z) (cr: Z)  (PreH1 : (mid > 0)) (PreH2 : (mid = (point_at_mid ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y)))))) (PreH3 : (cr = (point_cross ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y)))))) (PreH4 : (point_colinear (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )) (PreH5 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH6 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH7 : (point_in_bound (point_mk (b_x) (b_y)) )) (PreH8 : (point_polar_cmp_safe_pair (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )),
  TT && emp 
|--
  “ (1 = (point_cmp_polar ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y))))) ”
  &&  emp
) \/
(
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (mid: Z) (cr: Z)  (PreH1 : (mid > 0)) (PreH2 : (mid = (point_at_mid ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y)))))) (PreH3 : (cr = (point_cross ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y)))))) (PreH4 : (point_colinear (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )) (PreH5 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH6 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH7 : (point_in_bound (point_mk (b_x) (b_y)) )) (PreH8 : (point_polar_cmp_safe_pair (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )),
  TT && emp 
|--
  “ (1 = (point_cmp_polar ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y))))) ”
  &&  emp
).

Definition cmp_polar_return_wit_3_split_goal_1 :=
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (mid: Z) (cr: Z)  (PreH1 : (mid > 0)) (PreH2 : (mid = (point_at_mid ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y)))))) (PreH3 : (cr = (point_cross ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y)))))) (PreH4 : (point_colinear (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )) (PreH5 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH6 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH7 : (point_in_bound (point_mk (b_x) (b_y)) )) (PreH8 : (point_polar_cmp_safe_pair (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )),
  (1 = (point_cmp_polar ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y)))))
.

Definition cmp_polar_return_wit_4 :=
(
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (retval: Z)  (PreH1 : (retval < 0)) (PreH2 : (retval <= 0)) (PreH3 : (retval = (point_cross_by_value (gp_x) (gp_y) (a_x) (a_y) (b_x) (b_y)))) (PreH4 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH5 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH6 : (point_in_bound (point_mk (b_x) (b_y)) )) (PreH7 : (point_polar_cmp_safe_pair (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )),
  TT && emp 
|--
  “ (1 = (point_cmp_polar ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y))))) ”
  &&  emp
) \/
(
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (retval: Z)  (PreH1 : (retval < 0)) (PreH2 : (retval <= 0)) (PreH3 : (retval = (point_cross_by_value (gp_x) (gp_y) (a_x) (a_y) (b_x) (b_y)))) (PreH4 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH5 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH6 : (point_in_bound (point_mk (b_x) (b_y)) )) (PreH7 : (point_polar_cmp_safe_pair (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )),
  TT && emp 
|--
  “ (1 = (point_cmp_polar ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y))))) ”
  &&  emp
).

Definition cmp_polar_return_wit_4_split_goal_1 :=
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (retval: Z)  (PreH1 : (retval < 0)) (PreH2 : (retval <= 0)) (PreH3 : (retval = (point_cross_by_value (gp_x) (gp_y) (a_x) (a_y) (b_x) (b_y)))) (PreH4 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH5 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH6 : (point_in_bound (point_mk (b_x) (b_y)) )) (PreH7 : (point_polar_cmp_safe_pair (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )),
  (1 = (point_cmp_polar ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y)))))
.

Definition cmp_polar_return_wit_5 :=
(
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (retval: Z)  (PreH1 : (retval > 0)) (PreH2 : (retval = (point_cross_by_value (gp_x) (gp_y) (a_x) (a_y) (b_x) (b_y)))) (PreH3 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH4 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH5 : (point_in_bound (point_mk (b_x) (b_y)) )) (PreH6 : (point_polar_cmp_safe_pair (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )),
  TT && emp 
|--
  “ ((-1) = (point_cmp_polar ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y))))) ”
  &&  emp
) \/
(
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (retval: Z)  (PreH1 : (retval > 0)) (PreH2 : (retval = (point_cross_by_value (gp_x) (gp_y) (a_x) (a_y) (b_x) (b_y)))) (PreH3 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH4 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH5 : (point_in_bound (point_mk (b_x) (b_y)) )) (PreH6 : (point_polar_cmp_safe_pair (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )),
  TT && emp 
|--
  “ ((-1) = (point_cmp_polar ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y))))) ”
  &&  emp
).

Definition cmp_polar_return_wit_5_split_goal_1 :=
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (retval: Z)  (PreH1 : (retval > 0)) (PreH2 : (retval = (point_cross_by_value (gp_x) (gp_y) (a_x) (a_y) (b_x) (b_y)))) (PreH3 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH4 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH5 : (point_in_bound (point_mk (b_x) (b_y)) )) (PreH6 : (point_polar_cmp_safe_pair (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )),
  ((-1) = (point_cmp_polar ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y)))))
.

Definition cmp_polar_partial_solve_wit_1_pure :=
(
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH2 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH3 : (point_in_bound (point_mk (b_x) (b_y)) )) (PreH4 : (point_polar_cmp_safe_pair (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )),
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
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (b_y <= INT_MAX)) (PreH2 : (b_x <= INT_MAX)) (PreH3 : (a_y <= INT_MAX)) (PreH4 : (a_x <= INT_MAX)) (PreH5 : (gp_y <= INT_MAX)) (PreH6 : (gp_x <= INT_MAX)) (PreH7 : (b_y >= INT_MIN)) (PreH8 : (b_x >= INT_MIN)) (PreH9 : (a_y >= INT_MIN)) (PreH10 : (a_x >= INT_MIN)) (PreH11 : (gp_y >= INT_MIN)) (PreH12 : (gp_x >= INT_MIN)) (PreH13 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH14 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH15 : (point_in_bound (point_mk (b_x) (b_y)) )) (PreH16 : (point_polar_cmp_safe_pair (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )),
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
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (b_y <= INT_MAX)) (PreH2 : (b_x <= INT_MAX)) (PreH3 : (a_y <= INT_MAX)) (PreH4 : (a_x <= INT_MAX)) (PreH5 : (gp_y <= INT_MAX)) (PreH6 : (gp_x <= INT_MAX)) (PreH7 : (b_y >= INT_MIN)) (PreH8 : (b_x >= INT_MIN)) (PreH9 : (a_y >= INT_MIN)) (PreH10 : (a_x >= INT_MIN)) (PreH11 : (gp_y >= INT_MIN)) (PreH12 : (gp_x >= INT_MIN)) (PreH13 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH14 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH15 : (point_in_bound (point_mk (b_x) (b_y)) )) (PreH16 : (point_polar_cmp_safe_pair (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )),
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
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (b_y <= INT_MAX)) (PreH2 : (b_x <= INT_MAX)) (PreH3 : (a_y <= INT_MAX)) (PreH4 : (a_x <= INT_MAX)) (PreH5 : (gp_y <= INT_MAX)) (PreH6 : (gp_x <= INT_MAX)) (PreH7 : (b_y >= INT_MIN)) (PreH8 : (b_x >= INT_MIN)) (PreH9 : (a_y >= INT_MIN)) (PreH10 : (a_x >= INT_MIN)) (PreH11 : (gp_y >= INT_MIN)) (PreH12 : (gp_x >= INT_MIN)) (PreH13 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH14 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH15 : (point_in_bound (point_mk (b_x) (b_y)) )) (PreH16 : (point_polar_cmp_safe_pair (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )),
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
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (b_y <= INT_MAX)) (PreH2 : (b_x <= INT_MAX)) (PreH3 : (a_y <= INT_MAX)) (PreH4 : (a_x <= INT_MAX)) (PreH5 : (gp_y <= INT_MAX)) (PreH6 : (gp_x <= INT_MAX)) (PreH7 : (b_y >= INT_MIN)) (PreH8 : (b_x >= INT_MIN)) (PreH9 : (a_y >= INT_MIN)) (PreH10 : (a_x >= INT_MIN)) (PreH11 : (gp_y >= INT_MIN)) (PreH12 : (gp_x >= INT_MIN)) (PreH13 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH14 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH15 : (point_in_bound (point_mk (b_x) (b_y)) )) (PreH16 : (point_polar_cmp_safe_pair (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )),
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
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (b_y <= INT_MAX)) (PreH2 : (b_x <= INT_MAX)) (PreH3 : (a_y <= INT_MAX)) (PreH4 : (a_x <= INT_MAX)) (PreH5 : (gp_y <= INT_MAX)) (PreH6 : (gp_x <= INT_MAX)) (PreH7 : (b_y >= INT_MIN)) (PreH8 : (b_x >= INT_MIN)) (PreH9 : (a_y >= INT_MIN)) (PreH10 : (a_x >= INT_MIN)) (PreH11 : (gp_y >= INT_MIN)) (PreH12 : (gp_x >= INT_MIN)) (PreH13 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH14 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH15 : (point_in_bound (point_mk (b_x) (b_y)) )) (PreH16 : (point_polar_cmp_safe_pair (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )),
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
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (b_y <= INT_MAX)) (PreH2 : (b_x <= INT_MAX)) (PreH3 : (a_y <= INT_MAX)) (PreH4 : (a_x <= INT_MAX)) (PreH5 : (gp_y <= INT_MAX)) (PreH6 : (gp_x <= INT_MAX)) (PreH7 : (b_y >= INT_MIN)) (PreH8 : (b_x >= INT_MIN)) (PreH9 : (a_y >= INT_MIN)) (PreH10 : (a_x >= INT_MIN)) (PreH11 : (gp_y >= INT_MIN)) (PreH12 : (gp_x >= INT_MIN)) (PreH13 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH14 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH15 : (point_in_bound (point_mk (b_x) (b_y)) )) (PreH16 : (point_polar_cmp_safe_pair (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )),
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
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (b_y <= INT_MAX)) (PreH2 : (b_x <= INT_MAX)) (PreH3 : (a_y <= INT_MAX)) (PreH4 : (a_x <= INT_MAX)) (PreH5 : (gp_y <= INT_MAX)) (PreH6 : (gp_x <= INT_MAX)) (PreH7 : (b_y >= INT_MIN)) (PreH8 : (b_x >= INT_MIN)) (PreH9 : (a_y >= INT_MIN)) (PreH10 : (a_x >= INT_MIN)) (PreH11 : (gp_y >= INT_MIN)) (PreH12 : (gp_x >= INT_MIN)) (PreH13 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH14 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH15 : (point_in_bound (point_mk (b_x) (b_y)) )) (PreH16 : (point_polar_cmp_safe_pair (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )),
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
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (b_y <= INT_MAX)) (PreH2 : (b_x <= INT_MAX)) (PreH3 : (a_y <= INT_MAX)) (PreH4 : (a_x <= INT_MAX)) (PreH5 : (gp_y <= INT_MAX)) (PreH6 : (gp_x <= INT_MAX)) (PreH7 : (b_y >= INT_MIN)) (PreH8 : (b_x >= INT_MIN)) (PreH9 : (a_y >= INT_MIN)) (PreH10 : (a_x >= INT_MIN)) (PreH11 : (gp_y >= INT_MIN)) (PreH12 : (gp_x >= INT_MIN)) (PreH13 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH14 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH15 : (point_in_bound (point_mk (b_x) (b_y)) )) (PreH16 : (point_polar_cmp_safe_pair (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )),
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
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (b_y <= INT_MAX)) (PreH2 : (b_x <= INT_MAX)) (PreH3 : (a_y <= INT_MAX)) (PreH4 : (a_x <= INT_MAX)) (PreH5 : (gp_y <= INT_MAX)) (PreH6 : (gp_x <= INT_MAX)) (PreH7 : (b_y >= INT_MIN)) (PreH8 : (b_x >= INT_MIN)) (PreH9 : (a_y >= INT_MIN)) (PreH10 : (a_x >= INT_MIN)) (PreH11 : (gp_y >= INT_MIN)) (PreH12 : (gp_x >= INT_MIN)) (PreH13 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH14 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH15 : (point_in_bound (point_mk (b_x) (b_y)) )) (PreH16 : (point_polar_cmp_safe_pair (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )),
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
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (b_y <= INT_MAX)) (PreH2 : (b_x <= INT_MAX)) (PreH3 : (a_y <= INT_MAX)) (PreH4 : (a_x <= INT_MAX)) (PreH5 : (gp_y <= INT_MAX)) (PreH6 : (gp_x <= INT_MAX)) (PreH7 : (b_y >= INT_MIN)) (PreH8 : (b_x >= INT_MIN)) (PreH9 : (a_y >= INT_MIN)) (PreH10 : (a_x >= INT_MIN)) (PreH11 : (gp_y >= INT_MIN)) (PreH12 : (gp_x >= INT_MIN)) (PreH13 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH14 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH15 : (point_in_bound (point_mk (b_x) (b_y)) )) (PreH16 : (point_polar_cmp_safe_pair (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )),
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
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (b_y <= INT_MAX)) (PreH2 : (b_x <= INT_MAX)) (PreH3 : (a_y <= INT_MAX)) (PreH4 : (a_x <= INT_MAX)) (PreH5 : (gp_y <= INT_MAX)) (PreH6 : (gp_x <= INT_MAX)) (PreH7 : (b_y >= INT_MIN)) (PreH8 : (b_x >= INT_MIN)) (PreH9 : (a_y >= INT_MIN)) (PreH10 : (a_x >= INT_MIN)) (PreH11 : (gp_y >= INT_MIN)) (PreH12 : (gp_x >= INT_MIN)) (PreH13 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH14 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH15 : (point_in_bound (point_mk (b_x) (b_y)) )) (PreH16 : (point_polar_cmp_safe_pair (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )),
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
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (b_y <= INT_MAX)) (PreH2 : (b_x <= INT_MAX)) (PreH3 : (a_y <= INT_MAX)) (PreH4 : (a_x <= INT_MAX)) (PreH5 : (gp_y <= INT_MAX)) (PreH6 : (gp_x <= INT_MAX)) (PreH7 : (b_y >= INT_MIN)) (PreH8 : (b_x >= INT_MIN)) (PreH9 : (a_y >= INT_MIN)) (PreH10 : (a_x >= INT_MIN)) (PreH11 : (gp_y >= INT_MIN)) (PreH12 : (gp_x >= INT_MIN)) (PreH13 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH14 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH15 : (point_in_bound (point_mk (b_x) (b_y)) )) (PreH16 : (point_polar_cmp_safe_pair (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )),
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
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (b_y <= INT_MAX)) (PreH2 : (b_x <= INT_MAX)) (PreH3 : (a_y <= INT_MAX)) (PreH4 : (a_x <= INT_MAX)) (PreH5 : (gp_y <= INT_MAX)) (PreH6 : (gp_x <= INT_MAX)) (PreH7 : (b_y >= INT_MIN)) (PreH8 : (b_x >= INT_MIN)) (PreH9 : (a_y >= INT_MIN)) (PreH10 : (a_x >= INT_MIN)) (PreH11 : (gp_y >= INT_MIN)) (PreH12 : (gp_x >= INT_MIN)) (PreH13 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH14 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH15 : (point_in_bound (point_mk (b_x) (b_y)) )) (PreH16 : (point_polar_cmp_safe_pair (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )),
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
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH2 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH3 : (point_in_bound (point_mk (b_x) (b_y)) )) (PreH4 : (point_polar_cmp_safe_pair (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )),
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
  &&  “ (point_polar_cmp_safe_pair (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) ) ”
  &&  emp
.

Definition cmp_polar_partial_solve_wit_1 := cmp_polar_partial_solve_wit_1_pure -> cmp_polar_partial_solve_wit_1_aux.

Definition cmp_polar_partial_solve_wit_2_pure :=
(
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (cr: Z)  (PreH1 : (cr = (point_cross ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y)))))) (PreH2 : (cr >= 0)) (PreH3 : (cr <= 0)) (PreH4 : (point_colinear (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )) (PreH5 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH6 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH7 : (point_in_bound (point_mk (b_x) (b_y)) )) (PreH8 : (point_polar_cmp_safe_pair (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )),
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "cr" ) )) # Int  |-> cr)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "gp_y" ) )) # Int  |-> gp_y)
  **  ((( &( "gp_x" ) )) # Int  |-> gp_x)
|--
  “ (gp_y <= point_bound) ”
  &&  “ ((-point_bound) <= gp_y) ”
  &&  “ (gp_x <= point_bound) ”
  &&  “ ((-point_bound) <= gp_x) ”
  &&  “ (b_y <= point_bound) ”
  &&  “ ((-point_bound) <= b_y) ”
  &&  “ (b_x <= point_bound) ”
  &&  “ ((-point_bound) <= b_x) ”
  &&  “ (a_y <= point_bound) ”
  &&  “ ((-point_bound) <= a_y) ”
  &&  “ (a_x <= point_bound) ”
  &&  “ ((-point_bound) <= a_x) ”
) \/
(
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (cr: Z)  (PreH1 : (gp_x <= INT_MAX)) (PreH2 : (gp_y <= INT_MAX)) (PreH3 : (a_x <= INT_MAX)) (PreH4 : (a_y <= INT_MAX)) (PreH5 : (b_x <= INT_MAX)) (PreH6 : (b_y <= INT_MAX)) (PreH7 : (cr <= INT_MAX)) (PreH8 : (gp_x >= INT_MIN)) (PreH9 : (gp_y >= INT_MIN)) (PreH10 : (a_x >= INT_MIN)) (PreH11 : (a_y >= INT_MIN)) (PreH12 : (b_x >= INT_MIN)) (PreH13 : (b_y >= INT_MIN)) (PreH14 : (cr >= INT_MIN)) (PreH15 : (cr = (point_cross ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y)))))) (PreH16 : (cr >= 0)) (PreH17 : (cr <= 0)) (PreH18 : (point_colinear (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )) (PreH19 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH20 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH21 : (point_in_bound (point_mk (b_x) (b_y)) )) (PreH22 : (point_polar_cmp_safe_pair (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )),
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "cr" ) )) # Int  |-> cr)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "gp_y" ) )) # Int  |-> gp_y)
  **  ((( &( "gp_x" ) )) # Int  |-> gp_x)
|--
  “ ((-point_bound) <= a_x) ”
  &&  “ (a_x <= point_bound) ”
  &&  “ ((-point_bound) <= a_y) ”
  &&  “ (a_y <= point_bound) ”
  &&  “ ((-point_bound) <= b_x) ”
  &&  “ (b_x <= point_bound) ”
  &&  “ ((-point_bound) <= b_y) ”
  &&  “ (b_y <= point_bound) ”
  &&  “ ((-point_bound) <= gp_x) ”
  &&  “ (gp_x <= point_bound) ”
  &&  “ ((-point_bound) <= gp_y) ”
  &&  “ (gp_y <= point_bound) ”
).

Definition cmp_polar_partial_solve_wit_2_pure_split_goal_1 :=
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (cr: Z)  (PreH1 : (gp_x <= INT_MAX)) (PreH2 : (gp_y <= INT_MAX)) (PreH3 : (a_x <= INT_MAX)) (PreH4 : (a_y <= INT_MAX)) (PreH5 : (b_x <= INT_MAX)) (PreH6 : (b_y <= INT_MAX)) (PreH7 : (cr <= INT_MAX)) (PreH8 : (gp_x >= INT_MIN)) (PreH9 : (gp_y >= INT_MIN)) (PreH10 : (a_x >= INT_MIN)) (PreH11 : (a_y >= INT_MIN)) (PreH12 : (b_x >= INT_MIN)) (PreH13 : (b_y >= INT_MIN)) (PreH14 : (cr >= INT_MIN)) (PreH15 : (cr = (point_cross ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y)))))) (PreH16 : (cr >= 0)) (PreH17 : (cr <= 0)) (PreH18 : (point_colinear (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )) (PreH19 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH20 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH21 : (point_in_bound (point_mk (b_x) (b_y)) )) (PreH22 : (point_polar_cmp_safe_pair (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )),
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "cr" ) )) # Int  |-> cr)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "gp_y" ) )) # Int  |-> gp_y)
  **  ((( &( "gp_x" ) )) # Int  |-> gp_x)
|--
  “ ((-point_bound) <= a_x) ”
.

Definition cmp_polar_partial_solve_wit_2_pure_split_goal_2 :=
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (cr: Z)  (PreH1 : (gp_x <= INT_MAX)) (PreH2 : (gp_y <= INT_MAX)) (PreH3 : (a_x <= INT_MAX)) (PreH4 : (a_y <= INT_MAX)) (PreH5 : (b_x <= INT_MAX)) (PreH6 : (b_y <= INT_MAX)) (PreH7 : (cr <= INT_MAX)) (PreH8 : (gp_x >= INT_MIN)) (PreH9 : (gp_y >= INT_MIN)) (PreH10 : (a_x >= INT_MIN)) (PreH11 : (a_y >= INT_MIN)) (PreH12 : (b_x >= INT_MIN)) (PreH13 : (b_y >= INT_MIN)) (PreH14 : (cr >= INT_MIN)) (PreH15 : (cr = (point_cross ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y)))))) (PreH16 : (cr >= 0)) (PreH17 : (cr <= 0)) (PreH18 : (point_colinear (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )) (PreH19 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH20 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH21 : (point_in_bound (point_mk (b_x) (b_y)) )) (PreH22 : (point_polar_cmp_safe_pair (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )),
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "cr" ) )) # Int  |-> cr)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "gp_y" ) )) # Int  |-> gp_y)
  **  ((( &( "gp_x" ) )) # Int  |-> gp_x)
|--
  “ (a_x <= point_bound) ”
.

Definition cmp_polar_partial_solve_wit_2_pure_split_goal_3 :=
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (cr: Z)  (PreH1 : (gp_x <= INT_MAX)) (PreH2 : (gp_y <= INT_MAX)) (PreH3 : (a_x <= INT_MAX)) (PreH4 : (a_y <= INT_MAX)) (PreH5 : (b_x <= INT_MAX)) (PreH6 : (b_y <= INT_MAX)) (PreH7 : (cr <= INT_MAX)) (PreH8 : (gp_x >= INT_MIN)) (PreH9 : (gp_y >= INT_MIN)) (PreH10 : (a_x >= INT_MIN)) (PreH11 : (a_y >= INT_MIN)) (PreH12 : (b_x >= INT_MIN)) (PreH13 : (b_y >= INT_MIN)) (PreH14 : (cr >= INT_MIN)) (PreH15 : (cr = (point_cross ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y)))))) (PreH16 : (cr >= 0)) (PreH17 : (cr <= 0)) (PreH18 : (point_colinear (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )) (PreH19 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH20 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH21 : (point_in_bound (point_mk (b_x) (b_y)) )) (PreH22 : (point_polar_cmp_safe_pair (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )),
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "cr" ) )) # Int  |-> cr)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "gp_y" ) )) # Int  |-> gp_y)
  **  ((( &( "gp_x" ) )) # Int  |-> gp_x)
|--
  “ ((-point_bound) <= a_y) ”
.

Definition cmp_polar_partial_solve_wit_2_pure_split_goal_4 :=
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (cr: Z)  (PreH1 : (gp_x <= INT_MAX)) (PreH2 : (gp_y <= INT_MAX)) (PreH3 : (a_x <= INT_MAX)) (PreH4 : (a_y <= INT_MAX)) (PreH5 : (b_x <= INT_MAX)) (PreH6 : (b_y <= INT_MAX)) (PreH7 : (cr <= INT_MAX)) (PreH8 : (gp_x >= INT_MIN)) (PreH9 : (gp_y >= INT_MIN)) (PreH10 : (a_x >= INT_MIN)) (PreH11 : (a_y >= INT_MIN)) (PreH12 : (b_x >= INT_MIN)) (PreH13 : (b_y >= INT_MIN)) (PreH14 : (cr >= INT_MIN)) (PreH15 : (cr = (point_cross ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y)))))) (PreH16 : (cr >= 0)) (PreH17 : (cr <= 0)) (PreH18 : (point_colinear (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )) (PreH19 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH20 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH21 : (point_in_bound (point_mk (b_x) (b_y)) )) (PreH22 : (point_polar_cmp_safe_pair (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )),
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "cr" ) )) # Int  |-> cr)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "gp_y" ) )) # Int  |-> gp_y)
  **  ((( &( "gp_x" ) )) # Int  |-> gp_x)
|--
  “ (a_y <= point_bound) ”
.

Definition cmp_polar_partial_solve_wit_2_pure_split_goal_5 :=
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (cr: Z)  (PreH1 : (gp_x <= INT_MAX)) (PreH2 : (gp_y <= INT_MAX)) (PreH3 : (a_x <= INT_MAX)) (PreH4 : (a_y <= INT_MAX)) (PreH5 : (b_x <= INT_MAX)) (PreH6 : (b_y <= INT_MAX)) (PreH7 : (cr <= INT_MAX)) (PreH8 : (gp_x >= INT_MIN)) (PreH9 : (gp_y >= INT_MIN)) (PreH10 : (a_x >= INT_MIN)) (PreH11 : (a_y >= INT_MIN)) (PreH12 : (b_x >= INT_MIN)) (PreH13 : (b_y >= INT_MIN)) (PreH14 : (cr >= INT_MIN)) (PreH15 : (cr = (point_cross ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y)))))) (PreH16 : (cr >= 0)) (PreH17 : (cr <= 0)) (PreH18 : (point_colinear (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )) (PreH19 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH20 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH21 : (point_in_bound (point_mk (b_x) (b_y)) )) (PreH22 : (point_polar_cmp_safe_pair (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )),
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "cr" ) )) # Int  |-> cr)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "gp_y" ) )) # Int  |-> gp_y)
  **  ((( &( "gp_x" ) )) # Int  |-> gp_x)
|--
  “ ((-point_bound) <= b_x) ”
.

Definition cmp_polar_partial_solve_wit_2_pure_split_goal_6 :=
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (cr: Z)  (PreH1 : (gp_x <= INT_MAX)) (PreH2 : (gp_y <= INT_MAX)) (PreH3 : (a_x <= INT_MAX)) (PreH4 : (a_y <= INT_MAX)) (PreH5 : (b_x <= INT_MAX)) (PreH6 : (b_y <= INT_MAX)) (PreH7 : (cr <= INT_MAX)) (PreH8 : (gp_x >= INT_MIN)) (PreH9 : (gp_y >= INT_MIN)) (PreH10 : (a_x >= INT_MIN)) (PreH11 : (a_y >= INT_MIN)) (PreH12 : (b_x >= INT_MIN)) (PreH13 : (b_y >= INT_MIN)) (PreH14 : (cr >= INT_MIN)) (PreH15 : (cr = (point_cross ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y)))))) (PreH16 : (cr >= 0)) (PreH17 : (cr <= 0)) (PreH18 : (point_colinear (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )) (PreH19 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH20 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH21 : (point_in_bound (point_mk (b_x) (b_y)) )) (PreH22 : (point_polar_cmp_safe_pair (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )),
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "cr" ) )) # Int  |-> cr)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "gp_y" ) )) # Int  |-> gp_y)
  **  ((( &( "gp_x" ) )) # Int  |-> gp_x)
|--
  “ (b_x <= point_bound) ”
.

Definition cmp_polar_partial_solve_wit_2_pure_split_goal_7 :=
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (cr: Z)  (PreH1 : (gp_x <= INT_MAX)) (PreH2 : (gp_y <= INT_MAX)) (PreH3 : (a_x <= INT_MAX)) (PreH4 : (a_y <= INT_MAX)) (PreH5 : (b_x <= INT_MAX)) (PreH6 : (b_y <= INT_MAX)) (PreH7 : (cr <= INT_MAX)) (PreH8 : (gp_x >= INT_MIN)) (PreH9 : (gp_y >= INT_MIN)) (PreH10 : (a_x >= INT_MIN)) (PreH11 : (a_y >= INT_MIN)) (PreH12 : (b_x >= INT_MIN)) (PreH13 : (b_y >= INT_MIN)) (PreH14 : (cr >= INT_MIN)) (PreH15 : (cr = (point_cross ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y)))))) (PreH16 : (cr >= 0)) (PreH17 : (cr <= 0)) (PreH18 : (point_colinear (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )) (PreH19 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH20 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH21 : (point_in_bound (point_mk (b_x) (b_y)) )) (PreH22 : (point_polar_cmp_safe_pair (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )),
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "cr" ) )) # Int  |-> cr)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "gp_y" ) )) # Int  |-> gp_y)
  **  ((( &( "gp_x" ) )) # Int  |-> gp_x)
|--
  “ ((-point_bound) <= b_y) ”
.

Definition cmp_polar_partial_solve_wit_2_pure_split_goal_8 :=
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (cr: Z)  (PreH1 : (gp_x <= INT_MAX)) (PreH2 : (gp_y <= INT_MAX)) (PreH3 : (a_x <= INT_MAX)) (PreH4 : (a_y <= INT_MAX)) (PreH5 : (b_x <= INT_MAX)) (PreH6 : (b_y <= INT_MAX)) (PreH7 : (cr <= INT_MAX)) (PreH8 : (gp_x >= INT_MIN)) (PreH9 : (gp_y >= INT_MIN)) (PreH10 : (a_x >= INT_MIN)) (PreH11 : (a_y >= INT_MIN)) (PreH12 : (b_x >= INT_MIN)) (PreH13 : (b_y >= INT_MIN)) (PreH14 : (cr >= INT_MIN)) (PreH15 : (cr = (point_cross ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y)))))) (PreH16 : (cr >= 0)) (PreH17 : (cr <= 0)) (PreH18 : (point_colinear (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )) (PreH19 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH20 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH21 : (point_in_bound (point_mk (b_x) (b_y)) )) (PreH22 : (point_polar_cmp_safe_pair (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )),
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "cr" ) )) # Int  |-> cr)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "gp_y" ) )) # Int  |-> gp_y)
  **  ((( &( "gp_x" ) )) # Int  |-> gp_x)
|--
  “ (b_y <= point_bound) ”
.

Definition cmp_polar_partial_solve_wit_2_pure_split_goal_9 :=
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (cr: Z)  (PreH1 : (gp_x <= INT_MAX)) (PreH2 : (gp_y <= INT_MAX)) (PreH3 : (a_x <= INT_MAX)) (PreH4 : (a_y <= INT_MAX)) (PreH5 : (b_x <= INT_MAX)) (PreH6 : (b_y <= INT_MAX)) (PreH7 : (cr <= INT_MAX)) (PreH8 : (gp_x >= INT_MIN)) (PreH9 : (gp_y >= INT_MIN)) (PreH10 : (a_x >= INT_MIN)) (PreH11 : (a_y >= INT_MIN)) (PreH12 : (b_x >= INT_MIN)) (PreH13 : (b_y >= INT_MIN)) (PreH14 : (cr >= INT_MIN)) (PreH15 : (cr = (point_cross ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y)))))) (PreH16 : (cr >= 0)) (PreH17 : (cr <= 0)) (PreH18 : (point_colinear (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )) (PreH19 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH20 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH21 : (point_in_bound (point_mk (b_x) (b_y)) )) (PreH22 : (point_polar_cmp_safe_pair (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )),
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "cr" ) )) # Int  |-> cr)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "gp_y" ) )) # Int  |-> gp_y)
  **  ((( &( "gp_x" ) )) # Int  |-> gp_x)
|--
  “ ((-point_bound) <= gp_x) ”
.

Definition cmp_polar_partial_solve_wit_2_pure_split_goal_10 :=
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (cr: Z)  (PreH1 : (gp_x <= INT_MAX)) (PreH2 : (gp_y <= INT_MAX)) (PreH3 : (a_x <= INT_MAX)) (PreH4 : (a_y <= INT_MAX)) (PreH5 : (b_x <= INT_MAX)) (PreH6 : (b_y <= INT_MAX)) (PreH7 : (cr <= INT_MAX)) (PreH8 : (gp_x >= INT_MIN)) (PreH9 : (gp_y >= INT_MIN)) (PreH10 : (a_x >= INT_MIN)) (PreH11 : (a_y >= INT_MIN)) (PreH12 : (b_x >= INT_MIN)) (PreH13 : (b_y >= INT_MIN)) (PreH14 : (cr >= INT_MIN)) (PreH15 : (cr = (point_cross ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y)))))) (PreH16 : (cr >= 0)) (PreH17 : (cr <= 0)) (PreH18 : (point_colinear (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )) (PreH19 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH20 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH21 : (point_in_bound (point_mk (b_x) (b_y)) )) (PreH22 : (point_polar_cmp_safe_pair (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )),
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "cr" ) )) # Int  |-> cr)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "gp_y" ) )) # Int  |-> gp_y)
  **  ((( &( "gp_x" ) )) # Int  |-> gp_x)
|--
  “ (gp_x <= point_bound) ”
.

Definition cmp_polar_partial_solve_wit_2_pure_split_goal_11 :=
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (cr: Z)  (PreH1 : (gp_x <= INT_MAX)) (PreH2 : (gp_y <= INT_MAX)) (PreH3 : (a_x <= INT_MAX)) (PreH4 : (a_y <= INT_MAX)) (PreH5 : (b_x <= INT_MAX)) (PreH6 : (b_y <= INT_MAX)) (PreH7 : (cr <= INT_MAX)) (PreH8 : (gp_x >= INT_MIN)) (PreH9 : (gp_y >= INT_MIN)) (PreH10 : (a_x >= INT_MIN)) (PreH11 : (a_y >= INT_MIN)) (PreH12 : (b_x >= INT_MIN)) (PreH13 : (b_y >= INT_MIN)) (PreH14 : (cr >= INT_MIN)) (PreH15 : (cr = (point_cross ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y)))))) (PreH16 : (cr >= 0)) (PreH17 : (cr <= 0)) (PreH18 : (point_colinear (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )) (PreH19 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH20 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH21 : (point_in_bound (point_mk (b_x) (b_y)) )) (PreH22 : (point_polar_cmp_safe_pair (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )),
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "cr" ) )) # Int  |-> cr)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "gp_y" ) )) # Int  |-> gp_y)
  **  ((( &( "gp_x" ) )) # Int  |-> gp_x)
|--
  “ ((-point_bound) <= gp_y) ”
.

Definition cmp_polar_partial_solve_wit_2_pure_split_goal_12 :=
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (cr: Z)  (PreH1 : (gp_x <= INT_MAX)) (PreH2 : (gp_y <= INT_MAX)) (PreH3 : (a_x <= INT_MAX)) (PreH4 : (a_y <= INT_MAX)) (PreH5 : (b_x <= INT_MAX)) (PreH6 : (b_y <= INT_MAX)) (PreH7 : (cr <= INT_MAX)) (PreH8 : (gp_x >= INT_MIN)) (PreH9 : (gp_y >= INT_MIN)) (PreH10 : (a_x >= INT_MIN)) (PreH11 : (a_y >= INT_MIN)) (PreH12 : (b_x >= INT_MIN)) (PreH13 : (b_y >= INT_MIN)) (PreH14 : (cr >= INT_MIN)) (PreH15 : (cr = (point_cross ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y)))))) (PreH16 : (cr >= 0)) (PreH17 : (cr <= 0)) (PreH18 : (point_colinear (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )) (PreH19 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH20 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH21 : (point_in_bound (point_mk (b_x) (b_y)) )) (PreH22 : (point_polar_cmp_safe_pair (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )),
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "cr" ) )) # Int  |-> cr)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "gp_y" ) )) # Int  |-> gp_y)
  **  ((( &( "gp_x" ) )) # Int  |-> gp_x)
|--
  “ (gp_y <= point_bound) ”
.

Definition cmp_polar_partial_solve_wit_2_aux :=
forall (gp_x: Z) (gp_y: Z) (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z) (cr: Z)  (PreH1 : (cr = (point_cross ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y)))))) (PreH2 : (cr >= 0)) (PreH3 : (cr <= 0)) (PreH4 : (point_colinear (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )) (PreH5 : (point_in_bound (point_mk (gp_x) (gp_y)) )) (PreH6 : (point_in_bound (point_mk (a_x) (a_y)) )) (PreH7 : (point_in_bound (point_mk (b_x) (b_y)) )) (PreH8 : (point_polar_cmp_safe_pair (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) )),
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
  &&  “ ((-point_bound) <= gp_x) ”
  &&  “ (gp_x <= point_bound) ”
  &&  “ ((-point_bound) <= gp_y) ”
  &&  “ (gp_y <= point_bound) ”
  &&  “ (cr = (point_cross ((point_mk (gp_x) (gp_y))) ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y))))) ”
  &&  “ (cr >= 0) ”
  &&  “ (cr <= 0) ”
  &&  “ (point_colinear (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) ) ”
  &&  “ (point_in_bound (point_mk (gp_x) (gp_y)) ) ”
  &&  “ (point_in_bound (point_mk (a_x) (a_y)) ) ”
  &&  “ (point_in_bound (point_mk (b_x) (b_y)) ) ”
  &&  “ (point_polar_cmp_safe_pair (point_mk (gp_x) (gp_y)) (point_mk (a_x) (a_y)) (point_mk (b_x) (b_y)) ) ”
  &&  emp
.

Definition cmp_polar_partial_solve_wit_2 := cmp_polar_partial_solve_wit_2_pure -> cmp_polar_partial_solve_wit_2_aux.

(*----- Function build_hull_from_sorted_tail_dedup -----*)

Definition build_hull_from_sorted_tail_dedup_safety_wit_1 :=
forall (pivot0: Point) (l: (@list Point)) (n_full: Z) (X: (unit -> ((@list Point) -> Prop))) (pivot: Z) (sorted_tail: Z) (tail_n: Z) (hull: Z)  (PreH1 : (1 <= tail_n)) (PreH2 : (tail_n < INT_MAX)) (PreH3 : ((tail_n + 1 ) <= n_full)) (PreH4 : (tail_n = ((@Zlength Point) (l)))) (PreH5 : (point_polar_sorted pivot0 l )) (PreH6 : (leftmost pivot0 ((@rev Point) (l)) )) (PreH7 : (point_in_bound pivot0 )) (PreH8 : (points_in_bound l )) (PreH9 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (empty_point_stack)) (build_hull (pivot0) (l)) X )),
  ((( &( "pivot" ) )) # Ptr  |-> pivot)
  **  ((( &( "sorted_tail" ) )) # Ptr  |-> sorted_tail)
  **  ((( &( "tail_n" ) )) # Int  |-> tail_n)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  (store_point pivot pivot0 )
  **  (PointArray.full sorted_tail tail_n l )
  **  (PointArray.undef_seg hull 0 (tail_n + 1 ) )
  **  (PointArray.undef_seg hull (tail_n + 1 ) n_full )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition build_hull_from_sorted_tail_dedup_safety_wit_2 :=
forall (pivot0: Point) (l: (@list Point)) (n_full: Z) (X: (unit -> ((@list Point) -> Prop))) (pivot: Z) (sorted_tail: Z) (tail_n: Z) (hull: Z)  (PreH1 : (1 <= tail_n)) (PreH2 : (tail_n < INT_MAX)) (PreH3 : ((tail_n + 1 ) <= n_full)) (PreH4 : (tail_n = ((@Zlength Point) (l)))) (PreH5 : (point_polar_sorted pivot0 l )) (PreH6 : (leftmost pivot0 ((@rev Point) (l)) )) (PreH7 : (point_in_bound pivot0 )) (PreH8 : (points_in_bound l )) (PreH9 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (empty_point_stack)) (build_hull (pivot0) (l)) X )),
  ((&(((hull + (0 * sizeof( "Point" ))))  # "Point" ->ₛ "x")) # Int  |-> (point_x (pivot0)))
  **  (PointArray.undef_seg hull (0 + 1 ) (tail_n + 1 ) )
  **  ((&(((hull + (0 * sizeof( "Point" ))))  # "Point" ->ₛ "y")) # Int  |->_)
  **  ((&((pivot)  # "Point" ->ₛ "x")) # Int  |-> (point_x (pivot0)))
  **  ((&((pivot)  # "Point" ->ₛ "y")) # Int  |-> (point_y (pivot0)))
  **  ((( &( "pivot" ) )) # Ptr  |-> pivot)
  **  ((( &( "sorted_tail" ) )) # Ptr  |-> sorted_tail)
  **  ((( &( "tail_n" ) )) # Int  |-> tail_n)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  (PointArray.full sorted_tail tail_n l )
  **  (PointArray.undef_seg hull (tail_n + 1 ) n_full )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition build_hull_from_sorted_tail_dedup_safety_wit_3 :=
forall (pivot0: Point) (l: (@list Point)) (n_full: Z) (X: (unit -> ((@list Point) -> Prop))) (pivot: Z) (sorted_tail: Z) (tail_n: Z) (hull: Z)  (PreH1 : (1 <= tail_n)) (PreH2 : (tail_n < INT_MAX)) (PreH3 : ((tail_n + 1 ) <= n_full)) (PreH4 : (tail_n = ((@Zlength Point) (l)))) (PreH5 : (point_polar_sorted pivot0 l )) (PreH6 : (leftmost pivot0 ((@rev Point) (l)) )) (PreH7 : (point_in_bound pivot0 )) (PreH8 : (points_in_bound l )) (PreH9 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (empty_point_stack)) (build_hull (pivot0) (l)) X )),
  ((( &( "top" ) )) # Int  |->_)
  **  ((&(((hull + (0 * sizeof( "Point" ))))  # "Point" ->ₛ "x")) # Int  |-> (point_x (pivot0)))
  **  (PointArray.undef_seg hull (0 + 1 ) (tail_n + 1 ) )
  **  ((&(((hull + (0 * sizeof( "Point" ))))  # "Point" ->ₛ "y")) # Int  |-> (point_y (pivot0)))
  **  ((&((pivot)  # "Point" ->ₛ "x")) # Int  |-> (point_x (pivot0)))
  **  ((&((pivot)  # "Point" ->ₛ "y")) # Int  |-> (point_y (pivot0)))
  **  ((( &( "pivot" ) )) # Ptr  |-> pivot)
  **  ((( &( "sorted_tail" ) )) # Ptr  |-> sorted_tail)
  **  ((( &( "tail_n" ) )) # Int  |-> tail_n)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  (PointArray.full sorted_tail tail_n l )
  **  (PointArray.undef_seg hull (tail_n + 1 ) n_full )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition build_hull_from_sorted_tail_dedup_safety_wit_4 :=
forall (pivot0: Point) (l: (@list Point)) (n_full: Z) (X: (unit -> ((@list Point) -> Prop))) (pivot: Z) (sorted_tail: Z) (tail_n: Z) (hull: Z)  (PreH1 : (1 <= tail_n)) (PreH2 : (tail_n < INT_MAX)) (PreH3 : ((tail_n + 1 ) <= n_full)) (PreH4 : (tail_n = ((@Zlength Point) (l)))) (PreH5 : (point_polar_sorted pivot0 l )) (PreH6 : (leftmost pivot0 ((@rev Point) (l)) )) (PreH7 : (point_in_bound pivot0 )) (PreH8 : (points_in_bound l )) (PreH9 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (empty_point_stack)) (build_hull (pivot0) (l)) X )),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "top" ) )) # Int  |-> 0)
  **  ((&(((hull + (0 * sizeof( "Point" ))))  # "Point" ->ₛ "x")) # Int  |-> (point_x (pivot0)))
  **  (PointArray.undef_seg hull (0 + 1 ) (tail_n + 1 ) )
  **  ((&(((hull + (0 * sizeof( "Point" ))))  # "Point" ->ₛ "y")) # Int  |-> (point_y (pivot0)))
  **  ((&((pivot)  # "Point" ->ₛ "x")) # Int  |-> (point_x (pivot0)))
  **  ((&((pivot)  # "Point" ->ₛ "y")) # Int  |-> (point_y (pivot0)))
  **  ((( &( "pivot" ) )) # Ptr  |-> pivot)
  **  ((( &( "sorted_tail" ) )) # Ptr  |-> sorted_tail)
  **  ((( &( "tail_n" ) )) # Int  |-> tail_n)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  (PointArray.full sorted_tail tail_n l )
  **  (PointArray.undef_seg hull (tail_n + 1 ) n_full )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition build_hull_from_sorted_tail_dedup_safety_wit_5 :=
forall (pivot0: Point) (l: (@list Point)) (n_full: Z) (X: (unit -> ((@list Point) -> Prop))) (pivot: Z) (sorted_tail: Z) (tail_n: Z) (hull: Z) (stk: (@list Point)) (i: Z) (top: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < tail_n)) (PreH3 : (top <= i)) (PreH4 : (0 <= tail_n)) (PreH5 : (tail_n < INT_MAX)) (PreH6 : (tail_n = ((@Zlength Point) (l)))) (PreH7 : ((top + 1 ) = ((@Zlength Point) (((@rev Point) (stk)))))) (PreH8 : ((tail_n + 1 ) <= n_full)) (PreH9 : (point_polar_sorted pivot0 l )) (PreH10 : (point_in_bound pivot0 )) (PreH11 : (points_in_bound l )) (PreH12 : (points_in_bound ((@rev Point) (stk)) )) (PreH13 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) (build_hull_c_step (l) (i)) X )),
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
  **  (PointArray.undef_seg hull (tail_n + 1 ) n_full )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition build_hull_from_sorted_tail_dedup_safety_wit_6 :=
forall (pivot0: Point) (l: (@list Point)) (n_full: Z) (X: (unit -> ((@list Point) -> Prop))) (pivot: Z) (sorted_tail: Z) (tail_n: Z) (hull: Z) (stk: (@list Point)) (i: Z) (top: Z)  (PreH1 : (top >= 1)) (PreH2 : (0 <= i)) (PreH3 : (i < tail_n)) (PreH4 : (top <= i)) (PreH5 : (0 <= tail_n)) (PreH6 : (tail_n < INT_MAX)) (PreH7 : (tail_n = ((@Zlength Point) (l)))) (PreH8 : ((top + 1 ) = ((@Zlength Point) (((@rev Point) (stk)))))) (PreH9 : ((tail_n + 1 ) <= n_full)) (PreH10 : (point_polar_sorted pivot0 l )) (PreH11 : (point_in_bound pivot0 )) (PreH12 : (points_in_bound l )) (PreH13 : (points_in_bound ((@rev Point) (stk)) )) (PreH14 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) (build_hull_c_step (l) (i)) X )),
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
  **  (PointArray.undef_seg hull (tail_n + 1 ) n_full )
|--
  “ ((top - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (top - 1 )) ”
.

Definition build_hull_from_sorted_tail_dedup_safety_wit_7 :=
forall (pivot0: Point) (l: (@list Point)) (n_full: Z) (X: (unit -> ((@list Point) -> Prop))) (pivot: Z) (sorted_tail: Z) (tail_n: Z) (hull: Z) (stk: (@list Point)) (i: Z) (top: Z)  (PreH1 : (top >= 1)) (PreH2 : (0 <= i)) (PreH3 : (i < tail_n)) (PreH4 : (top <= i)) (PreH5 : (0 <= tail_n)) (PreH6 : (tail_n < INT_MAX)) (PreH7 : (tail_n = ((@Zlength Point) (l)))) (PreH8 : ((top + 1 ) = ((@Zlength Point) (((@rev Point) (stk)))))) (PreH9 : ((tail_n + 1 ) <= n_full)) (PreH10 : (point_polar_sorted pivot0 l )) (PreH11 : (point_in_bound pivot0 )) (PreH12 : (points_in_bound l )) (PreH13 : (points_in_bound ((@rev Point) (stk)) )) (PreH14 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) (build_hull_c_step (l) (i)) X )),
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
  **  (PointArray.undef_seg hull (tail_n + 1 ) n_full )
|--
  “ ((top - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (top - 1 )) ”
.

Definition build_hull_from_sorted_tail_dedup_safety_wit_8 :=
forall (pivot0: Point) (l: (@list Point)) (n_full: Z) (X: (unit -> ((@list Point) -> Prop))) (pivot: Z) (sorted_tail: Z) (tail_n: Z) (hull: Z) (stk: (@list Point)) (i: Z) (top: Z)  (PreH1 : (top >= 1)) (PreH2 : (0 <= i)) (PreH3 : (i < tail_n)) (PreH4 : (top <= i)) (PreH5 : (0 <= tail_n)) (PreH6 : (tail_n < INT_MAX)) (PreH7 : (tail_n = ((@Zlength Point) (l)))) (PreH8 : ((top + 1 ) = ((@Zlength Point) (((@rev Point) (stk)))))) (PreH9 : ((tail_n + 1 ) <= n_full)) (PreH10 : (point_polar_sorted pivot0 l )) (PreH11 : (point_in_bound pivot0 )) (PreH12 : (points_in_bound l )) (PreH13 : (points_in_bound ((@rev Point) (stk)) )) (PreH14 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) (build_hull_c_step (l) (i)) X )),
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
  **  (PointArray.undef_seg hull (tail_n + 1 ) n_full )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition build_hull_from_sorted_tail_dedup_safety_wit_9 :=
forall (pivot0: Point) (l: (@list Point)) (n_full: Z) (X: (unit -> ((@list Point) -> Prop))) (pivot: Z) (sorted_tail: Z) (tail_n: Z) (hull: Z) (stk: (@list Point)) (i: Z) (top: Z)  (PreH1 : (top >= 1)) (PreH2 : (0 <= i)) (PreH3 : (i < tail_n)) (PreH4 : (top <= i)) (PreH5 : (0 <= tail_n)) (PreH6 : (tail_n < INT_MAX)) (PreH7 : (tail_n = ((@Zlength Point) (l)))) (PreH8 : ((top + 1 ) = ((@Zlength Point) (((@rev Point) (stk)))))) (PreH9 : ((tail_n + 1 ) <= n_full)) (PreH10 : (point_polar_sorted pivot0 l )) (PreH11 : (point_in_bound pivot0 )) (PreH12 : (points_in_bound l )) (PreH13 : (points_in_bound ((@rev Point) (stk)) )) (PreH14 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) (build_hull_c_step (l) (i)) X )),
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
  **  (PointArray.undef_seg hull (tail_n + 1 ) n_full )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition build_hull_from_sorted_tail_dedup_safety_wit_10 :=
forall (pivot0: Point) (l: (@list Point)) (n_full: Z) (X: (unit -> ((@list Point) -> Prop))) (pivot: Z) (sorted_tail: Z) (tail_n: Z) (hull: Z) (stk: (@list Point)) (i: Z) (top: Z) (retval: Z)  `(Inhabited Point) (PreH1 : (retval = (point_cross_by_value ((point_x ((Znth ((top - 1 ) - 0 ) ((@rev Point) (stk)) inhabitant)))) ((point_y ((Znth ((top - 1 ) - 0 ) ((@rev Point) (stk)) inhabitant)))) ((point_x ((Znth (top - 0 ) ((@rev Point) (stk)) inhabitant)))) ((point_y ((Znth (top - 0 ) ((@rev Point) (stk)) inhabitant)))) ((point_x ((Znth i l inhabitant)))) ((point_y ((Znth i l inhabitant))))))) (PreH2 : (top >= 1)) (PreH3 : (0 <= i)) (PreH4 : (i < tail_n)) (PreH5 : (top <= i)) (PreH6 : (0 <= tail_n)) (PreH7 : (tail_n < INT_MAX)) (PreH8 : (tail_n = ((@Zlength Point) (l)))) (PreH9 : ((top + 1 ) = ((@Zlength Point) (((@rev Point) (stk)))))) (PreH10 : ((tail_n + 1 ) <= n_full)) (PreH11 : (point_polar_sorted pivot0 l )) (PreH12 : (point_in_bound pivot0 )) (PreH13 : (points_in_bound l )) (PreH14 : (points_in_bound ((@rev Point) (stk)) )) (PreH15 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) (build_hull_c_step (l) (i)) X )),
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
  **  (PointArray.undef_seg hull (tail_n + 1 ) n_full )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition build_hull_from_sorted_tail_dedup_safety_wit_11 :=
forall (pivot0: Point) (l: (@list Point)) (n_full: Z) (X: (unit -> ((@list Point) -> Prop))) (pivot: Z) (sorted_tail: Z) (tail_n: Z) (hull: Z) (stk: (@list Point)) (i: Z) (top: Z) (retval: Z)  `(Inhabited Point) (PreH1 : (retval <= 0)) (PreH2 : (retval = (point_cross_by_value ((point_x ((Znth ((top - 1 ) - 0 ) ((@rev Point) (stk)) inhabitant)))) ((point_y ((Znth ((top - 1 ) - 0 ) ((@rev Point) (stk)) inhabitant)))) ((point_x ((Znth (top - 0 ) ((@rev Point) (stk)) inhabitant)))) ((point_y ((Znth (top - 0 ) ((@rev Point) (stk)) inhabitant)))) ((point_x ((Znth i l inhabitant)))) ((point_y ((Znth i l inhabitant))))))) (PreH3 : (top >= 1)) (PreH4 : (0 <= i)) (PreH5 : (i < tail_n)) (PreH6 : (top <= i)) (PreH7 : (0 <= tail_n)) (PreH8 : (tail_n < INT_MAX)) (PreH9 : (tail_n = ((@Zlength Point) (l)))) (PreH10 : ((top + 1 ) = ((@Zlength Point) (((@rev Point) (stk)))))) (PreH11 : ((tail_n + 1 ) <= n_full)) (PreH12 : (point_polar_sorted pivot0 l )) (PreH13 : (point_in_bound pivot0 )) (PreH14 : (points_in_bound l )) (PreH15 : (points_in_bound ((@rev Point) (stk)) )) (PreH16 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) (build_hull_c_step (l) (i)) X )),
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
  **  (PointArray.undef_seg hull (tail_n + 1 ) n_full )
|--
  “ ((top - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (top - 1 )) ”
.

Definition build_hull_from_sorted_tail_dedup_safety_wit_12 :=
forall (pivot0: Point) (l: (@list Point)) (n_full: Z) (X: (unit -> ((@list Point) -> Prop))) (pivot: Z) (sorted_tail: Z) (tail_n: Z) (hull: Z) (stk: (@list Point)) (i: Z) (top: Z) (retval: Z)  `(Inhabited Point) (PreH1 : (retval <= 0)) (PreH2 : (retval = (point_cross_by_value ((point_x ((Znth ((top - 1 ) - 0 ) ((@rev Point) (stk)) inhabitant)))) ((point_y ((Znth ((top - 1 ) - 0 ) ((@rev Point) (stk)) inhabitant)))) ((point_x ((Znth (top - 0 ) ((@rev Point) (stk)) inhabitant)))) ((point_y ((Znth (top - 0 ) ((@rev Point) (stk)) inhabitant)))) ((point_x ((Znth i l inhabitant)))) ((point_y ((Znth i l inhabitant))))))) (PreH3 : (top >= 1)) (PreH4 : (0 <= i)) (PreH5 : (i < tail_n)) (PreH6 : (top <= i)) (PreH7 : (0 <= tail_n)) (PreH8 : (tail_n < INT_MAX)) (PreH9 : (tail_n = ((@Zlength Point) (l)))) (PreH10 : ((top + 1 ) = ((@Zlength Point) (((@rev Point) (stk)))))) (PreH11 : ((tail_n + 1 ) <= n_full)) (PreH12 : (point_polar_sorted pivot0 l )) (PreH13 : (point_in_bound pivot0 )) (PreH14 : (points_in_bound l )) (PreH15 : (points_in_bound ((@rev Point) (stk)) )) (PreH16 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) (build_hull_c_step (l) (i)) X )),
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
  **  (PointArray.undef_seg hull (tail_n + 1 ) n_full )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition build_hull_from_sorted_tail_dedup_safety_wit_13 :=
forall (pivot0: Point) (l: (@list Point)) (n_full: Z) (X: (unit -> ((@list Point) -> Prop))) (pivot: Z) (sorted_tail: Z) (tail_n: Z) (hull: Z) (stk: (@list Point)) (i: Z) (top: Z)  (PreH1 : (top < 1)) (PreH2 : (0 <= i)) (PreH3 : (i < tail_n)) (PreH4 : (top <= i)) (PreH5 : (0 <= tail_n)) (PreH6 : (tail_n < INT_MAX)) (PreH7 : (tail_n = ((@Zlength Point) (l)))) (PreH8 : ((top + 1 ) = ((@Zlength Point) (((@rev Point) (stk)))))) (PreH9 : ((tail_n + 1 ) <= n_full)) (PreH10 : (point_polar_sorted pivot0 l )) (PreH11 : (point_in_bound pivot0 )) (PreH12 : (points_in_bound l )) (PreH13 : (points_in_bound ((@rev Point) (stk)) )) (PreH14 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) (build_hull_c_step (l) (i)) X )),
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
  **  (PointArray.undef_seg hull (tail_n + 1 ) n_full )
|--
  “ ((top + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (top + 1 )) ”
.

Definition build_hull_from_sorted_tail_dedup_safety_wit_14 :=
forall (pivot0: Point) (l: (@list Point)) (n_full: Z) (X: (unit -> ((@list Point) -> Prop))) (pivot: Z) (sorted_tail: Z) (tail_n: Z) (hull: Z) (stk: (@list Point)) (i: Z) (top: Z)  (PreH1 : (top < 1)) (PreH2 : (0 <= i)) (PreH3 : (i < tail_n)) (PreH4 : (top <= i)) (PreH5 : (0 <= tail_n)) (PreH6 : (tail_n < INT_MAX)) (PreH7 : (tail_n = ((@Zlength Point) (l)))) (PreH8 : ((top + 1 ) = ((@Zlength Point) (((@rev Point) (stk)))))) (PreH9 : ((tail_n + 1 ) <= n_full)) (PreH10 : (point_polar_sorted pivot0 l )) (PreH11 : (point_in_bound pivot0 )) (PreH12 : (points_in_bound l )) (PreH13 : (points_in_bound ((@rev Point) (stk)) )) (PreH14 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) (build_hull_c_step (l) (i)) X )),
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
  **  (PointArray.undef_seg hull (tail_n + 1 ) n_full )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition build_hull_from_sorted_tail_dedup_safety_wit_15 :=
forall (pivot0: Point) (l: (@list Point)) (n_full: Z) (X: (unit -> ((@list Point) -> Prop))) (pivot: Z) (sorted_tail: Z) (tail_n: Z) (hull: Z) (stk: (@list Point)) (i: Z) (top: Z) (retval: Z)  `(Inhabited Point) (PreH1 : (retval > 0)) (PreH2 : (retval = (point_cross_by_value ((point_x ((Znth ((top - 1 ) - 0 ) ((@rev Point) (stk)) inhabitant)))) ((point_y ((Znth ((top - 1 ) - 0 ) ((@rev Point) (stk)) inhabitant)))) ((point_x ((Znth (top - 0 ) ((@rev Point) (stk)) inhabitant)))) ((point_y ((Znth (top - 0 ) ((@rev Point) (stk)) inhabitant)))) ((point_x ((Znth i l inhabitant)))) ((point_y ((Znth i l inhabitant))))))) (PreH3 : (top >= 1)) (PreH4 : (0 <= i)) (PreH5 : (i < tail_n)) (PreH6 : (top <= i)) (PreH7 : (0 <= tail_n)) (PreH8 : (tail_n < INT_MAX)) (PreH9 : (tail_n = ((@Zlength Point) (l)))) (PreH10 : ((top + 1 ) = ((@Zlength Point) (((@rev Point) (stk)))))) (PreH11 : ((tail_n + 1 ) <= n_full)) (PreH12 : (point_polar_sorted pivot0 l )) (PreH13 : (point_in_bound pivot0 )) (PreH14 : (points_in_bound l )) (PreH15 : (points_in_bound ((@rev Point) (stk)) )) (PreH16 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) (build_hull_c_step (l) (i)) X )),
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
  **  (PointArray.undef_seg hull (tail_n + 1 ) n_full )
|--
  “ ((top + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (top + 1 )) ”
.

Definition build_hull_from_sorted_tail_dedup_safety_wit_16 :=
forall (pivot0: Point) (l: (@list Point)) (n_full: Z) (X: (unit -> ((@list Point) -> Prop))) (pivot: Z) (sorted_tail: Z) (tail_n: Z) (hull: Z) (stk: (@list Point)) (i: Z) (top: Z) (retval: Z)  `(Inhabited Point) (PreH1 : (retval > 0)) (PreH2 : (retval = (point_cross_by_value ((point_x ((Znth ((top - 1 ) - 0 ) ((@rev Point) (stk)) inhabitant)))) ((point_y ((Znth ((top - 1 ) - 0 ) ((@rev Point) (stk)) inhabitant)))) ((point_x ((Znth (top - 0 ) ((@rev Point) (stk)) inhabitant)))) ((point_y ((Znth (top - 0 ) ((@rev Point) (stk)) inhabitant)))) ((point_x ((Znth i l inhabitant)))) ((point_y ((Znth i l inhabitant))))))) (PreH3 : (top >= 1)) (PreH4 : (0 <= i)) (PreH5 : (i < tail_n)) (PreH6 : (top <= i)) (PreH7 : (0 <= tail_n)) (PreH8 : (tail_n < INT_MAX)) (PreH9 : (tail_n = ((@Zlength Point) (l)))) (PreH10 : ((top + 1 ) = ((@Zlength Point) (((@rev Point) (stk)))))) (PreH11 : ((tail_n + 1 ) <= n_full)) (PreH12 : (point_polar_sorted pivot0 l )) (PreH13 : (point_in_bound pivot0 )) (PreH14 : (points_in_bound l )) (PreH15 : (points_in_bound ((@rev Point) (stk)) )) (PreH16 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) (build_hull_c_step (l) (i)) X )),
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
  **  (PointArray.undef_seg hull (tail_n + 1 ) n_full )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition build_hull_from_sorted_tail_dedup_safety_wit_17 :=
forall (pivot0: Point) (l: (@list Point)) (n_full: Z) (X: (unit -> ((@list Point) -> Prop))) (pivot: Z) (sorted_tail: Z) (tail_n: Z) (hull: Z) (stk: (@list Point)) (i: Z) (top: Z)  `(Inhabited Point) (PreH1 : (top < 1)) (PreH2 : (0 <= i)) (PreH3 : (i < tail_n)) (PreH4 : (top <= i)) (PreH5 : (0 <= tail_n)) (PreH6 : (tail_n < INT_MAX)) (PreH7 : (tail_n = ((@Zlength Point) (l)))) (PreH8 : ((top + 1 ) = ((@Zlength Point) (((@rev Point) (stk)))))) (PreH9 : ((tail_n + 1 ) <= n_full)) (PreH10 : (point_polar_sorted pivot0 l )) (PreH11 : (point_in_bound pivot0 )) (PreH12 : (points_in_bound l )) (PreH13 : (points_in_bound ((@rev Point) (stk)) )) (PreH14 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) (build_hull_c_step (l) (i)) X )),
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
  **  (PointArray.undef_seg hull (tail_n + 1 ) n_full )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition build_hull_from_sorted_tail_dedup_safety_wit_18 :=
forall (pivot0: Point) (l: (@list Point)) (n_full: Z) (X: (unit -> ((@list Point) -> Prop))) (pivot: Z) (sorted_tail: Z) (tail_n: Z) (hull: Z) (stk: (@list Point)) (i: Z) (top: Z)  `(Inhabited Point) (PreH1 : (top < 1)) (PreH2 : (0 <= i)) (PreH3 : (i < tail_n)) (PreH4 : (top <= i)) (PreH5 : (0 <= tail_n)) (PreH6 : (tail_n < INT_MAX)) (PreH7 : (tail_n = ((@Zlength Point) (l)))) (PreH8 : ((top + 1 ) = ((@Zlength Point) (((@rev Point) (stk)))))) (PreH9 : ((tail_n + 1 ) <= n_full)) (PreH10 : (point_polar_sorted pivot0 l )) (PreH11 : (point_in_bound pivot0 )) (PreH12 : (points_in_bound l )) (PreH13 : (points_in_bound ((@rev Point) (stk)) )) (PreH14 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) (build_hull_c_step (l) (i)) X )),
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
  **  (PointArray.undef_seg hull (tail_n + 1 ) n_full )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition build_hull_from_sorted_tail_dedup_safety_wit_19 :=
forall (pivot0: Point) (l: (@list Point)) (n_full: Z) (X: (unit -> ((@list Point) -> Prop))) (pivot: Z) (sorted_tail: Z) (tail_n: Z) (hull: Z) (stk: (@list Point)) (i: Z) (top: Z) (retval: Z)  `(Inhabited Point) (PreH1 : (retval > 0)) (PreH2 : (retval = (point_cross_by_value ((point_x ((Znth ((top - 1 ) - 0 ) ((@rev Point) (stk)) inhabitant)))) ((point_y ((Znth ((top - 1 ) - 0 ) ((@rev Point) (stk)) inhabitant)))) ((point_x ((Znth (top - 0 ) ((@rev Point) (stk)) inhabitant)))) ((point_y ((Znth (top - 0 ) ((@rev Point) (stk)) inhabitant)))) ((point_x ((Znth i l inhabitant)))) ((point_y ((Znth i l inhabitant))))))) (PreH3 : (top >= 1)) (PreH4 : (0 <= i)) (PreH5 : (i < tail_n)) (PreH6 : (top <= i)) (PreH7 : (0 <= tail_n)) (PreH8 : (tail_n < INT_MAX)) (PreH9 : (tail_n = ((@Zlength Point) (l)))) (PreH10 : ((top + 1 ) = ((@Zlength Point) (((@rev Point) (stk)))))) (PreH11 : ((tail_n + 1 ) <= n_full)) (PreH12 : (point_polar_sorted pivot0 l )) (PreH13 : (point_in_bound pivot0 )) (PreH14 : (points_in_bound l )) (PreH15 : (points_in_bound ((@rev Point) (stk)) )) (PreH16 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) (build_hull_c_step (l) (i)) X )),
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
  **  (PointArray.undef_seg hull (tail_n + 1 ) n_full )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition build_hull_from_sorted_tail_dedup_safety_wit_20 :=
forall (pivot0: Point) (l: (@list Point)) (n_full: Z) (X: (unit -> ((@list Point) -> Prop))) (pivot: Z) (sorted_tail: Z) (tail_n: Z) (hull: Z) (stk: (@list Point)) (i: Z) (top: Z) (retval: Z)  `(Inhabited Point) (PreH1 : (retval > 0)) (PreH2 : (retval = (point_cross_by_value ((point_x ((Znth ((top - 1 ) - 0 ) ((@rev Point) (stk)) inhabitant)))) ((point_y ((Znth ((top - 1 ) - 0 ) ((@rev Point) (stk)) inhabitant)))) ((point_x ((Znth (top - 0 ) ((@rev Point) (stk)) inhabitant)))) ((point_y ((Znth (top - 0 ) ((@rev Point) (stk)) inhabitant)))) ((point_x ((Znth i l inhabitant)))) ((point_y ((Znth i l inhabitant))))))) (PreH3 : (top >= 1)) (PreH4 : (0 <= i)) (PreH5 : (i < tail_n)) (PreH6 : (top <= i)) (PreH7 : (0 <= tail_n)) (PreH8 : (tail_n < INT_MAX)) (PreH9 : (tail_n = ((@Zlength Point) (l)))) (PreH10 : ((top + 1 ) = ((@Zlength Point) (((@rev Point) (stk)))))) (PreH11 : ((tail_n + 1 ) <= n_full)) (PreH12 : (point_polar_sorted pivot0 l )) (PreH13 : (point_in_bound pivot0 )) (PreH14 : (points_in_bound l )) (PreH15 : (points_in_bound ((@rev Point) (stk)) )) (PreH16 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) (build_hull_c_step (l) (i)) X )),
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
  **  (PointArray.undef_seg hull (tail_n + 1 ) n_full )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition build_hull_from_sorted_tail_dedup_safety_wit_21 :=
forall (pivot0: Point) (l: (@list Point)) (n_full: Z) (X: (unit -> ((@list Point) -> Prop))) (pivot: Z) (sorted_tail: Z) (tail_n: Z) (hull: Z) (stk: (@list Point)) (i: Z) (top: Z)  (PreH1 : (i >= tail_n)) (PreH2 : (0 <= i)) (PreH3 : (i <= tail_n)) (PreH4 : (top <= i)) (PreH5 : (0 <= tail_n)) (PreH6 : (tail_n < INT_MAX)) (PreH7 : (tail_n = ((@Zlength Point) (l)))) (PreH8 : ((top + 1 ) = ((@Zlength Point) (((@rev Point) (stk)))))) (PreH9 : ((tail_n + 1 ) <= n_full)) (PreH10 : (point_polar_sorted pivot0 l )) (PreH11 : (point_in_bound pivot0 )) (PreH12 : (points_in_bound l )) (PreH13 : (points_in_bound ((@rev Point) (stk)) )) (PreH14 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) (build_hull_c_iter (l) (i)) X )),
  ((( &( "tail_n" ) )) # Int  |-> tail_n)
  **  ((( &( "top" ) )) # Int  |-> top)
  **  ((( &( "pivot" ) )) # Ptr  |-> pivot)
  **  ((( &( "sorted_tail" ) )) # Ptr  |-> sorted_tail)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  (store_point pivot pivot0 )
  **  (PointArray.full sorted_tail tail_n l )
  **  (PointArray.seg hull 0 (top + 1 ) ((@rev Point) (stk)) )
  **  (PointArray.undef_seg hull (top + 1 ) (tail_n + 1 ) )
  **  (PointArray.undef_seg hull (tail_n + 1 ) n_full )
|--
  “ ((top + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (top + 1 )) ”
.

Definition build_hull_from_sorted_tail_dedup_safety_wit_22 :=
forall (pivot0: Point) (l: (@list Point)) (n_full: Z) (X: (unit -> ((@list Point) -> Prop))) (pivot: Z) (sorted_tail: Z) (tail_n: Z) (hull: Z) (stk: (@list Point)) (i: Z) (top: Z)  (PreH1 : (i >= tail_n)) (PreH2 : (0 <= i)) (PreH3 : (i <= tail_n)) (PreH4 : (top <= i)) (PreH5 : (0 <= tail_n)) (PreH6 : (tail_n < INT_MAX)) (PreH7 : (tail_n = ((@Zlength Point) (l)))) (PreH8 : ((top + 1 ) = ((@Zlength Point) (((@rev Point) (stk)))))) (PreH9 : ((tail_n + 1 ) <= n_full)) (PreH10 : (point_polar_sorted pivot0 l )) (PreH11 : (point_in_bound pivot0 )) (PreH12 : (points_in_bound l )) (PreH13 : (points_in_bound ((@rev Point) (stk)) )) (PreH14 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) (build_hull_c_iter (l) (i)) X )),
  ((( &( "tail_n" ) )) # Int  |-> tail_n)
  **  ((( &( "top" ) )) # Int  |-> top)
  **  ((( &( "pivot" ) )) # Ptr  |-> pivot)
  **  ((( &( "sorted_tail" ) )) # Ptr  |-> sorted_tail)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  (store_point pivot pivot0 )
  **  (PointArray.full sorted_tail tail_n l )
  **  (PointArray.seg hull 0 (top + 1 ) ((@rev Point) (stk)) )
  **  (PointArray.undef_seg hull (top + 1 ) (tail_n + 1 ) )
  **  (PointArray.undef_seg hull (tail_n + 1 ) n_full )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition build_hull_from_sorted_tail_dedup_entail_wit_1 :=
(
forall (pivot0: Point) (l: (@list Point)) (n_full: Z) (X: (unit -> ((@list Point) -> Prop))) (pivot: Z) (sorted_tail: Z) (tail_n: Z) (hull: Z)  (PreH1 : (1 <= tail_n)) (PreH2 : (tail_n < INT_MAX)) (PreH3 : ((tail_n + 1 ) <= n_full)) (PreH4 : (tail_n = ((@Zlength Point) (l)))) (PreH5 : (point_polar_sorted pivot0 l )) (PreH6 : (leftmost pivot0 ((@rev Point) (l)) )) (PreH7 : (point_in_bound pivot0 )) (PreH8 : (points_in_bound l )) (PreH9 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (empty_point_stack)) (build_hull (pivot0) (l)) X )),
  ((&(((hull + (0 * sizeof( "Point" ))))  # "Point" ->ₛ "x")) # Int  |-> (point_x (pivot0)))
  **  (PointArray.undef_seg hull (0 + 1 ) (tail_n + 1 ) )
  **  ((&(((hull + (0 * sizeof( "Point" ))))  # "Point" ->ₛ "y")) # Int  |-> (point_y (pivot0)))
  **  ((&((pivot)  # "Point" ->ₛ "x")) # Int  |-> (point_x (pivot0)))
  **  ((&((pivot)  # "Point" ->ₛ "y")) # Int  |-> (point_y (pivot0)))
  **  (PointArray.full sorted_tail tail_n l )
  **  (PointArray.undef_seg hull (tail_n + 1 ) n_full )
|--
  EX (stk: (@list Point)) ,
  “ (0 <= 0) ”
  &&  “ (0 <= tail_n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= tail_n) ”
  &&  “ (tail_n < INT_MAX) ”
  &&  “ (tail_n = ((@Zlength Point) (l))) ”
  &&  “ ((0 + 1 ) = ((@Zlength Point) (((@rev Point) (stk))))) ”
  &&  “ ((tail_n + 1 ) <= n_full) ”
  &&  “ (point_polar_sorted pivot0 l ) ”
  &&  “ (point_in_bound pivot0 ) ”
  &&  “ (points_in_bound l ) ”
  &&  “ (points_in_bound ((@rev Point) (stk)) ) ”
  &&  “ ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) (build_hull_c_iter (l) (0)) X ) ”
  &&  (store_point pivot pivot0 )
  **  (PointArray.full sorted_tail tail_n l )
  **  (PointArray.seg hull 0 (0 + 1 ) ((@rev Point) (stk)) )
  **  (PointArray.undef_seg hull (0 + 1 ) (tail_n + 1 ) )
  **  (PointArray.undef_seg hull (tail_n + 1 ) n_full )
) \/
(
forall (pivot0: Point) (l: (@list Point)) (n_full: Z) (X: (unit -> ((@list Point) -> Prop))) (pivot: Z) (tail_n: Z) (hull: Z)  (PreH1 : ((point_y (pivot0)) <= INT_MAX)) (PreH2 : ((point_x (pivot0)) <= INT_MAX)) (PreH3 : ((point_y (pivot0)) >= INT_MIN)) (PreH4 : ((point_x (pivot0)) >= INT_MIN)) (PreH5 : (1 <= tail_n)) (PreH6 : (tail_n < INT_MAX)) (PreH7 : ((tail_n + 1 ) <= n_full)) (PreH8 : (tail_n = ((@Zlength Point) (l)))) (PreH9 : (point_polar_sorted pivot0 l )) (PreH10 : (leftmost pivot0 ((@rev Point) (l)) )) (PreH11 : (point_in_bound pivot0 )) (PreH12 : (points_in_bound l )) (PreH13 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (empty_point_stack)) (build_hull (pivot0) (l)) X )),
  ((&(((hull + (0 * sizeof( "Point" ))))  # "Point" ->ₛ "x")) # Int  |-> (point_x (pivot0)))
  **  (PointArray.undef_seg hull (0 + 1 ) (tail_n + 1 ) )
  **  ((&(((hull + (0 * sizeof( "Point" ))))  # "Point" ->ₛ "y")) # Int  |-> (point_y (pivot0)))
  **  ((&((pivot)  # "Point" ->ₛ "x")) # Int  |-> (point_x (pivot0)))
  **  ((&((pivot)  # "Point" ->ₛ "y")) # Int  |-> (point_y (pivot0)))
  **  (PointArray.undef_seg hull (tail_n + 1 ) n_full )
|--
  EX (stk: (@list Point)) ,
  “ (0 <= 0) ”
  &&  “ (0 <= tail_n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= tail_n) ”
  &&  “ (tail_n < INT_MAX) ”
  &&  “ (tail_n = ((@Zlength Point) (l))) ”
  &&  “ ((0 + 1 ) = ((@Zlength Point) (((@rev Point) (stk))))) ”
  &&  “ ((tail_n + 1 ) <= n_full) ”
  &&  “ (point_polar_sorted pivot0 l ) ”
  &&  “ (point_in_bound pivot0 ) ”
  &&  “ (points_in_bound l ) ”
  &&  “ (points_in_bound ((@rev Point) (stk)) ) ”
  &&  “ ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) (build_hull_c_iter (l) (0)) X ) ”
  &&  (store_point pivot pivot0 )
  **  (PointArray.seg hull 0 (0 + 1 ) ((@rev Point) (stk)) )
  **  (PointArray.undef_seg hull (0 + 1 ) (tail_n + 1 ) )
  **  (PointArray.undef_seg hull (tail_n + 1 ) n_full )
).

Definition build_hull_from_sorted_tail_dedup_entail_wit_2 :=
(
forall (pivot0: Point) (l: (@list Point)) (n_full: Z) (X: (unit -> ((@list Point) -> Prop))) (pivot: Z) (sorted_tail: Z) (tail_n: Z) (hull: Z) (stk: (@list Point)) (i: Z) (top: Z)  (PreH1 : (i < tail_n)) (PreH2 : (0 <= i)) (PreH3 : (i <= tail_n)) (PreH4 : (top <= i)) (PreH5 : (0 <= tail_n)) (PreH6 : (tail_n < INT_MAX)) (PreH7 : (tail_n = ((@Zlength Point) (l)))) (PreH8 : ((top + 1 ) = ((@Zlength Point) (((@rev Point) (stk)))))) (PreH9 : ((tail_n + 1 ) <= n_full)) (PreH10 : (point_polar_sorted pivot0 l )) (PreH11 : (point_in_bound pivot0 )) (PreH12 : (points_in_bound l )) (PreH13 : (points_in_bound ((@rev Point) (stk)) )) (PreH14 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) (build_hull_c_iter (l) (i)) X )),
  (store_point pivot pivot0 )
  **  (PointArray.full sorted_tail tail_n l )
  **  (PointArray.seg hull 0 (top + 1 ) ((@rev Point) (stk)) )
  **  (PointArray.undef_seg hull (top + 1 ) (tail_n + 1 ) )
  **  (PointArray.undef_seg hull (tail_n + 1 ) n_full )
|--
  EX (stk_2: (@list Point)) ,
  “ (0 <= i) ”
  &&  “ (i < tail_n) ”
  &&  “ (top <= i) ”
  &&  “ (0 <= tail_n) ”
  &&  “ (tail_n < INT_MAX) ”
  &&  “ (tail_n = ((@Zlength Point) (l))) ”
  &&  “ ((top + 1 ) = ((@Zlength Point) (((@rev Point) (stk_2))))) ”
  &&  “ ((tail_n + 1 ) <= n_full) ”
  &&  “ (point_polar_sorted pivot0 l ) ”
  &&  “ (point_in_bound pivot0 ) ”
  &&  “ (points_in_bound l ) ”
  &&  “ (points_in_bound ((@rev Point) (stk_2)) ) ”
  &&  “ ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk_2)) (build_hull_c_step (l) (i)) X ) ”
  &&  (store_point pivot pivot0 )
  **  (PointArray.full sorted_tail tail_n l )
  **  (PointArray.seg hull 0 (top + 1 ) ((@rev Point) (stk_2)) )
  **  (PointArray.undef_seg hull (top + 1 ) (tail_n + 1 ) )
  **  (PointArray.undef_seg hull (tail_n + 1 ) n_full )
) \/
(
forall (pivot0: Point) (l: (@list Point)) (n_full: Z) (X: (unit -> ((@list Point) -> Prop))) (tail_n: Z) (stk: (@list Point)) (i: Z) (top: Z)  (PreH1 : (i < tail_n)) (PreH2 : (0 <= i)) (PreH3 : (i <= tail_n)) (PreH4 : (top <= i)) (PreH5 : (0 <= tail_n)) (PreH6 : (tail_n < INT_MAX)) (PreH7 : (tail_n = ((@Zlength Point) (l)))) (PreH8 : ((top + 1 ) = ((@Zlength Point) (((@rev Point) (stk)))))) (PreH9 : ((tail_n + 1 ) <= n_full)) (PreH10 : (point_polar_sorted pivot0 l )) (PreH11 : (point_in_bound pivot0 )) (PreH12 : (points_in_bound l )) (PreH13 : (points_in_bound ((@rev Point) (stk)) )) (PreH14 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) (build_hull_c_iter (l) (i)) X )),
  TT && emp 
|--
  “ ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) (build_hull_c_step (l) (i)) X ) ”
  &&  emp
).

Definition build_hull_from_sorted_tail_dedup_entail_wit_2_split_goal_1 :=
forall (pivot0: Point) (l: (@list Point)) (n_full: Z) (X: (unit -> ((@list Point) -> Prop))) (tail_n: Z) (stk: (@list Point)) (i: Z) (top: Z)  (PreH1 : (i < tail_n)) (PreH2 : (0 <= i)) (PreH3 : (i <= tail_n)) (PreH4 : (top <= i)) (PreH5 : (0 <= tail_n)) (PreH6 : (tail_n < INT_MAX)) (PreH7 : (tail_n = ((@Zlength Point) (l)))) (PreH8 : ((top + 1 ) = ((@Zlength Point) (((@rev Point) (stk)))))) (PreH9 : ((tail_n + 1 ) <= n_full)) (PreH10 : (point_polar_sorted pivot0 l )) (PreH11 : (point_in_bound pivot0 )) (PreH12 : (points_in_bound l )) (PreH13 : (points_in_bound ((@rev Point) (stk)) )) (PreH14 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) (build_hull_c_iter (l) (i)) X )),
  ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) (build_hull_c_step (l) (i)) X )
.

Definition build_hull_from_sorted_tail_dedup_entail_wit_3 :=
(
forall (pivot0: Point) (l: (@list Point)) (n_full: Z) (X: (unit -> ((@list Point) -> Prop))) (pivot: Z) (sorted_tail: Z) (tail_n: Z) (hull: Z) (stk: (@list Point)) (i: Z) (top: Z) (retval: Z)  `(Inhabited Point) (PreH1 : (retval <= 0)) (PreH2 : (retval = (point_cross_by_value ((point_x ((Znth ((top - 1 ) - 0 ) ((@rev Point) (stk)) inhabitant)))) ((point_y ((Znth ((top - 1 ) - 0 ) ((@rev Point) (stk)) inhabitant)))) ((point_x ((Znth (top - 0 ) ((@rev Point) (stk)) inhabitant)))) ((point_y ((Znth (top - 0 ) ((@rev Point) (stk)) inhabitant)))) ((point_x ((Znth i l inhabitant)))) ((point_y ((Znth i l inhabitant))))))) (PreH3 : (top >= 1)) (PreH4 : (0 <= i)) (PreH5 : (i < tail_n)) (PreH6 : (top <= i)) (PreH7 : (0 <= tail_n)) (PreH8 : (tail_n < INT_MAX)) (PreH9 : (tail_n = ((@Zlength Point) (l)))) (PreH10 : ((top + 1 ) = ((@Zlength Point) (((@rev Point) (stk)))))) (PreH11 : ((tail_n + 1 ) <= n_full)) (PreH12 : (point_polar_sorted pivot0 l )) (PreH13 : (point_in_bound pivot0 )) (PreH14 : (points_in_bound l )) (PreH15 : (points_in_bound ((@rev Point) (stk)) )) (PreH16 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) (build_hull_c_step (l) (i)) X )),
  (PointArray.full sorted_tail tail_n l )
  **  (PointArray.seg hull 0 (top + 1 ) ((@rev Point) (stk)) )
  **  ((&((pivot)  # "Point" ->ₛ "y")) # Int  |-> (point_y (pivot0)))
  **  ((&((pivot)  # "Point" ->ₛ "x")) # Int  |-> (point_x (pivot0)))
  **  (PointArray.undef_seg hull (top + 1 ) (tail_n + 1 ) )
  **  (PointArray.undef_seg hull (tail_n + 1 ) n_full )
|--
  EX (stk_2: (@list Point)) ,
  “ (0 <= i) ”
  &&  “ (i < tail_n) ”
  &&  “ ((top - 1 ) <= i) ”
  &&  “ (0 <= tail_n) ”
  &&  “ (tail_n < INT_MAX) ”
  &&  “ (tail_n = ((@Zlength Point) (l))) ”
  &&  “ (((top - 1 ) + 1 ) = ((@Zlength Point) (((@rev Point) (stk_2))))) ”
  &&  “ ((tail_n + 1 ) <= n_full) ”
  &&  “ (point_polar_sorted pivot0 l ) ”
  &&  “ (point_in_bound pivot0 ) ”
  &&  “ (points_in_bound l ) ”
  &&  “ (points_in_bound ((@rev Point) (stk_2)) ) ”
  &&  “ ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk_2)) (build_hull_c_step (l) (i)) X ) ”
  &&  (store_point pivot pivot0 )
  **  (PointArray.full sorted_tail tail_n l )
  **  (PointArray.seg hull 0 ((top - 1 ) + 1 ) ((@rev Point) (stk_2)) )
  **  (PointArray.undef_seg hull ((top - 1 ) + 1 ) (tail_n + 1 ) )
  **  (PointArray.undef_seg hull (tail_n + 1 ) n_full )
) \/
(
forall (pivot0: Point) (l: (@list Point)) (n_full: Z) (X: (unit -> ((@list Point) -> Prop))) (pivot: Z) (tail_n: Z) (hull: Z) (stk: (@list Point)) (i: Z) (top: Z) (retval: Z)  `(Inhabited Point) (PreH1 : ((point_x (pivot0)) <= INT_MAX)) (PreH2 : ((point_y (pivot0)) <= INT_MAX)) (PreH3 : ((point_x (pivot0)) >= INT_MIN)) (PreH4 : ((point_y (pivot0)) >= INT_MIN)) (PreH5 : (retval <= 0)) (PreH6 : (retval = (point_cross_by_value ((point_x ((Znth ((top - 1 ) - 0 ) ((@rev Point) (stk)) inhabitant)))) ((point_y ((Znth ((top - 1 ) - 0 ) ((@rev Point) (stk)) inhabitant)))) ((point_x ((Znth (top - 0 ) ((@rev Point) (stk)) inhabitant)))) ((point_y ((Znth (top - 0 ) ((@rev Point) (stk)) inhabitant)))) ((point_x ((Znth i l inhabitant)))) ((point_y ((Znth i l inhabitant))))))) (PreH7 : (top >= 1)) (PreH8 : (0 <= i)) (PreH9 : (i < tail_n)) (PreH10 : (top <= i)) (PreH11 : (0 <= tail_n)) (PreH12 : (tail_n < INT_MAX)) (PreH13 : (tail_n = ((@Zlength Point) (l)))) (PreH14 : ((top + 1 ) = ((@Zlength Point) (((@rev Point) (stk)))))) (PreH15 : ((tail_n + 1 ) <= n_full)) (PreH16 : (point_polar_sorted pivot0 l )) (PreH17 : (point_in_bound pivot0 )) (PreH18 : (points_in_bound l )) (PreH19 : (points_in_bound ((@rev Point) (stk)) )) (PreH20 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) (build_hull_c_step (l) (i)) X )),
  (PointArray.seg hull 0 (top + 1 ) ((@rev Point) (stk)) )
  **  ((&((pivot)  # "Point" ->ₛ "y")) # Int  |-> (point_y (pivot0)))
  **  ((&((pivot)  # "Point" ->ₛ "x")) # Int  |-> (point_x (pivot0)))
  **  (PointArray.undef_seg hull (top + 1 ) (tail_n + 1 ) )
  **  (PointArray.undef_seg hull (tail_n + 1 ) n_full )
|--
  EX (stk_2: (@list Point)) ,
  “ (0 <= i) ”
  &&  “ (i < tail_n) ”
  &&  “ ((top - 1 ) <= i) ”
  &&  “ (0 <= tail_n) ”
  &&  “ (tail_n < INT_MAX) ”
  &&  “ (tail_n = ((@Zlength Point) (l))) ”
  &&  “ (((top - 1 ) + 1 ) = ((@Zlength Point) (((@rev Point) (stk_2))))) ”
  &&  “ ((tail_n + 1 ) <= n_full) ”
  &&  “ (point_polar_sorted pivot0 l ) ”
  &&  “ (point_in_bound pivot0 ) ”
  &&  “ (points_in_bound l ) ”
  &&  “ (points_in_bound ((@rev Point) (stk_2)) ) ”
  &&  “ ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk_2)) (build_hull_c_step (l) (i)) X ) ”
  &&  (store_point pivot pivot0 )
  **  (PointArray.seg hull 0 ((top - 1 ) + 1 ) ((@rev Point) (stk_2)) )
  **  (PointArray.undef_seg hull ((top - 1 ) + 1 ) (tail_n + 1 ) )
  **  (PointArray.undef_seg hull (tail_n + 1 ) n_full )
).

Definition build_hull_from_sorted_tail_dedup_entail_wit_4_1 :=
(
forall (pivot0: Point) (l: (@list Point)) (n_full: Z) (X: (unit -> ((@list Point) -> Prop))) (pivot: Z) (sorted_tail: Z) (tail_n: Z) (hull: Z) (stk: (@list Point)) (i: Z) (top: Z)  `(Inhabited Point) (PreH1 : (top < 1)) (PreH2 : (0 <= i)) (PreH3 : (i < tail_n)) (PreH4 : (top <= i)) (PreH5 : (0 <= tail_n)) (PreH6 : (tail_n < INT_MAX)) (PreH7 : (tail_n = ((@Zlength Point) (l)))) (PreH8 : ((top + 1 ) = ((@Zlength Point) (((@rev Point) (stk)))))) (PreH9 : ((tail_n + 1 ) <= n_full)) (PreH10 : (point_polar_sorted pivot0 l )) (PreH11 : (point_in_bound pivot0 )) (PreH12 : (points_in_bound l )) (PreH13 : (points_in_bound ((@rev Point) (stk)) )) (PreH14 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) (build_hull_c_step (l) (i)) X )),
  (PointArray.full sorted_tail tail_n l )
  **  ((&(((hull + ((top + 1 ) * sizeof( "Point" ))))  # "Point" ->ₛ "x")) # Int  |-> (point_x ((Znth i l inhabitant))))
  **  (PointArray.undef_seg hull ((top + 1 ) + 1 ) (tail_n + 1 ) )
  **  ((&(((hull + ((top + 1 ) * sizeof( "Point" ))))  # "Point" ->ₛ "y")) # Int  |-> (point_y ((Znth i l inhabitant))))
  **  ((&((pivot)  # "Point" ->ₛ "y")) # Int  |-> (point_y (pivot0)))
  **  ((&((pivot)  # "Point" ->ₛ "x")) # Int  |-> (point_x (pivot0)))
  **  (PointArray.seg hull 0 (top + 1 ) ((@rev Point) (stk)) )
  **  (PointArray.undef_seg hull (tail_n + 1 ) n_full )
|--
  EX (stk_2: (@list Point)) ,
  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= tail_n) ”
  &&  “ ((top + 1 ) <= (i + 1 )) ”
  &&  “ (0 <= tail_n) ”
  &&  “ (tail_n < INT_MAX) ”
  &&  “ (tail_n = ((@Zlength Point) (l))) ”
  &&  “ (((top + 1 ) + 1 ) = ((@Zlength Point) (((@rev Point) (stk_2))))) ”
  &&  “ ((tail_n + 1 ) <= n_full) ”
  &&  “ (point_polar_sorted pivot0 l ) ”
  &&  “ (point_in_bound pivot0 ) ”
  &&  “ (points_in_bound l ) ”
  &&  “ (points_in_bound ((@rev Point) (stk_2)) ) ”
  &&  “ ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk_2)) (build_hull_c_iter (l) ((i + 1 ))) X ) ”
  &&  (store_point pivot pivot0 )
  **  (PointArray.full sorted_tail tail_n l )
  **  (PointArray.seg hull 0 ((top + 1 ) + 1 ) ((@rev Point) (stk_2)) )
  **  (PointArray.undef_seg hull ((top + 1 ) + 1 ) (tail_n + 1 ) )
  **  (PointArray.undef_seg hull (tail_n + 1 ) n_full )
) \/
(
forall (pivot0: Point) (l: (@list Point)) (n_full: Z) (X: (unit -> ((@list Point) -> Prop))) (pivot: Z) (tail_n: Z) (hull: Z) (stk: (@list Point)) (i: Z) (top: Z)  `(Inhabited Point) (PreH1 : ((point_x (pivot0)) <= INT_MAX)) (PreH2 : ((point_y (pivot0)) <= INT_MAX)) (PreH3 : ((point_y ((Znth i l inhabitant))) <= INT_MAX)) (PreH4 : ((point_x ((Znth i l inhabitant))) <= INT_MAX)) (PreH5 : ((point_x (pivot0)) >= INT_MIN)) (PreH6 : ((point_y (pivot0)) >= INT_MIN)) (PreH7 : ((point_y ((Znth i l inhabitant))) >= INT_MIN)) (PreH8 : ((point_x ((Znth i l inhabitant))) >= INT_MIN)) (PreH9 : (top < 1)) (PreH10 : (0 <= i)) (PreH11 : (i < tail_n)) (PreH12 : (top <= i)) (PreH13 : (0 <= tail_n)) (PreH14 : (tail_n < INT_MAX)) (PreH15 : (tail_n = ((@Zlength Point) (l)))) (PreH16 : ((top + 1 ) = ((@Zlength Point) (((@rev Point) (stk)))))) (PreH17 : ((tail_n + 1 ) <= n_full)) (PreH18 : (point_polar_sorted pivot0 l )) (PreH19 : (point_in_bound pivot0 )) (PreH20 : (points_in_bound l )) (PreH21 : (points_in_bound ((@rev Point) (stk)) )) (PreH22 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) (build_hull_c_step (l) (i)) X )),
  ((&(((hull + ((top + 1 ) * sizeof( "Point" ))))  # "Point" ->ₛ "x")) # Int  |-> (point_x ((Znth i l inhabitant))))
  **  (PointArray.undef_seg hull ((top + 1 ) + 1 ) (tail_n + 1 ) )
  **  ((&(((hull + ((top + 1 ) * sizeof( "Point" ))))  # "Point" ->ₛ "y")) # Int  |-> (point_y ((Znth i l inhabitant))))
  **  ((&((pivot)  # "Point" ->ₛ "y")) # Int  |-> (point_y (pivot0)))
  **  ((&((pivot)  # "Point" ->ₛ "x")) # Int  |-> (point_x (pivot0)))
  **  (PointArray.seg hull 0 (top + 1 ) ((@rev Point) (stk)) )
  **  (PointArray.undef_seg hull (tail_n + 1 ) n_full )
|--
  EX (stk_2: (@list Point)) ,
  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= tail_n) ”
  &&  “ ((top + 1 ) <= (i + 1 )) ”
  &&  “ (0 <= tail_n) ”
  &&  “ (tail_n < INT_MAX) ”
  &&  “ (tail_n = ((@Zlength Point) (l))) ”
  &&  “ (((top + 1 ) + 1 ) = ((@Zlength Point) (((@rev Point) (stk_2))))) ”
  &&  “ ((tail_n + 1 ) <= n_full) ”
  &&  “ (point_polar_sorted pivot0 l ) ”
  &&  “ (point_in_bound pivot0 ) ”
  &&  “ (points_in_bound l ) ”
  &&  “ (points_in_bound ((@rev Point) (stk_2)) ) ”
  &&  “ ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk_2)) (build_hull_c_iter (l) ((i + 1 ))) X ) ”
  &&  (store_point pivot pivot0 )
  **  (PointArray.seg hull 0 ((top + 1 ) + 1 ) ((@rev Point) (stk_2)) )
  **  (PointArray.undef_seg hull ((top + 1 ) + 1 ) (tail_n + 1 ) )
  **  (PointArray.undef_seg hull (tail_n + 1 ) n_full )
).

Definition build_hull_from_sorted_tail_dedup_entail_wit_4_2 :=
(
forall (pivot0: Point) (l: (@list Point)) (n_full: Z) (X: (unit -> ((@list Point) -> Prop))) (pivot: Z) (sorted_tail: Z) (tail_n: Z) (hull: Z) (stk: (@list Point)) (i: Z) (top: Z) (retval: Z)  `(Inhabited Point) (PreH1 : (retval > 0)) (PreH2 : (retval = (point_cross_by_value ((point_x ((Znth ((top - 1 ) - 0 ) ((@rev Point) (stk)) inhabitant)))) ((point_y ((Znth ((top - 1 ) - 0 ) ((@rev Point) (stk)) inhabitant)))) ((point_x ((Znth (top - 0 ) ((@rev Point) (stk)) inhabitant)))) ((point_y ((Znth (top - 0 ) ((@rev Point) (stk)) inhabitant)))) ((point_x ((Znth i l inhabitant)))) ((point_y ((Znth i l inhabitant))))))) (PreH3 : (top >= 1)) (PreH4 : (0 <= i)) (PreH5 : (i < tail_n)) (PreH6 : (top <= i)) (PreH7 : (0 <= tail_n)) (PreH8 : (tail_n < INT_MAX)) (PreH9 : (tail_n = ((@Zlength Point) (l)))) (PreH10 : ((top + 1 ) = ((@Zlength Point) (((@rev Point) (stk)))))) (PreH11 : ((tail_n + 1 ) <= n_full)) (PreH12 : (point_polar_sorted pivot0 l )) (PreH13 : (point_in_bound pivot0 )) (PreH14 : (points_in_bound l )) (PreH15 : (points_in_bound ((@rev Point) (stk)) )) (PreH16 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) (build_hull_c_step (l) (i)) X )),
  (PointArray.full sorted_tail tail_n l )
  **  ((&(((hull + ((top + 1 ) * sizeof( "Point" ))))  # "Point" ->ₛ "x")) # Int  |-> (point_x ((Znth i l inhabitant))))
  **  (PointArray.undef_seg hull ((top + 1 ) + 1 ) (tail_n + 1 ) )
  **  ((&(((hull + ((top + 1 ) * sizeof( "Point" ))))  # "Point" ->ₛ "y")) # Int  |-> (point_y ((Znth i l inhabitant))))
  **  (PointArray.seg hull 0 (top + 1 ) ((@rev Point) (stk)) )
  **  ((&((pivot)  # "Point" ->ₛ "y")) # Int  |-> (point_y (pivot0)))
  **  ((&((pivot)  # "Point" ->ₛ "x")) # Int  |-> (point_x (pivot0)))
  **  (PointArray.undef_seg hull (tail_n + 1 ) n_full )
|--
  EX (stk_2: (@list Point)) ,
  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= tail_n) ”
  &&  “ ((top + 1 ) <= (i + 1 )) ”
  &&  “ (0 <= tail_n) ”
  &&  “ (tail_n < INT_MAX) ”
  &&  “ (tail_n = ((@Zlength Point) (l))) ”
  &&  “ (((top + 1 ) + 1 ) = ((@Zlength Point) (((@rev Point) (stk_2))))) ”
  &&  “ ((tail_n + 1 ) <= n_full) ”
  &&  “ (point_polar_sorted pivot0 l ) ”
  &&  “ (point_in_bound pivot0 ) ”
  &&  “ (points_in_bound l ) ”
  &&  “ (points_in_bound ((@rev Point) (stk_2)) ) ”
  &&  “ ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk_2)) (build_hull_c_iter (l) ((i + 1 ))) X ) ”
  &&  (store_point pivot pivot0 )
  **  (PointArray.full sorted_tail tail_n l )
  **  (PointArray.seg hull 0 ((top + 1 ) + 1 ) ((@rev Point) (stk_2)) )
  **  (PointArray.undef_seg hull ((top + 1 ) + 1 ) (tail_n + 1 ) )
  **  (PointArray.undef_seg hull (tail_n + 1 ) n_full )
) \/
(
forall (pivot0: Point) (l: (@list Point)) (n_full: Z) (X: (unit -> ((@list Point) -> Prop))) (pivot: Z) (tail_n: Z) (hull: Z) (stk: (@list Point)) (i: Z) (top: Z) (retval: Z)  `(Inhabited Point) (PreH1 : ((point_x (pivot0)) <= INT_MAX)) (PreH2 : ((point_y (pivot0)) <= INT_MAX)) (PreH3 : ((point_y ((Znth i l inhabitant))) <= INT_MAX)) (PreH4 : ((point_x ((Znth i l inhabitant))) <= INT_MAX)) (PreH5 : ((point_x (pivot0)) >= INT_MIN)) (PreH6 : ((point_y (pivot0)) >= INT_MIN)) (PreH7 : ((point_y ((Znth i l inhabitant))) >= INT_MIN)) (PreH8 : ((point_x ((Znth i l inhabitant))) >= INT_MIN)) (PreH9 : (retval > 0)) (PreH10 : (retval = (point_cross_by_value ((point_x ((Znth ((top - 1 ) - 0 ) ((@rev Point) (stk)) inhabitant)))) ((point_y ((Znth ((top - 1 ) - 0 ) ((@rev Point) (stk)) inhabitant)))) ((point_x ((Znth (top - 0 ) ((@rev Point) (stk)) inhabitant)))) ((point_y ((Znth (top - 0 ) ((@rev Point) (stk)) inhabitant)))) ((point_x ((Znth i l inhabitant)))) ((point_y ((Znth i l inhabitant))))))) (PreH11 : (top >= 1)) (PreH12 : (0 <= i)) (PreH13 : (i < tail_n)) (PreH14 : (top <= i)) (PreH15 : (0 <= tail_n)) (PreH16 : (tail_n < INT_MAX)) (PreH17 : (tail_n = ((@Zlength Point) (l)))) (PreH18 : ((top + 1 ) = ((@Zlength Point) (((@rev Point) (stk)))))) (PreH19 : ((tail_n + 1 ) <= n_full)) (PreH20 : (point_polar_sorted pivot0 l )) (PreH21 : (point_in_bound pivot0 )) (PreH22 : (points_in_bound l )) (PreH23 : (points_in_bound ((@rev Point) (stk)) )) (PreH24 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) (build_hull_c_step (l) (i)) X )),
  ((&(((hull + ((top + 1 ) * sizeof( "Point" ))))  # "Point" ->ₛ "x")) # Int  |-> (point_x ((Znth i l inhabitant))))
  **  (PointArray.undef_seg hull ((top + 1 ) + 1 ) (tail_n + 1 ) )
  **  ((&(((hull + ((top + 1 ) * sizeof( "Point" ))))  # "Point" ->ₛ "y")) # Int  |-> (point_y ((Znth i l inhabitant))))
  **  (PointArray.seg hull 0 (top + 1 ) ((@rev Point) (stk)) )
  **  ((&((pivot)  # "Point" ->ₛ "y")) # Int  |-> (point_y (pivot0)))
  **  ((&((pivot)  # "Point" ->ₛ "x")) # Int  |-> (point_x (pivot0)))
  **  (PointArray.undef_seg hull (tail_n + 1 ) n_full )
|--
  EX (stk_2: (@list Point)) ,
  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= tail_n) ”
  &&  “ ((top + 1 ) <= (i + 1 )) ”
  &&  “ (0 <= tail_n) ”
  &&  “ (tail_n < INT_MAX) ”
  &&  “ (tail_n = ((@Zlength Point) (l))) ”
  &&  “ (((top + 1 ) + 1 ) = ((@Zlength Point) (((@rev Point) (stk_2))))) ”
  &&  “ ((tail_n + 1 ) <= n_full) ”
  &&  “ (point_polar_sorted pivot0 l ) ”
  &&  “ (point_in_bound pivot0 ) ”
  &&  “ (points_in_bound l ) ”
  &&  “ (points_in_bound ((@rev Point) (stk_2)) ) ”
  &&  “ ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk_2)) (build_hull_c_iter (l) ((i + 1 ))) X ) ”
  &&  (store_point pivot pivot0 )
  **  (PointArray.seg hull 0 ((top + 1 ) + 1 ) ((@rev Point) (stk_2)) )
  **  (PointArray.undef_seg hull ((top + 1 ) + 1 ) (tail_n + 1 ) )
  **  (PointArray.undef_seg hull (tail_n + 1 ) n_full )
).

Definition build_hull_from_sorted_tail_dedup_return_wit_1 :=
(
forall (pivot0: Point) (l: (@list Point)) (n_full: Z) (X: (unit -> ((@list Point) -> Prop))) (pivot: Z) (sorted_tail: Z) (tail_n: Z) (hull: Z) (stk: (@list Point)) (i: Z) (top: Z)  (PreH1 : (i >= tail_n)) (PreH2 : (0 <= i)) (PreH3 : (i <= tail_n)) (PreH4 : (top <= i)) (PreH5 : (0 <= tail_n)) (PreH6 : (tail_n < INT_MAX)) (PreH7 : (tail_n = ((@Zlength Point) (l)))) (PreH8 : ((top + 1 ) = ((@Zlength Point) (((@rev Point) (stk)))))) (PreH9 : ((tail_n + 1 ) <= n_full)) (PreH10 : (point_polar_sorted pivot0 l )) (PreH11 : (point_in_bound pivot0 )) (PreH12 : (points_in_bound l )) (PreH13 : (points_in_bound ((@rev Point) (stk)) )) (PreH14 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) (build_hull_c_iter (l) (i)) X )),
  (store_point pivot pivot0 )
  **  (PointArray.full sorted_tail tail_n l )
  **  (PointArray.seg hull 0 (top + 1 ) ((@rev Point) (stk)) )
  **  (PointArray.undef_seg hull (top + 1 ) (tail_n + 1 ) )
  **  (PointArray.undef_seg hull (tail_n + 1 ) n_full )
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
  **  (PointArray.undef_seg hull (tail_n + 1 ) n_full )
) \/
(
forall (pivot0: Point) (l: (@list Point)) (n_full: Z) (X: (unit -> ((@list Point) -> Prop))) (tail_n: Z) (stk: (@list Point)) (i: Z) (top: Z)  (PreH1 : (i >= tail_n)) (PreH2 : (0 <= i)) (PreH3 : (i <= tail_n)) (PreH4 : (top <= i)) (PreH5 : (0 <= tail_n)) (PreH6 : (tail_n < INT_MAX)) (PreH7 : (tail_n = ((@Zlength Point) (l)))) (PreH8 : ((top + 1 ) = ((@Zlength Point) (((@rev Point) (stk)))))) (PreH9 : ((tail_n + 1 ) <= n_full)) (PreH10 : (point_polar_sorted pivot0 l )) (PreH11 : (point_in_bound pivot0 )) (PreH12 : (points_in_bound l )) (PreH13 : (points_in_bound ((@rev Point) (stk)) )) (PreH14 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) (build_hull_c_iter (l) (i)) X )),
  TT && emp 
|--
  “ ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) ((@Monad.ret ( StateRelMonad.M  (@list Point)) _ unit) (tt)) X ) ”
  &&  emp
).

Definition build_hull_from_sorted_tail_dedup_return_wit_1_split_goal_1 :=
forall (pivot0: Point) (l: (@list Point)) (n_full: Z) (X: (unit -> ((@list Point) -> Prop))) (tail_n: Z) (stk: (@list Point)) (i: Z) (top: Z)  (PreH1 : (i >= tail_n)) (PreH2 : (0 <= i)) (PreH3 : (i <= tail_n)) (PreH4 : (top <= i)) (PreH5 : (0 <= tail_n)) (PreH6 : (tail_n < INT_MAX)) (PreH7 : (tail_n = ((@Zlength Point) (l)))) (PreH8 : ((top + 1 ) = ((@Zlength Point) (((@rev Point) (stk)))))) (PreH9 : ((tail_n + 1 ) <= n_full)) (PreH10 : (point_polar_sorted pivot0 l )) (PreH11 : (point_in_bound pivot0 )) (PreH12 : (points_in_bound l )) (PreH13 : (points_in_bound ((@rev Point) (stk)) )) (PreH14 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) (build_hull_c_iter (l) (i)) X )),
  ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) ((@Monad.ret ( StateRelMonad.M  (@list Point)) _ unit) (tt)) X )
.

Definition build_hull_from_sorted_tail_dedup_partial_solve_wit_1 :=
forall (pivot0: Point) (l: (@list Point)) (n_full: Z) (X: (unit -> ((@list Point) -> Prop))) (pivot: Z) (sorted_tail: Z) (tail_n: Z) (hull: Z)  (PreH1 : (1 <= tail_n)) (PreH2 : (tail_n < INT_MAX)) (PreH3 : ((tail_n + 1 ) <= n_full)) (PreH4 : (tail_n = ((@Zlength Point) (l)))) (PreH5 : (point_polar_sorted pivot0 l )) (PreH6 : (leftmost pivot0 ((@rev Point) (l)) )) (PreH7 : (point_in_bound pivot0 )) (PreH8 : (points_in_bound l )) (PreH9 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (empty_point_stack)) (build_hull (pivot0) (l)) X )),
  (store_point pivot pivot0 )
  **  (PointArray.full sorted_tail tail_n l )
  **  (PointArray.undef_seg hull 0 (tail_n + 1 ) )
  **  (PointArray.undef_seg hull (tail_n + 1 ) n_full )
|--
  “ (1 <= tail_n) ”
  &&  “ (tail_n < INT_MAX) ”
  &&  “ ((tail_n + 1 ) <= n_full) ”
  &&  “ (tail_n = ((@Zlength Point) (l))) ”
  &&  “ (point_polar_sorted pivot0 l ) ”
  &&  “ (leftmost pivot0 ((@rev Point) (l)) ) ”
  &&  “ (point_in_bound pivot0 ) ”
  &&  “ (points_in_bound l ) ”
  &&  “ ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (empty_point_stack)) (build_hull (pivot0) (l)) X ) ”
  &&  ((&((pivot)  # "Point" ->ₛ "x")) # Int  |-> (point_x (pivot0)))
  **  ((&((pivot)  # "Point" ->ₛ "y")) # Int  |-> (point_y (pivot0)))
  **  (PointArray.full sorted_tail tail_n l )
  **  (PointArray.undef_seg hull 0 (tail_n + 1 ) )
  **  (PointArray.undef_seg hull (tail_n + 1 ) n_full )
.

Definition build_hull_from_sorted_tail_dedup_partial_solve_wit_2 :=
forall (pivot0: Point) (l: (@list Point)) (n_full: Z) (X: (unit -> ((@list Point) -> Prop))) (pivot: Z) (sorted_tail: Z) (tail_n: Z) (hull: Z)  (PreH1 : (1 <= tail_n)) (PreH2 : (tail_n < INT_MAX)) (PreH3 : ((tail_n + 1 ) <= n_full)) (PreH4 : (tail_n = ((@Zlength Point) (l)))) (PreH5 : (point_polar_sorted pivot0 l )) (PreH6 : (leftmost pivot0 ((@rev Point) (l)) )) (PreH7 : (point_in_bound pivot0 )) (PreH8 : (points_in_bound l )) (PreH9 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (empty_point_stack)) (build_hull (pivot0) (l)) X )),
  ((&((pivot)  # "Point" ->ₛ "x")) # Int  |-> (point_x (pivot0)))
  **  ((&((pivot)  # "Point" ->ₛ "y")) # Int  |-> (point_y (pivot0)))
  **  (PointArray.full sorted_tail tail_n l )
  **  (PointArray.undef_seg hull 0 (tail_n + 1 ) )
  **  (PointArray.undef_seg hull (tail_n + 1 ) n_full )
|--
  “ (1 <= tail_n) ”
  &&  “ (tail_n < INT_MAX) ”
  &&  “ ((tail_n + 1 ) <= n_full) ”
  &&  “ (tail_n = ((@Zlength Point) (l))) ”
  &&  “ (point_polar_sorted pivot0 l ) ”
  &&  “ (leftmost pivot0 ((@rev Point) (l)) ) ”
  &&  “ (point_in_bound pivot0 ) ”
  &&  “ (points_in_bound l ) ”
  &&  “ ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (empty_point_stack)) (build_hull (pivot0) (l)) X ) ”
  &&  ((&(((hull + (0 * sizeof( "Point" ))))  # "Point" ->ₛ "x")) # Int  |->_)
  **  (PointArray.undef_seg hull (0 + 1 ) (tail_n + 1 ) )
  **  ((&(((hull + (0 * sizeof( "Point" ))))  # "Point" ->ₛ "y")) # Int  |->_)
  **  ((&((pivot)  # "Point" ->ₛ "x")) # Int  |-> (point_x (pivot0)))
  **  ((&((pivot)  # "Point" ->ₛ "y")) # Int  |-> (point_y (pivot0)))
  **  (PointArray.full sorted_tail tail_n l )
  **  (PointArray.undef_seg hull (tail_n + 1 ) n_full )
.

Definition build_hull_from_sorted_tail_dedup_partial_solve_wit_3 :=
forall (pivot0: Point) (l: (@list Point)) (n_full: Z) (X: (unit -> ((@list Point) -> Prop))) (pivot: Z) (sorted_tail: Z) (tail_n: Z) (hull: Z) (stk: (@list Point)) (i: Z) (top: Z)  `(Inhabited Point) (PreH1 : (top >= 1)) (PreH2 : (0 <= i)) (PreH3 : (i < tail_n)) (PreH4 : (top <= i)) (PreH5 : (0 <= tail_n)) (PreH6 : (tail_n < INT_MAX)) (PreH7 : (tail_n = ((@Zlength Point) (l)))) (PreH8 : ((top + 1 ) = ((@Zlength Point) (((@rev Point) (stk)))))) (PreH9 : ((tail_n + 1 ) <= n_full)) (PreH10 : (point_polar_sorted pivot0 l )) (PreH11 : (point_in_bound pivot0 )) (PreH12 : (points_in_bound l )) (PreH13 : (points_in_bound ((@rev Point) (stk)) )) (PreH14 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) (build_hull_c_step (l) (i)) X )),
  (store_point pivot pivot0 )
  **  (PointArray.full sorted_tail tail_n l )
  **  (PointArray.seg hull 0 (top + 1 ) ((@rev Point) (stk)) )
  **  (PointArray.undef_seg hull (top + 1 ) (tail_n + 1 ) )
  **  (PointArray.undef_seg hull (tail_n + 1 ) n_full )
|--
  “ (top >= 1) ”
  &&  “ (0 <= i) ”
  &&  “ (i < tail_n) ”
  &&  “ (top <= i) ”
  &&  “ (0 <= tail_n) ”
  &&  “ (tail_n < INT_MAX) ”
  &&  “ (tail_n = ((@Zlength Point) (l))) ”
  &&  “ ((top + 1 ) = ((@Zlength Point) (((@rev Point) (stk))))) ”
  &&  “ ((tail_n + 1 ) <= n_full) ”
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
  **  (PointArray.undef_seg hull (tail_n + 1 ) n_full )
.

Definition build_hull_from_sorted_tail_dedup_partial_solve_wit_4 :=
forall (pivot0: Point) (l: (@list Point)) (n_full: Z) (X: (unit -> ((@list Point) -> Prop))) (pivot: Z) (sorted_tail: Z) (tail_n: Z) (hull: Z) (stk: (@list Point)) (i: Z) (top: Z)  `(Inhabited Point) (PreH1 : (top >= 1)) (PreH2 : (0 <= i)) (PreH3 : (i < tail_n)) (PreH4 : (top <= i)) (PreH5 : (0 <= tail_n)) (PreH6 : (tail_n < INT_MAX)) (PreH7 : (tail_n = ((@Zlength Point) (l)))) (PreH8 : ((top + 1 ) = ((@Zlength Point) (((@rev Point) (stk)))))) (PreH9 : ((tail_n + 1 ) <= n_full)) (PreH10 : (point_polar_sorted pivot0 l )) (PreH11 : (point_in_bound pivot0 )) (PreH12 : (points_in_bound l )) (PreH13 : (points_in_bound ((@rev Point) (stk)) )) (PreH14 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) (build_hull_c_step (l) (i)) X )),
  (PointArray.seg hull 0 (top + 1 ) ((@rev Point) (stk)) )
  **  ((&((pivot)  # "Point" ->ₛ "y")) # Int  |-> (point_y (pivot0)))
  **  ((&((pivot)  # "Point" ->ₛ "x")) # Int  |-> (point_x (pivot0)))
  **  (PointArray.full sorted_tail tail_n l )
  **  (PointArray.undef_seg hull (top + 1 ) (tail_n + 1 ) )
  **  (PointArray.undef_seg hull (tail_n + 1 ) n_full )
|--
  “ (top >= 1) ”
  &&  “ (0 <= i) ”
  &&  “ (i < tail_n) ”
  &&  “ (top <= i) ”
  &&  “ (0 <= tail_n) ”
  &&  “ (tail_n < INT_MAX) ”
  &&  “ (tail_n = ((@Zlength Point) (l))) ”
  &&  “ ((top + 1 ) = ((@Zlength Point) (((@rev Point) (stk))))) ”
  &&  “ ((tail_n + 1 ) <= n_full) ”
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
  **  (PointArray.undef_seg hull (tail_n + 1 ) n_full )
.

Definition build_hull_from_sorted_tail_dedup_partial_solve_wit_5 :=
forall (pivot0: Point) (l: (@list Point)) (n_full: Z) (X: (unit -> ((@list Point) -> Prop))) (pivot: Z) (sorted_tail: Z) (tail_n: Z) (hull: Z) (stk: (@list Point)) (i: Z) (top: Z)  `(Inhabited Point) (PreH1 : (top >= 1)) (PreH2 : (0 <= i)) (PreH3 : (i < tail_n)) (PreH4 : (top <= i)) (PreH5 : (0 <= tail_n)) (PreH6 : (tail_n < INT_MAX)) (PreH7 : (tail_n = ((@Zlength Point) (l)))) (PreH8 : ((top + 1 ) = ((@Zlength Point) (((@rev Point) (stk)))))) (PreH9 : ((tail_n + 1 ) <= n_full)) (PreH10 : (point_polar_sorted pivot0 l )) (PreH11 : (point_in_bound pivot0 )) (PreH12 : (points_in_bound l )) (PreH13 : (points_in_bound ((@rev Point) (stk)) )) (PreH14 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) (build_hull_c_step (l) (i)) X )),
  (PointArray.seg hull 0 (top + 1 ) ((@rev Point) (stk)) )
  **  ((&((pivot)  # "Point" ->ₛ "y")) # Int  |-> (point_y (pivot0)))
  **  ((&((pivot)  # "Point" ->ₛ "x")) # Int  |-> (point_x (pivot0)))
  **  (PointArray.full sorted_tail tail_n l )
  **  (PointArray.undef_seg hull (top + 1 ) (tail_n + 1 ) )
  **  (PointArray.undef_seg hull (tail_n + 1 ) n_full )
|--
  “ (top >= 1) ”
  &&  “ (0 <= i) ”
  &&  “ (i < tail_n) ”
  &&  “ (top <= i) ”
  &&  “ (0 <= tail_n) ”
  &&  “ (tail_n < INT_MAX) ”
  &&  “ (tail_n = ((@Zlength Point) (l))) ”
  &&  “ ((top + 1 ) = ((@Zlength Point) (((@rev Point) (stk))))) ”
  &&  “ ((tail_n + 1 ) <= n_full) ”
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
  **  (PointArray.undef_seg hull (tail_n + 1 ) n_full )
.

Definition build_hull_from_sorted_tail_dedup_partial_solve_wit_6 :=
forall (pivot0: Point) (l: (@list Point)) (n_full: Z) (X: (unit -> ((@list Point) -> Prop))) (pivot: Z) (sorted_tail: Z) (tail_n: Z) (hull: Z) (stk: (@list Point)) (i: Z) (top: Z)  `(Inhabited Point) (PreH1 : (top >= 1)) (PreH2 : (0 <= i)) (PreH3 : (i < tail_n)) (PreH4 : (top <= i)) (PreH5 : (0 <= tail_n)) (PreH6 : (tail_n < INT_MAX)) (PreH7 : (tail_n = ((@Zlength Point) (l)))) (PreH8 : ((top + 1 ) = ((@Zlength Point) (((@rev Point) (stk)))))) (PreH9 : ((tail_n + 1 ) <= n_full)) (PreH10 : (point_polar_sorted pivot0 l )) (PreH11 : (point_in_bound pivot0 )) (PreH12 : (points_in_bound l )) (PreH13 : (points_in_bound ((@rev Point) (stk)) )) (PreH14 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) (build_hull_c_step (l) (i)) X )),
  (PointArray.seg hull 0 (top + 1 ) ((@rev Point) (stk)) )
  **  ((&((pivot)  # "Point" ->ₛ "y")) # Int  |-> (point_y (pivot0)))
  **  ((&((pivot)  # "Point" ->ₛ "x")) # Int  |-> (point_x (pivot0)))
  **  (PointArray.full sorted_tail tail_n l )
  **  (PointArray.undef_seg hull (top + 1 ) (tail_n + 1 ) )
  **  (PointArray.undef_seg hull (tail_n + 1 ) n_full )
|--
  “ (top >= 1) ”
  &&  “ (0 <= i) ”
  &&  “ (i < tail_n) ”
  &&  “ (top <= i) ”
  &&  “ (0 <= tail_n) ”
  &&  “ (tail_n < INT_MAX) ”
  &&  “ (tail_n = ((@Zlength Point) (l))) ”
  &&  “ ((top + 1 ) = ((@Zlength Point) (((@rev Point) (stk))))) ”
  &&  “ ((tail_n + 1 ) <= n_full) ”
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
  **  (PointArray.undef_seg hull (tail_n + 1 ) n_full )
.

Definition build_hull_from_sorted_tail_dedup_partial_solve_wit_7 :=
forall (pivot0: Point) (l: (@list Point)) (n_full: Z) (X: (unit -> ((@list Point) -> Prop))) (pivot: Z) (sorted_tail: Z) (tail_n: Z) (hull: Z) (stk: (@list Point)) (i: Z) (top: Z)  `(Inhabited Point) (PreH1 : (top >= 1)) (PreH2 : (0 <= i)) (PreH3 : (i < tail_n)) (PreH4 : (top <= i)) (PreH5 : (0 <= tail_n)) (PreH6 : (tail_n < INT_MAX)) (PreH7 : (tail_n = ((@Zlength Point) (l)))) (PreH8 : ((top + 1 ) = ((@Zlength Point) (((@rev Point) (stk)))))) (PreH9 : ((tail_n + 1 ) <= n_full)) (PreH10 : (point_polar_sorted pivot0 l )) (PreH11 : (point_in_bound pivot0 )) (PreH12 : (points_in_bound l )) (PreH13 : (points_in_bound ((@rev Point) (stk)) )) (PreH14 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) (build_hull_c_step (l) (i)) X )),
  (PointArray.seg hull 0 (top + 1 ) ((@rev Point) (stk)) )
  **  ((&((pivot)  # "Point" ->ₛ "y")) # Int  |-> (point_y (pivot0)))
  **  ((&((pivot)  # "Point" ->ₛ "x")) # Int  |-> (point_x (pivot0)))
  **  (PointArray.full sorted_tail tail_n l )
  **  (PointArray.undef_seg hull (top + 1 ) (tail_n + 1 ) )
  **  (PointArray.undef_seg hull (tail_n + 1 ) n_full )
|--
  “ (top >= 1) ”
  &&  “ (0 <= i) ”
  &&  “ (i < tail_n) ”
  &&  “ (top <= i) ”
  &&  “ (0 <= tail_n) ”
  &&  “ (tail_n < INT_MAX) ”
  &&  “ (tail_n = ((@Zlength Point) (l))) ”
  &&  “ ((top + 1 ) = ((@Zlength Point) (((@rev Point) (stk))))) ”
  &&  “ ((tail_n + 1 ) <= n_full) ”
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
  **  (PointArray.undef_seg hull (tail_n + 1 ) n_full )
.

Definition build_hull_from_sorted_tail_dedup_partial_solve_wit_8 :=
forall (pivot0: Point) (l: (@list Point)) (n_full: Z) (X: (unit -> ((@list Point) -> Prop))) (pivot: Z) (sorted_tail: Z) (tail_n: Z) (hull: Z) (stk: (@list Point)) (i: Z) (top: Z)  `(Inhabited Point) (PreH1 : (top >= 1)) (PreH2 : (0 <= i)) (PreH3 : (i < tail_n)) (PreH4 : (top <= i)) (PreH5 : (0 <= tail_n)) (PreH6 : (tail_n < INT_MAX)) (PreH7 : (tail_n = ((@Zlength Point) (l)))) (PreH8 : ((top + 1 ) = ((@Zlength Point) (((@rev Point) (stk)))))) (PreH9 : ((tail_n + 1 ) <= n_full)) (PreH10 : (point_polar_sorted pivot0 l )) (PreH11 : (point_in_bound pivot0 )) (PreH12 : (points_in_bound l )) (PreH13 : (points_in_bound ((@rev Point) (stk)) )) (PreH14 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) (build_hull_c_step (l) (i)) X )),
  (PointArray.full sorted_tail tail_n l )
  **  (PointArray.seg hull 0 (top + 1 ) ((@rev Point) (stk)) )
  **  ((&((pivot)  # "Point" ->ₛ "y")) # Int  |-> (point_y (pivot0)))
  **  ((&((pivot)  # "Point" ->ₛ "x")) # Int  |-> (point_x (pivot0)))
  **  (PointArray.undef_seg hull (top + 1 ) (tail_n + 1 ) )
  **  (PointArray.undef_seg hull (tail_n + 1 ) n_full )
|--
  “ (top >= 1) ”
  &&  “ (0 <= i) ”
  &&  “ (i < tail_n) ”
  &&  “ (top <= i) ”
  &&  “ (0 <= tail_n) ”
  &&  “ (tail_n < INT_MAX) ”
  &&  “ (tail_n = ((@Zlength Point) (l))) ”
  &&  “ ((top + 1 ) = ((@Zlength Point) (((@rev Point) (stk))))) ”
  &&  “ ((tail_n + 1 ) <= n_full) ”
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
  **  (PointArray.undef_seg hull (tail_n + 1 ) n_full )
.

Definition build_hull_from_sorted_tail_dedup_partial_solve_wit_9_pure :=
(
forall (pivot0: Point) (l: (@list Point)) (n_full: Z) (X: (unit -> ((@list Point) -> Prop))) (pivot: Z) (sorted_tail: Z) (tail_n: Z) (hull: Z) (stk: (@list Point)) (i: Z) (top: Z)  `(Inhabited Point) (PreH1 : (top >= 1)) (PreH2 : (0 <= i)) (PreH3 : (i < tail_n)) (PreH4 : (top <= i)) (PreH5 : (0 <= tail_n)) (PreH6 : (tail_n < INT_MAX)) (PreH7 : (tail_n = ((@Zlength Point) (l)))) (PreH8 : ((top + 1 ) = ((@Zlength Point) (((@rev Point) (stk)))))) (PreH9 : ((tail_n + 1 ) <= n_full)) (PreH10 : (point_polar_sorted pivot0 l )) (PreH11 : (point_in_bound pivot0 )) (PreH12 : (points_in_bound l )) (PreH13 : (points_in_bound ((@rev Point) (stk)) )) (PreH14 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) (build_hull_c_step (l) (i)) X )),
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
  **  (PointArray.undef_seg hull (tail_n + 1 ) n_full )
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
forall (pivot0: Point) (l: (@list Point)) (n_full: Z) (X: (unit -> ((@list Point) -> Prop))) (pivot: Z) (sorted_tail: Z) (tail_n: Z) (hull: Z) (stk: (@list Point)) (i: Z) (top: Z)  `(Inhabited Point) (PreH1 : (top <= INT_MAX)) (PreH2 : (tail_n <= INT_MAX)) (PreH3 : (i <= INT_MAX)) (PreH4 : ((point_x (pivot0)) <= INT_MAX)) (PreH5 : ((point_y (pivot0)) <= INT_MAX)) (PreH6 : (top >= INT_MIN)) (PreH7 : (tail_n >= INT_MIN)) (PreH8 : (i >= INT_MIN)) (PreH9 : ((point_x (pivot0)) >= INT_MIN)) (PreH10 : ((point_y (pivot0)) >= INT_MIN)) (PreH11 : (top >= 1)) (PreH12 : (0 <= i)) (PreH13 : (i < tail_n)) (PreH14 : (top <= i)) (PreH15 : (0 <= tail_n)) (PreH16 : (tail_n < INT_MAX)) (PreH17 : (tail_n = ((@Zlength Point) (l)))) (PreH18 : ((top + 1 ) = ((@Zlength Point) (((@rev Point) (stk)))))) (PreH19 : ((tail_n + 1 ) <= n_full)) (PreH20 : (point_polar_sorted pivot0 l )) (PreH21 : (point_in_bound pivot0 )) (PreH22 : (points_in_bound l )) (PreH23 : (points_in_bound ((@rev Point) (stk)) )) (PreH24 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) (build_hull_c_step (l) (i)) X )),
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
  **  (PointArray.undef_seg hull (tail_n + 1 ) n_full )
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

Definition build_hull_from_sorted_tail_dedup_partial_solve_wit_9_pure_split_goal_1 :=
forall (pivot0: Point) (l: (@list Point)) (n_full: Z) (X: (unit -> ((@list Point) -> Prop))) (pivot: Z) (sorted_tail: Z) (tail_n: Z) (hull: Z) (stk: (@list Point)) (i: Z) (top: Z)  `(Inhabited Point) (PreH1 : (top <= INT_MAX)) (PreH2 : (tail_n <= INT_MAX)) (PreH3 : (i <= INT_MAX)) (PreH4 : ((point_x (pivot0)) <= INT_MAX)) (PreH5 : ((point_y (pivot0)) <= INT_MAX)) (PreH6 : (top >= INT_MIN)) (PreH7 : (tail_n >= INT_MIN)) (PreH8 : (i >= INT_MIN)) (PreH9 : ((point_x (pivot0)) >= INT_MIN)) (PreH10 : ((point_y (pivot0)) >= INT_MIN)) (PreH11 : (top >= 1)) (PreH12 : (0 <= i)) (PreH13 : (i < tail_n)) (PreH14 : (top <= i)) (PreH15 : (0 <= tail_n)) (PreH16 : (tail_n < INT_MAX)) (PreH17 : (tail_n = ((@Zlength Point) (l)))) (PreH18 : ((top + 1 ) = ((@Zlength Point) (((@rev Point) (stk)))))) (PreH19 : ((tail_n + 1 ) <= n_full)) (PreH20 : (point_polar_sorted pivot0 l )) (PreH21 : (point_in_bound pivot0 )) (PreH22 : (points_in_bound l )) (PreH23 : (points_in_bound ((@rev Point) (stk)) )) (PreH24 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) (build_hull_c_step (l) (i)) X )),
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
  **  (PointArray.undef_seg hull (tail_n + 1 ) n_full )
|--
  “ ((-point_bound) <= (point_x ((Znth ((top - 1 ) - 0 ) ((@rev Point) (stk)) inhabitant)))) ”
.

Definition build_hull_from_sorted_tail_dedup_partial_solve_wit_9_pure_split_goal_2 :=
forall (pivot0: Point) (l: (@list Point)) (n_full: Z) (X: (unit -> ((@list Point) -> Prop))) (pivot: Z) (sorted_tail: Z) (tail_n: Z) (hull: Z) (stk: (@list Point)) (i: Z) (top: Z)  `(Inhabited Point) (PreH1 : (top <= INT_MAX)) (PreH2 : (tail_n <= INT_MAX)) (PreH3 : (i <= INT_MAX)) (PreH4 : ((point_x (pivot0)) <= INT_MAX)) (PreH5 : ((point_y (pivot0)) <= INT_MAX)) (PreH6 : (top >= INT_MIN)) (PreH7 : (tail_n >= INT_MIN)) (PreH8 : (i >= INT_MIN)) (PreH9 : ((point_x (pivot0)) >= INT_MIN)) (PreH10 : ((point_y (pivot0)) >= INT_MIN)) (PreH11 : (top >= 1)) (PreH12 : (0 <= i)) (PreH13 : (i < tail_n)) (PreH14 : (top <= i)) (PreH15 : (0 <= tail_n)) (PreH16 : (tail_n < INT_MAX)) (PreH17 : (tail_n = ((@Zlength Point) (l)))) (PreH18 : ((top + 1 ) = ((@Zlength Point) (((@rev Point) (stk)))))) (PreH19 : ((tail_n + 1 ) <= n_full)) (PreH20 : (point_polar_sorted pivot0 l )) (PreH21 : (point_in_bound pivot0 )) (PreH22 : (points_in_bound l )) (PreH23 : (points_in_bound ((@rev Point) (stk)) )) (PreH24 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) (build_hull_c_step (l) (i)) X )),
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
  **  (PointArray.undef_seg hull (tail_n + 1 ) n_full )
|--
  “ ((point_x ((Znth ((top - 1 ) - 0 ) ((@rev Point) (stk)) inhabitant))) <= point_bound) ”
.

Definition build_hull_from_sorted_tail_dedup_partial_solve_wit_9_pure_split_goal_3 :=
forall (pivot0: Point) (l: (@list Point)) (n_full: Z) (X: (unit -> ((@list Point) -> Prop))) (pivot: Z) (sorted_tail: Z) (tail_n: Z) (hull: Z) (stk: (@list Point)) (i: Z) (top: Z)  `(Inhabited Point) (PreH1 : (top <= INT_MAX)) (PreH2 : (tail_n <= INT_MAX)) (PreH3 : (i <= INT_MAX)) (PreH4 : ((point_x (pivot0)) <= INT_MAX)) (PreH5 : ((point_y (pivot0)) <= INT_MAX)) (PreH6 : (top >= INT_MIN)) (PreH7 : (tail_n >= INT_MIN)) (PreH8 : (i >= INT_MIN)) (PreH9 : ((point_x (pivot0)) >= INT_MIN)) (PreH10 : ((point_y (pivot0)) >= INT_MIN)) (PreH11 : (top >= 1)) (PreH12 : (0 <= i)) (PreH13 : (i < tail_n)) (PreH14 : (top <= i)) (PreH15 : (0 <= tail_n)) (PreH16 : (tail_n < INT_MAX)) (PreH17 : (tail_n = ((@Zlength Point) (l)))) (PreH18 : ((top + 1 ) = ((@Zlength Point) (((@rev Point) (stk)))))) (PreH19 : ((tail_n + 1 ) <= n_full)) (PreH20 : (point_polar_sorted pivot0 l )) (PreH21 : (point_in_bound pivot0 )) (PreH22 : (points_in_bound l )) (PreH23 : (points_in_bound ((@rev Point) (stk)) )) (PreH24 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) (build_hull_c_step (l) (i)) X )),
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
  **  (PointArray.undef_seg hull (tail_n + 1 ) n_full )
|--
  “ ((-point_bound) <= (point_y ((Znth ((top - 1 ) - 0 ) ((@rev Point) (stk)) inhabitant)))) ”
.

Definition build_hull_from_sorted_tail_dedup_partial_solve_wit_9_pure_split_goal_4 :=
forall (pivot0: Point) (l: (@list Point)) (n_full: Z) (X: (unit -> ((@list Point) -> Prop))) (pivot: Z) (sorted_tail: Z) (tail_n: Z) (hull: Z) (stk: (@list Point)) (i: Z) (top: Z)  `(Inhabited Point) (PreH1 : (top <= INT_MAX)) (PreH2 : (tail_n <= INT_MAX)) (PreH3 : (i <= INT_MAX)) (PreH4 : ((point_x (pivot0)) <= INT_MAX)) (PreH5 : ((point_y (pivot0)) <= INT_MAX)) (PreH6 : (top >= INT_MIN)) (PreH7 : (tail_n >= INT_MIN)) (PreH8 : (i >= INT_MIN)) (PreH9 : ((point_x (pivot0)) >= INT_MIN)) (PreH10 : ((point_y (pivot0)) >= INT_MIN)) (PreH11 : (top >= 1)) (PreH12 : (0 <= i)) (PreH13 : (i < tail_n)) (PreH14 : (top <= i)) (PreH15 : (0 <= tail_n)) (PreH16 : (tail_n < INT_MAX)) (PreH17 : (tail_n = ((@Zlength Point) (l)))) (PreH18 : ((top + 1 ) = ((@Zlength Point) (((@rev Point) (stk)))))) (PreH19 : ((tail_n + 1 ) <= n_full)) (PreH20 : (point_polar_sorted pivot0 l )) (PreH21 : (point_in_bound pivot0 )) (PreH22 : (points_in_bound l )) (PreH23 : (points_in_bound ((@rev Point) (stk)) )) (PreH24 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) (build_hull_c_step (l) (i)) X )),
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
  **  (PointArray.undef_seg hull (tail_n + 1 ) n_full )
|--
  “ ((point_y ((Znth ((top - 1 ) - 0 ) ((@rev Point) (stk)) inhabitant))) <= point_bound) ”
.

Definition build_hull_from_sorted_tail_dedup_partial_solve_wit_9_pure_split_goal_5 :=
forall (pivot0: Point) (l: (@list Point)) (n_full: Z) (X: (unit -> ((@list Point) -> Prop))) (pivot: Z) (sorted_tail: Z) (tail_n: Z) (hull: Z) (stk: (@list Point)) (i: Z) (top: Z)  `(Inhabited Point) (PreH1 : (top <= INT_MAX)) (PreH2 : (tail_n <= INT_MAX)) (PreH3 : (i <= INT_MAX)) (PreH4 : ((point_x (pivot0)) <= INT_MAX)) (PreH5 : ((point_y (pivot0)) <= INT_MAX)) (PreH6 : (top >= INT_MIN)) (PreH7 : (tail_n >= INT_MIN)) (PreH8 : (i >= INT_MIN)) (PreH9 : ((point_x (pivot0)) >= INT_MIN)) (PreH10 : ((point_y (pivot0)) >= INT_MIN)) (PreH11 : (top >= 1)) (PreH12 : (0 <= i)) (PreH13 : (i < tail_n)) (PreH14 : (top <= i)) (PreH15 : (0 <= tail_n)) (PreH16 : (tail_n < INT_MAX)) (PreH17 : (tail_n = ((@Zlength Point) (l)))) (PreH18 : ((top + 1 ) = ((@Zlength Point) (((@rev Point) (stk)))))) (PreH19 : ((tail_n + 1 ) <= n_full)) (PreH20 : (point_polar_sorted pivot0 l )) (PreH21 : (point_in_bound pivot0 )) (PreH22 : (points_in_bound l )) (PreH23 : (points_in_bound ((@rev Point) (stk)) )) (PreH24 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) (build_hull_c_step (l) (i)) X )),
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
  **  (PointArray.undef_seg hull (tail_n + 1 ) n_full )
|--
  “ ((-point_bound) <= (point_x ((Znth (top - 0 ) ((@rev Point) (stk)) inhabitant)))) ”
.

Definition build_hull_from_sorted_tail_dedup_partial_solve_wit_9_pure_split_goal_6 :=
forall (pivot0: Point) (l: (@list Point)) (n_full: Z) (X: (unit -> ((@list Point) -> Prop))) (pivot: Z) (sorted_tail: Z) (tail_n: Z) (hull: Z) (stk: (@list Point)) (i: Z) (top: Z)  `(Inhabited Point) (PreH1 : (top <= INT_MAX)) (PreH2 : (tail_n <= INT_MAX)) (PreH3 : (i <= INT_MAX)) (PreH4 : ((point_x (pivot0)) <= INT_MAX)) (PreH5 : ((point_y (pivot0)) <= INT_MAX)) (PreH6 : (top >= INT_MIN)) (PreH7 : (tail_n >= INT_MIN)) (PreH8 : (i >= INT_MIN)) (PreH9 : ((point_x (pivot0)) >= INT_MIN)) (PreH10 : ((point_y (pivot0)) >= INT_MIN)) (PreH11 : (top >= 1)) (PreH12 : (0 <= i)) (PreH13 : (i < tail_n)) (PreH14 : (top <= i)) (PreH15 : (0 <= tail_n)) (PreH16 : (tail_n < INT_MAX)) (PreH17 : (tail_n = ((@Zlength Point) (l)))) (PreH18 : ((top + 1 ) = ((@Zlength Point) (((@rev Point) (stk)))))) (PreH19 : ((tail_n + 1 ) <= n_full)) (PreH20 : (point_polar_sorted pivot0 l )) (PreH21 : (point_in_bound pivot0 )) (PreH22 : (points_in_bound l )) (PreH23 : (points_in_bound ((@rev Point) (stk)) )) (PreH24 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) (build_hull_c_step (l) (i)) X )),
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
  **  (PointArray.undef_seg hull (tail_n + 1 ) n_full )
|--
  “ ((point_x ((Znth (top - 0 ) ((@rev Point) (stk)) inhabitant))) <= point_bound) ”
.

Definition build_hull_from_sorted_tail_dedup_partial_solve_wit_9_pure_split_goal_7 :=
forall (pivot0: Point) (l: (@list Point)) (n_full: Z) (X: (unit -> ((@list Point) -> Prop))) (pivot: Z) (sorted_tail: Z) (tail_n: Z) (hull: Z) (stk: (@list Point)) (i: Z) (top: Z)  `(Inhabited Point) (PreH1 : (top <= INT_MAX)) (PreH2 : (tail_n <= INT_MAX)) (PreH3 : (i <= INT_MAX)) (PreH4 : ((point_x (pivot0)) <= INT_MAX)) (PreH5 : ((point_y (pivot0)) <= INT_MAX)) (PreH6 : (top >= INT_MIN)) (PreH7 : (tail_n >= INT_MIN)) (PreH8 : (i >= INT_MIN)) (PreH9 : ((point_x (pivot0)) >= INT_MIN)) (PreH10 : ((point_y (pivot0)) >= INT_MIN)) (PreH11 : (top >= 1)) (PreH12 : (0 <= i)) (PreH13 : (i < tail_n)) (PreH14 : (top <= i)) (PreH15 : (0 <= tail_n)) (PreH16 : (tail_n < INT_MAX)) (PreH17 : (tail_n = ((@Zlength Point) (l)))) (PreH18 : ((top + 1 ) = ((@Zlength Point) (((@rev Point) (stk)))))) (PreH19 : ((tail_n + 1 ) <= n_full)) (PreH20 : (point_polar_sorted pivot0 l )) (PreH21 : (point_in_bound pivot0 )) (PreH22 : (points_in_bound l )) (PreH23 : (points_in_bound ((@rev Point) (stk)) )) (PreH24 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) (build_hull_c_step (l) (i)) X )),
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
  **  (PointArray.undef_seg hull (tail_n + 1 ) n_full )
|--
  “ ((-point_bound) <= (point_y ((Znth (top - 0 ) ((@rev Point) (stk)) inhabitant)))) ”
.

Definition build_hull_from_sorted_tail_dedup_partial_solve_wit_9_pure_split_goal_8 :=
forall (pivot0: Point) (l: (@list Point)) (n_full: Z) (X: (unit -> ((@list Point) -> Prop))) (pivot: Z) (sorted_tail: Z) (tail_n: Z) (hull: Z) (stk: (@list Point)) (i: Z) (top: Z)  `(Inhabited Point) (PreH1 : (top <= INT_MAX)) (PreH2 : (tail_n <= INT_MAX)) (PreH3 : (i <= INT_MAX)) (PreH4 : ((point_x (pivot0)) <= INT_MAX)) (PreH5 : ((point_y (pivot0)) <= INT_MAX)) (PreH6 : (top >= INT_MIN)) (PreH7 : (tail_n >= INT_MIN)) (PreH8 : (i >= INT_MIN)) (PreH9 : ((point_x (pivot0)) >= INT_MIN)) (PreH10 : ((point_y (pivot0)) >= INT_MIN)) (PreH11 : (top >= 1)) (PreH12 : (0 <= i)) (PreH13 : (i < tail_n)) (PreH14 : (top <= i)) (PreH15 : (0 <= tail_n)) (PreH16 : (tail_n < INT_MAX)) (PreH17 : (tail_n = ((@Zlength Point) (l)))) (PreH18 : ((top + 1 ) = ((@Zlength Point) (((@rev Point) (stk)))))) (PreH19 : ((tail_n + 1 ) <= n_full)) (PreH20 : (point_polar_sorted pivot0 l )) (PreH21 : (point_in_bound pivot0 )) (PreH22 : (points_in_bound l )) (PreH23 : (points_in_bound ((@rev Point) (stk)) )) (PreH24 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) (build_hull_c_step (l) (i)) X )),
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
  **  (PointArray.undef_seg hull (tail_n + 1 ) n_full )
|--
  “ ((point_y ((Znth (top - 0 ) ((@rev Point) (stk)) inhabitant))) <= point_bound) ”
.

Definition build_hull_from_sorted_tail_dedup_partial_solve_wit_9_pure_split_goal_9 :=
forall (pivot0: Point) (l: (@list Point)) (n_full: Z) (X: (unit -> ((@list Point) -> Prop))) (pivot: Z) (sorted_tail: Z) (tail_n: Z) (hull: Z) (stk: (@list Point)) (i: Z) (top: Z)  `(Inhabited Point) (PreH1 : (top <= INT_MAX)) (PreH2 : (tail_n <= INT_MAX)) (PreH3 : (i <= INT_MAX)) (PreH4 : ((point_x (pivot0)) <= INT_MAX)) (PreH5 : ((point_y (pivot0)) <= INT_MAX)) (PreH6 : (top >= INT_MIN)) (PreH7 : (tail_n >= INT_MIN)) (PreH8 : (i >= INT_MIN)) (PreH9 : ((point_x (pivot0)) >= INT_MIN)) (PreH10 : ((point_y (pivot0)) >= INT_MIN)) (PreH11 : (top >= 1)) (PreH12 : (0 <= i)) (PreH13 : (i < tail_n)) (PreH14 : (top <= i)) (PreH15 : (0 <= tail_n)) (PreH16 : (tail_n < INT_MAX)) (PreH17 : (tail_n = ((@Zlength Point) (l)))) (PreH18 : ((top + 1 ) = ((@Zlength Point) (((@rev Point) (stk)))))) (PreH19 : ((tail_n + 1 ) <= n_full)) (PreH20 : (point_polar_sorted pivot0 l )) (PreH21 : (point_in_bound pivot0 )) (PreH22 : (points_in_bound l )) (PreH23 : (points_in_bound ((@rev Point) (stk)) )) (PreH24 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) (build_hull_c_step (l) (i)) X )),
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
  **  (PointArray.undef_seg hull (tail_n + 1 ) n_full )
|--
  “ ((-point_bound) <= (point_x ((Znth i l inhabitant)))) ”
.

Definition build_hull_from_sorted_tail_dedup_partial_solve_wit_9_pure_split_goal_10 :=
forall (pivot0: Point) (l: (@list Point)) (n_full: Z) (X: (unit -> ((@list Point) -> Prop))) (pivot: Z) (sorted_tail: Z) (tail_n: Z) (hull: Z) (stk: (@list Point)) (i: Z) (top: Z)  `(Inhabited Point) (PreH1 : (top <= INT_MAX)) (PreH2 : (tail_n <= INT_MAX)) (PreH3 : (i <= INT_MAX)) (PreH4 : ((point_x (pivot0)) <= INT_MAX)) (PreH5 : ((point_y (pivot0)) <= INT_MAX)) (PreH6 : (top >= INT_MIN)) (PreH7 : (tail_n >= INT_MIN)) (PreH8 : (i >= INT_MIN)) (PreH9 : ((point_x (pivot0)) >= INT_MIN)) (PreH10 : ((point_y (pivot0)) >= INT_MIN)) (PreH11 : (top >= 1)) (PreH12 : (0 <= i)) (PreH13 : (i < tail_n)) (PreH14 : (top <= i)) (PreH15 : (0 <= tail_n)) (PreH16 : (tail_n < INT_MAX)) (PreH17 : (tail_n = ((@Zlength Point) (l)))) (PreH18 : ((top + 1 ) = ((@Zlength Point) (((@rev Point) (stk)))))) (PreH19 : ((tail_n + 1 ) <= n_full)) (PreH20 : (point_polar_sorted pivot0 l )) (PreH21 : (point_in_bound pivot0 )) (PreH22 : (points_in_bound l )) (PreH23 : (points_in_bound ((@rev Point) (stk)) )) (PreH24 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) (build_hull_c_step (l) (i)) X )),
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
  **  (PointArray.undef_seg hull (tail_n + 1 ) n_full )
|--
  “ ((point_x ((Znth i l inhabitant))) <= point_bound) ”
.

Definition build_hull_from_sorted_tail_dedup_partial_solve_wit_9_pure_split_goal_11 :=
forall (pivot0: Point) (l: (@list Point)) (n_full: Z) (X: (unit -> ((@list Point) -> Prop))) (pivot: Z) (sorted_tail: Z) (tail_n: Z) (hull: Z) (stk: (@list Point)) (i: Z) (top: Z)  `(Inhabited Point) (PreH1 : (top <= INT_MAX)) (PreH2 : (tail_n <= INT_MAX)) (PreH3 : (i <= INT_MAX)) (PreH4 : ((point_x (pivot0)) <= INT_MAX)) (PreH5 : ((point_y (pivot0)) <= INT_MAX)) (PreH6 : (top >= INT_MIN)) (PreH7 : (tail_n >= INT_MIN)) (PreH8 : (i >= INT_MIN)) (PreH9 : ((point_x (pivot0)) >= INT_MIN)) (PreH10 : ((point_y (pivot0)) >= INT_MIN)) (PreH11 : (top >= 1)) (PreH12 : (0 <= i)) (PreH13 : (i < tail_n)) (PreH14 : (top <= i)) (PreH15 : (0 <= tail_n)) (PreH16 : (tail_n < INT_MAX)) (PreH17 : (tail_n = ((@Zlength Point) (l)))) (PreH18 : ((top + 1 ) = ((@Zlength Point) (((@rev Point) (stk)))))) (PreH19 : ((tail_n + 1 ) <= n_full)) (PreH20 : (point_polar_sorted pivot0 l )) (PreH21 : (point_in_bound pivot0 )) (PreH22 : (points_in_bound l )) (PreH23 : (points_in_bound ((@rev Point) (stk)) )) (PreH24 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) (build_hull_c_step (l) (i)) X )),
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
  **  (PointArray.undef_seg hull (tail_n + 1 ) n_full )
|--
  “ ((-point_bound) <= (point_y ((Znth i l inhabitant)))) ”
.

Definition build_hull_from_sorted_tail_dedup_partial_solve_wit_9_pure_split_goal_12 :=
forall (pivot0: Point) (l: (@list Point)) (n_full: Z) (X: (unit -> ((@list Point) -> Prop))) (pivot: Z) (sorted_tail: Z) (tail_n: Z) (hull: Z) (stk: (@list Point)) (i: Z) (top: Z)  `(Inhabited Point) (PreH1 : (top <= INT_MAX)) (PreH2 : (tail_n <= INT_MAX)) (PreH3 : (i <= INT_MAX)) (PreH4 : ((point_x (pivot0)) <= INT_MAX)) (PreH5 : ((point_y (pivot0)) <= INT_MAX)) (PreH6 : (top >= INT_MIN)) (PreH7 : (tail_n >= INT_MIN)) (PreH8 : (i >= INT_MIN)) (PreH9 : ((point_x (pivot0)) >= INT_MIN)) (PreH10 : ((point_y (pivot0)) >= INT_MIN)) (PreH11 : (top >= 1)) (PreH12 : (0 <= i)) (PreH13 : (i < tail_n)) (PreH14 : (top <= i)) (PreH15 : (0 <= tail_n)) (PreH16 : (tail_n < INT_MAX)) (PreH17 : (tail_n = ((@Zlength Point) (l)))) (PreH18 : ((top + 1 ) = ((@Zlength Point) (((@rev Point) (stk)))))) (PreH19 : ((tail_n + 1 ) <= n_full)) (PreH20 : (point_polar_sorted pivot0 l )) (PreH21 : (point_in_bound pivot0 )) (PreH22 : (points_in_bound l )) (PreH23 : (points_in_bound ((@rev Point) (stk)) )) (PreH24 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) (build_hull_c_step (l) (i)) X )),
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
  **  (PointArray.undef_seg hull (tail_n + 1 ) n_full )
|--
  “ ((point_y ((Znth i l inhabitant))) <= point_bound) ”
.

Definition build_hull_from_sorted_tail_dedup_partial_solve_wit_9_aux :=
forall (pivot0: Point) (l: (@list Point)) (n_full: Z) (X: (unit -> ((@list Point) -> Prop))) (pivot: Z) (sorted_tail: Z) (tail_n: Z) (hull: Z) (stk: (@list Point)) (i: Z) (top: Z)  `(Inhabited Point) (PreH1 : (top >= 1)) (PreH2 : (0 <= i)) (PreH3 : (i < tail_n)) (PreH4 : (top <= i)) (PreH5 : (0 <= tail_n)) (PreH6 : (tail_n < INT_MAX)) (PreH7 : (tail_n = ((@Zlength Point) (l)))) (PreH8 : ((top + 1 ) = ((@Zlength Point) (((@rev Point) (stk)))))) (PreH9 : ((tail_n + 1 ) <= n_full)) (PreH10 : (point_polar_sorted pivot0 l )) (PreH11 : (point_in_bound pivot0 )) (PreH12 : (points_in_bound l )) (PreH13 : (points_in_bound ((@rev Point) (stk)) )) (PreH14 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) (build_hull_c_step (l) (i)) X )),
  (PointArray.full sorted_tail tail_n l )
  **  (PointArray.seg hull 0 (top + 1 ) ((@rev Point) (stk)) )
  **  ((&((pivot)  # "Point" ->ₛ "y")) # Int  |-> (point_y (pivot0)))
  **  ((&((pivot)  # "Point" ->ₛ "x")) # Int  |-> (point_x (pivot0)))
  **  (PointArray.undef_seg hull (top + 1 ) (tail_n + 1 ) )
  **  (PointArray.undef_seg hull (tail_n + 1 ) n_full )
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
  &&  “ ((tail_n + 1 ) <= n_full) ”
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
  **  (PointArray.undef_seg hull (tail_n + 1 ) n_full )
.

Definition build_hull_from_sorted_tail_dedup_partial_solve_wit_9 := build_hull_from_sorted_tail_dedup_partial_solve_wit_9_pure -> build_hull_from_sorted_tail_dedup_partial_solve_wit_9_aux.

Definition build_hull_from_sorted_tail_dedup_partial_solve_wit_10 :=
forall (pivot0: Point) (l: (@list Point)) (n_full: Z) (X: (unit -> ((@list Point) -> Prop))) (pivot: Z) (sorted_tail: Z) (tail_n: Z) (hull: Z) (stk: (@list Point)) (i: Z) (top: Z)  `(Inhabited Point) (PreH1 : (top < 1)) (PreH2 : (0 <= i)) (PreH3 : (i < tail_n)) (PreH4 : (top <= i)) (PreH5 : (0 <= tail_n)) (PreH6 : (tail_n < INT_MAX)) (PreH7 : (tail_n = ((@Zlength Point) (l)))) (PreH8 : ((top + 1 ) = ((@Zlength Point) (((@rev Point) (stk)))))) (PreH9 : ((tail_n + 1 ) <= n_full)) (PreH10 : (point_polar_sorted pivot0 l )) (PreH11 : (point_in_bound pivot0 )) (PreH12 : (points_in_bound l )) (PreH13 : (points_in_bound ((@rev Point) (stk)) )) (PreH14 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) (build_hull_c_step (l) (i)) X )),
  (store_point pivot pivot0 )
  **  (PointArray.full sorted_tail tail_n l )
  **  (PointArray.seg hull 0 (top + 1 ) ((@rev Point) (stk)) )
  **  (PointArray.undef_seg hull (top + 1 ) (tail_n + 1 ) )
  **  (PointArray.undef_seg hull (tail_n + 1 ) n_full )
|--
  “ (top < 1) ”
  &&  “ (0 <= i) ”
  &&  “ (i < tail_n) ”
  &&  “ (top <= i) ”
  &&  “ (0 <= tail_n) ”
  &&  “ (tail_n < INT_MAX) ”
  &&  “ (tail_n = ((@Zlength Point) (l))) ”
  &&  “ ((top + 1 ) = ((@Zlength Point) (((@rev Point) (stk))))) ”
  &&  “ ((tail_n + 1 ) <= n_full) ”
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
  **  (PointArray.undef_seg hull (tail_n + 1 ) n_full )
.

Definition build_hull_from_sorted_tail_dedup_partial_solve_wit_11 :=
forall (pivot0: Point) (l: (@list Point)) (n_full: Z) (X: (unit -> ((@list Point) -> Prop))) (pivot: Z) (sorted_tail: Z) (tail_n: Z) (hull: Z) (stk: (@list Point)) (i: Z) (top: Z)  (PreH1 : (top < 1)) (PreH2 : (0 <= i)) (PreH3 : (i < tail_n)) (PreH4 : (top <= i)) (PreH5 : (0 <= tail_n)) (PreH6 : (tail_n < INT_MAX)) (PreH7 : (tail_n = ((@Zlength Point) (l)))) (PreH8 : ((top + 1 ) = ((@Zlength Point) (((@rev Point) (stk)))))) (PreH9 : ((tail_n + 1 ) <= n_full)) (PreH10 : (point_polar_sorted pivot0 l )) (PreH11 : (point_in_bound pivot0 )) (PreH12 : (points_in_bound l )) (PreH13 : (points_in_bound ((@rev Point) (stk)) )) (PreH14 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) (build_hull_c_step (l) (i)) X )),
  (PointArray.full sorted_tail tail_n l )
  **  ((&((pivot)  # "Point" ->ₛ "y")) # Int  |-> (point_y (pivot0)))
  **  ((&((pivot)  # "Point" ->ₛ "x")) # Int  |-> (point_x (pivot0)))
  **  (PointArray.seg hull 0 (top + 1 ) ((@rev Point) (stk)) )
  **  (PointArray.undef_seg hull (top + 1 ) (tail_n + 1 ) )
  **  (PointArray.undef_seg hull (tail_n + 1 ) n_full )
|--
  “ (top < 1) ”
  &&  “ (0 <= i) ”
  &&  “ (i < tail_n) ”
  &&  “ (top <= i) ”
  &&  “ (0 <= tail_n) ”
  &&  “ (tail_n < INT_MAX) ”
  &&  “ (tail_n = ((@Zlength Point) (l))) ”
  &&  “ ((top + 1 ) = ((@Zlength Point) (((@rev Point) (stk))))) ”
  &&  “ ((tail_n + 1 ) <= n_full) ”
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
  **  (PointArray.undef_seg hull (tail_n + 1 ) n_full )
.

Definition build_hull_from_sorted_tail_dedup_partial_solve_wit_12 :=
forall (pivot0: Point) (l: (@list Point)) (n_full: Z) (X: (unit -> ((@list Point) -> Prop))) (pivot: Z) (sorted_tail: Z) (tail_n: Z) (hull: Z) (stk: (@list Point)) (i: Z) (top: Z) (retval: Z)  `(Inhabited Point) (PreH1 : (retval > 0)) (PreH2 : (retval = (point_cross_by_value ((point_x ((Znth ((top - 1 ) - 0 ) ((@rev Point) (stk)) inhabitant)))) ((point_y ((Znth ((top - 1 ) - 0 ) ((@rev Point) (stk)) inhabitant)))) ((point_x ((Znth (top - 0 ) ((@rev Point) (stk)) inhabitant)))) ((point_y ((Znth (top - 0 ) ((@rev Point) (stk)) inhabitant)))) ((point_x ((Znth i l inhabitant)))) ((point_y ((Znth i l inhabitant))))))) (PreH3 : (top >= 1)) (PreH4 : (0 <= i)) (PreH5 : (i < tail_n)) (PreH6 : (top <= i)) (PreH7 : (0 <= tail_n)) (PreH8 : (tail_n < INT_MAX)) (PreH9 : (tail_n = ((@Zlength Point) (l)))) (PreH10 : ((top + 1 ) = ((@Zlength Point) (((@rev Point) (stk)))))) (PreH11 : ((tail_n + 1 ) <= n_full)) (PreH12 : (point_polar_sorted pivot0 l )) (PreH13 : (point_in_bound pivot0 )) (PreH14 : (points_in_bound l )) (PreH15 : (points_in_bound ((@rev Point) (stk)) )) (PreH16 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) (build_hull_c_step (l) (i)) X )),
  (PointArray.full sorted_tail tail_n l )
  **  (PointArray.seg hull 0 (top + 1 ) ((@rev Point) (stk)) )
  **  ((&((pivot)  # "Point" ->ₛ "y")) # Int  |-> (point_y (pivot0)))
  **  ((&((pivot)  # "Point" ->ₛ "x")) # Int  |-> (point_x (pivot0)))
  **  (PointArray.undef_seg hull (top + 1 ) (tail_n + 1 ) )
  **  (PointArray.undef_seg hull (tail_n + 1 ) n_full )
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
  &&  “ ((tail_n + 1 ) <= n_full) ”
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
  **  (PointArray.undef_seg hull (tail_n + 1 ) n_full )
.

Definition build_hull_from_sorted_tail_dedup_partial_solve_wit_13 :=
forall (pivot0: Point) (l: (@list Point)) (n_full: Z) (X: (unit -> ((@list Point) -> Prop))) (pivot: Z) (sorted_tail: Z) (tail_n: Z) (hull: Z) (stk: (@list Point)) (i: Z) (top: Z) (retval: Z)  `(Inhabited Point) (PreH1 : (retval > 0)) (PreH2 : (retval = (point_cross_by_value ((point_x ((Znth ((top - 1 ) - 0 ) ((@rev Point) (stk)) inhabitant)))) ((point_y ((Znth ((top - 1 ) - 0 ) ((@rev Point) (stk)) inhabitant)))) ((point_x ((Znth (top - 0 ) ((@rev Point) (stk)) inhabitant)))) ((point_y ((Znth (top - 0 ) ((@rev Point) (stk)) inhabitant)))) ((point_x ((Znth i l inhabitant)))) ((point_y ((Znth i l inhabitant))))))) (PreH3 : (top >= 1)) (PreH4 : (0 <= i)) (PreH5 : (i < tail_n)) (PreH6 : (top <= i)) (PreH7 : (0 <= tail_n)) (PreH8 : (tail_n < INT_MAX)) (PreH9 : (tail_n = ((@Zlength Point) (l)))) (PreH10 : ((top + 1 ) = ((@Zlength Point) (((@rev Point) (stk)))))) (PreH11 : ((tail_n + 1 ) <= n_full)) (PreH12 : (point_polar_sorted pivot0 l )) (PreH13 : (point_in_bound pivot0 )) (PreH14 : (points_in_bound l )) (PreH15 : (points_in_bound ((@rev Point) (stk)) )) (PreH16 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) (build_hull_c_step (l) (i)) X )),
  (PointArray.full sorted_tail tail_n l )
  **  (PointArray.seg hull 0 (top + 1 ) ((@rev Point) (stk)) )
  **  ((&((pivot)  # "Point" ->ₛ "y")) # Int  |-> (point_y (pivot0)))
  **  ((&((pivot)  # "Point" ->ₛ "x")) # Int  |-> (point_x (pivot0)))
  **  (PointArray.undef_seg hull (top + 1 ) (tail_n + 1 ) )
  **  (PointArray.undef_seg hull (tail_n + 1 ) n_full )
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
  &&  “ ((tail_n + 1 ) <= n_full) ”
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
  **  (PointArray.undef_seg hull (tail_n + 1 ) n_full )
.

Definition build_hull_from_sorted_tail_dedup_partial_solve_wit_14 :=
forall (pivot0: Point) (l: (@list Point)) (n_full: Z) (X: (unit -> ((@list Point) -> Prop))) (pivot: Z) (sorted_tail: Z) (tail_n: Z) (hull: Z) (stk: (@list Point)) (i: Z) (top: Z)  `(Inhabited Point) (PreH1 : (top < 1)) (PreH2 : (0 <= i)) (PreH3 : (i < tail_n)) (PreH4 : (top <= i)) (PreH5 : (0 <= tail_n)) (PreH6 : (tail_n < INT_MAX)) (PreH7 : (tail_n = ((@Zlength Point) (l)))) (PreH8 : ((top + 1 ) = ((@Zlength Point) (((@rev Point) (stk)))))) (PreH9 : ((tail_n + 1 ) <= n_full)) (PreH10 : (point_polar_sorted pivot0 l )) (PreH11 : (point_in_bound pivot0 )) (PreH12 : (points_in_bound l )) (PreH13 : (points_in_bound ((@rev Point) (stk)) )) (PreH14 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) (build_hull_c_step (l) (i)) X )),
  ((&(((hull + ((top + 1 ) * sizeof( "Point" ))))  # "Point" ->ₛ "x")) # Int  |-> (point_x ((Znth i l inhabitant))))
  **  (PointArray.undef_seg hull ((top + 1 ) + 1 ) (tail_n + 1 ) )
  **  ((&(((hull + ((top + 1 ) * sizeof( "Point" ))))  # "Point" ->ₛ "y")) # Int  |->_)
  **  (PointArray.full sorted_tail tail_n l )
  **  ((&((pivot)  # "Point" ->ₛ "y")) # Int  |-> (point_y (pivot0)))
  **  ((&((pivot)  # "Point" ->ₛ "x")) # Int  |-> (point_x (pivot0)))
  **  (PointArray.seg hull 0 (top + 1 ) ((@rev Point) (stk)) )
  **  (PointArray.undef_seg hull (tail_n + 1 ) n_full )
|--
  “ (top < 1) ”
  &&  “ (0 <= i) ”
  &&  “ (i < tail_n) ”
  &&  “ (top <= i) ”
  &&  “ (0 <= tail_n) ”
  &&  “ (tail_n < INT_MAX) ”
  &&  “ (tail_n = ((@Zlength Point) (l))) ”
  &&  “ ((top + 1 ) = ((@Zlength Point) (((@rev Point) (stk))))) ”
  &&  “ ((tail_n + 1 ) <= n_full) ”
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
  **  (PointArray.undef_seg hull (tail_n + 1 ) n_full )
.

Definition build_hull_from_sorted_tail_dedup_partial_solve_wit_15 :=
forall (pivot0: Point) (l: (@list Point)) (n_full: Z) (X: (unit -> ((@list Point) -> Prop))) (pivot: Z) (sorted_tail: Z) (tail_n: Z) (hull: Z) (stk: (@list Point)) (i: Z) (top: Z) (retval: Z)  `(Inhabited Point) (PreH1 : (retval > 0)) (PreH2 : (retval = (point_cross_by_value ((point_x ((Znth ((top - 1 ) - 0 ) ((@rev Point) (stk)) inhabitant)))) ((point_y ((Znth ((top - 1 ) - 0 ) ((@rev Point) (stk)) inhabitant)))) ((point_x ((Znth (top - 0 ) ((@rev Point) (stk)) inhabitant)))) ((point_y ((Znth (top - 0 ) ((@rev Point) (stk)) inhabitant)))) ((point_x ((Znth i l inhabitant)))) ((point_y ((Znth i l inhabitant))))))) (PreH3 : (top >= 1)) (PreH4 : (0 <= i)) (PreH5 : (i < tail_n)) (PreH6 : (top <= i)) (PreH7 : (0 <= tail_n)) (PreH8 : (tail_n < INT_MAX)) (PreH9 : (tail_n = ((@Zlength Point) (l)))) (PreH10 : ((top + 1 ) = ((@Zlength Point) (((@rev Point) (stk)))))) (PreH11 : ((tail_n + 1 ) <= n_full)) (PreH12 : (point_polar_sorted pivot0 l )) (PreH13 : (point_in_bound pivot0 )) (PreH14 : (points_in_bound l )) (PreH15 : (points_in_bound ((@rev Point) (stk)) )) (PreH16 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (stk)) (build_hull_c_step (l) (i)) X )),
  ((&(((hull + ((top + 1 ) * sizeof( "Point" ))))  # "Point" ->ₛ "x")) # Int  |-> (point_x ((Znth i l inhabitant))))
  **  (PointArray.undef_seg hull ((top + 1 ) + 1 ) (tail_n + 1 ) )
  **  ((&(((hull + ((top + 1 ) * sizeof( "Point" ))))  # "Point" ->ₛ "y")) # Int  |->_)
  **  (PointArray.full sorted_tail tail_n l )
  **  (PointArray.seg hull 0 (top + 1 ) ((@rev Point) (stk)) )
  **  ((&((pivot)  # "Point" ->ₛ "y")) # Int  |-> (point_y (pivot0)))
  **  ((&((pivot)  # "Point" ->ₛ "x")) # Int  |-> (point_x (pivot0)))
  **  (PointArray.undef_seg hull (tail_n + 1 ) n_full )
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
  &&  “ ((tail_n + 1 ) <= n_full) ”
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
  **  (PointArray.undef_seg hull (tail_n + 1 ) n_full )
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
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z)  `(Inhabited Point) (PreH1 : (0 <= low)) (PreH2 : (low <= high)) (PreH3 : (high < n)) (PreH4 : (0 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (((@Zlength Point) (pts_l)) = n)) (PreH7 : (points_in_bound pts_l )) (PreH8 : (point_in_bound (point_mk (gx) (gy)) )) (PreH9 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH10 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_l low high )),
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
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z)  `(Inhabited Point) (PreH1 : (0 <= low)) (PreH2 : (low <= high)) (PreH3 : (high < n)) (PreH4 : (0 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (((@Zlength Point) (pts_l)) = n)) (PreH7 : (points_in_bound pts_l )) (PreH8 : (point_in_bound (point_mk (gx) (gy)) )) (PreH9 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH10 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_l low high )),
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
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z) (retval: Z)  `(Inhabited Point) (PreH1 : (retval = (point_cmp_polar ((point_mk (gx) (gy))) ((point_mk ((point_x ((Znth j pts_cur inhabitant)))) ((point_y ((Znth j pts_cur inhabitant)))))) ((point_mk (pivot_x) (pivot_y)))))) (PreH2 : (j < high)) (PreH3 : (((@Zlength Point) (pts_cur)) = n)) (PreH4 : (0 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (0 <= low)) (PreH7 : (low <= high)) (PreH8 : (high < n)) (PreH9 : ((low - 1 ) <= i)) (PreH10 : (i < j)) (PreH11 : (j <= high)) (PreH12 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH13 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH14 : (points_in_bound pts_cur )) (PreH15 : (point_in_bound (point_mk (gx) (gy)) )) (PreH16 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH17 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH18 : (leftmost (point_mk (gx) (gy)) pts_cur )) (PreH19 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_cur low high )) (PreH20 : (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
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
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z) (retval: Z)  `(Inhabited Point) (PreH1 : (retval <= 0)) (PreH2 : (retval = (point_cmp_polar ((point_mk (gx) (gy))) ((point_mk ((point_x ((Znth j pts_cur inhabitant)))) ((point_y ((Znth j pts_cur inhabitant)))))) ((point_mk (pivot_x) (pivot_y)))))) (PreH3 : (j < high)) (PreH4 : (((@Zlength Point) (pts_cur)) = n)) (PreH5 : (0 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (0 <= low)) (PreH8 : (low <= high)) (PreH9 : (high < n)) (PreH10 : ((low - 1 ) <= i)) (PreH11 : (i < j)) (PreH12 : (j <= high)) (PreH13 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH14 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH15 : (points_in_bound pts_cur )) (PreH16 : (point_in_bound (point_mk (gx) (gy)) )) (PreH17 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH18 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH19 : (leftmost (point_mk (gx) (gy)) pts_cur )) (PreH20 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_cur low high )) (PreH21 : (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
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
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z) (retval: Z)  `(Inhabited Point) (PreH1 : (retval <= 0)) (PreH2 : (retval = (point_cmp_polar ((point_mk (gx) (gy))) ((point_mk ((point_x ((Znth j pts_cur inhabitant)))) ((point_y ((Znth j pts_cur inhabitant)))))) ((point_mk (pivot_x) (pivot_y)))))) (PreH3 : (j < high)) (PreH4 : (((@Zlength Point) (pts_cur)) = n)) (PreH5 : (0 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (0 <= low)) (PreH8 : (low <= high)) (PreH9 : (high < n)) (PreH10 : ((low - 1 ) <= i)) (PreH11 : (i < j)) (PreH12 : (j <= high)) (PreH13 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH14 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH15 : (points_in_bound pts_cur )) (PreH16 : (point_in_bound (point_mk (gx) (gy)) )) (PreH17 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH18 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH19 : (leftmost (point_mk (gx) (gy)) pts_cur )) (PreH20 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_cur low high )) (PreH21 : (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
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
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z) (retval: Z)  `(Inhabited Point) (PreH1 : (((@Zlength Point) (pts_cur)) = n)) (PreH2 : ((i + 1 ) <> j)) (PreH3 : (retval <= 0)) (PreH4 : (retval = (point_cmp_polar ((point_mk (gx) (gy))) ((point_mk ((point_x ((Znth j pts_cur inhabitant)))) ((point_y ((Znth j pts_cur inhabitant)))))) ((point_mk (pivot_x) (pivot_y)))))) (PreH5 : (j < high)) (PreH6 : (((@Zlength Point) (pts_cur)) = n)) (PreH7 : (0 <= n)) (PreH8 : (n <= 50000)) (PreH9 : (0 <= low)) (PreH10 : (low <= high)) (PreH11 : (high < n)) (PreH12 : ((low - 1 ) <= i)) (PreH13 : (i < j)) (PreH14 : (j <= high)) (PreH15 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH16 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH17 : (points_in_bound pts_cur )) (PreH18 : (point_in_bound (point_mk (gx) (gy)) )) (PreH19 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH20 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH21 : (leftmost (point_mk (gx) (gy)) pts_cur )) (PreH22 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_cur low high )) (PreH23 : (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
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
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z) (retval: Z)  `(Inhabited Point) (PreH1 : (((@Zlength Point) (pts_cur)) = n)) (PreH2 : ((i + 1 ) <> j)) (PreH3 : (retval <= 0)) (PreH4 : (retval = (point_cmp_polar ((point_mk (gx) (gy))) ((point_mk ((point_x ((Znth j pts_cur inhabitant)))) ((point_y ((Znth j pts_cur inhabitant)))))) ((point_mk (pivot_x) (pivot_y)))))) (PreH5 : (j < high)) (PreH6 : (((@Zlength Point) (pts_cur)) = n)) (PreH7 : (0 <= n)) (PreH8 : (n <= 50000)) (PreH9 : (0 <= low)) (PreH10 : (low <= high)) (PreH11 : (high < n)) (PreH12 : ((low - 1 ) <= i)) (PreH13 : (i < j)) (PreH14 : (j <= high)) (PreH15 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH16 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH17 : (points_in_bound pts_cur )) (PreH18 : (point_in_bound (point_mk (gx) (gy)) )) (PreH19 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH20 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH21 : (leftmost (point_mk (gx) (gy)) pts_cur )) (PreH22 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_cur low high )) (PreH23 : (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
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
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z) (retval: Z)  `(Inhabited Point) (PreH1 : ((i + 1 ) = j)) (PreH2 : (retval <= 0)) (PreH3 : (retval = (point_cmp_polar ((point_mk (gx) (gy))) ((point_mk ((point_x ((Znth j pts_cur inhabitant)))) ((point_y ((Znth j pts_cur inhabitant)))))) ((point_mk (pivot_x) (pivot_y)))))) (PreH4 : (j < high)) (PreH5 : (((@Zlength Point) (pts_cur)) = n)) (PreH6 : (0 <= n)) (PreH7 : (n <= 50000)) (PreH8 : (0 <= low)) (PreH9 : (low <= high)) (PreH10 : (high < n)) (PreH11 : ((low - 1 ) <= i)) (PreH12 : (i < j)) (PreH13 : (j <= high)) (PreH14 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH15 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH16 : (points_in_bound pts_cur )) (PreH17 : (point_in_bound (point_mk (gx) (gy)) )) (PreH18 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH19 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH20 : (leftmost (point_mk (gx) (gy)) pts_cur )) (PreH21 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_cur low high )) (PreH22 : (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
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
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z) (retval: Z)  `(Inhabited Point) (PreH1 : ((i + 1 ) = j)) (PreH2 : (retval <= 0)) (PreH3 : (retval = (point_cmp_polar ((point_mk (gx) (gy))) ((point_mk ((point_x ((Znth j pts_cur inhabitant)))) ((point_y ((Znth j pts_cur inhabitant)))))) ((point_mk (pivot_x) (pivot_y)))))) (PreH4 : (j < high)) (PreH5 : (((@Zlength Point) (pts_cur)) = n)) (PreH6 : (0 <= n)) (PreH7 : (n <= 50000)) (PreH8 : (0 <= low)) (PreH9 : (low <= high)) (PreH10 : (high < n)) (PreH11 : ((low - 1 ) <= i)) (PreH12 : (i < j)) (PreH13 : (j <= high)) (PreH14 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH15 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH16 : (points_in_bound pts_cur )) (PreH17 : (point_in_bound (point_mk (gx) (gy)) )) (PreH18 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH19 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH20 : (leftmost (point_mk (gx) (gy)) pts_cur )) (PreH21 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_cur low high )) (PreH22 : (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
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
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z) (retval: Z)  `(Inhabited Point) (PreH1 : (retval > 0)) (PreH2 : (retval = (point_cmp_polar ((point_mk (gx) (gy))) ((point_mk ((point_x ((Znth j pts_cur inhabitant)))) ((point_y ((Znth j pts_cur inhabitant)))))) ((point_mk (pivot_x) (pivot_y)))))) (PreH3 : (j < high)) (PreH4 : (((@Zlength Point) (pts_cur)) = n)) (PreH5 : (0 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (0 <= low)) (PreH8 : (low <= high)) (PreH9 : (high < n)) (PreH10 : ((low - 1 ) <= i)) (PreH11 : (i < j)) (PreH12 : (j <= high)) (PreH13 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH14 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH15 : (points_in_bound pts_cur )) (PreH16 : (point_in_bound (point_mk (gx) (gy)) )) (PreH17 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH18 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH19 : (leftmost (point_mk (gx) (gy)) pts_cur )) (PreH20 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_cur low high )) (PreH21 : (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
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
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z) (retval: Z)  `(Inhabited Point) (PreH1 : (retval > 0)) (PreH2 : (retval = (point_cmp_polar ((point_mk (gx) (gy))) ((point_mk ((point_x ((Znth j pts_cur inhabitant)))) ((point_y ((Znth j pts_cur inhabitant)))))) ((point_mk (pivot_x) (pivot_y)))))) (PreH3 : (j < high)) (PreH4 : (((@Zlength Point) (pts_cur)) = n)) (PreH5 : (0 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (0 <= low)) (PreH8 : (low <= high)) (PreH9 : (high < n)) (PreH10 : ((low - 1 ) <= i)) (PreH11 : (i < j)) (PreH12 : (j <= high)) (PreH13 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH14 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH15 : (points_in_bound pts_cur )) (PreH16 : (point_in_bound (point_mk (gx) (gy)) )) (PreH17 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH18 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH19 : (leftmost (point_mk (gx) (gy)) pts_cur )) (PreH20 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_cur low high )) (PreH21 : (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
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
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z)  `(Inhabited Point) (PreH1 : (j >= high)) (PreH2 : (((@Zlength Point) (pts_cur)) = n)) (PreH3 : (0 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (0 <= low)) (PreH6 : (low <= high)) (PreH7 : (high < n)) (PreH8 : ((low - 1 ) <= i)) (PreH9 : (i < j)) (PreH10 : (j <= high)) (PreH11 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH12 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH13 : (points_in_bound pts_cur )) (PreH14 : (point_in_bound (point_mk (gx) (gy)) )) (PreH15 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH16 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH17 : (leftmost (point_mk (gx) (gy)) pts_cur )) (PreH18 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_cur low high )) (PreH19 : (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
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
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z)  `(Inhabited Point) (PreH1 : (j >= high)) (PreH2 : (((@Zlength Point) (pts_cur)) = n)) (PreH3 : (0 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (0 <= low)) (PreH6 : (low <= high)) (PreH7 : (high < n)) (PreH8 : ((low - 1 ) <= i)) (PreH9 : (i < j)) (PreH10 : (j <= high)) (PreH11 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH12 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH13 : (points_in_bound pts_cur )) (PreH14 : (point_in_bound (point_mk (gx) (gy)) )) (PreH15 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH16 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH17 : (leftmost (point_mk (gx) (gy)) pts_cur )) (PreH18 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_cur low high )) (PreH19 : (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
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
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z)  `(Inhabited Point) (PreH1 : ((i + 1 ) <> high)) (PreH2 : (j >= high)) (PreH3 : (((@Zlength Point) (pts_cur)) = n)) (PreH4 : (0 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (0 <= low)) (PreH7 : (low <= high)) (PreH8 : (high < n)) (PreH9 : ((low - 1 ) <= i)) (PreH10 : (i < j)) (PreH11 : (j <= high)) (PreH12 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH13 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH14 : (points_in_bound pts_cur )) (PreH15 : (point_in_bound (point_mk (gx) (gy)) )) (PreH16 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH17 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH18 : (leftmost (point_mk (gx) (gy)) pts_cur )) (PreH19 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_cur low high )) (PreH20 : (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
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
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z)  `(Inhabited Point) (PreH1 : ((i + 1 ) <> high)) (PreH2 : (j >= high)) (PreH3 : (((@Zlength Point) (pts_cur)) = n)) (PreH4 : (0 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (0 <= low)) (PreH7 : (low <= high)) (PreH8 : (high < n)) (PreH9 : ((low - 1 ) <= i)) (PreH10 : (i < j)) (PreH11 : (j <= high)) (PreH12 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH13 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH14 : (points_in_bound pts_cur )) (PreH15 : (point_in_bound (point_mk (gx) (gy)) )) (PreH16 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH17 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH18 : (leftmost (point_mk (gx) (gy)) pts_cur )) (PreH19 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_cur low high )) (PreH20 : (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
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
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z)  `(Inhabited Point) (PreH1 : ((i + 1 ) = high)) (PreH2 : (j >= high)) (PreH3 : (((@Zlength Point) (pts_cur)) = n)) (PreH4 : (0 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (0 <= low)) (PreH7 : (low <= high)) (PreH8 : (high < n)) (PreH9 : ((low - 1 ) <= i)) (PreH10 : (i < j)) (PreH11 : (j <= high)) (PreH12 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH13 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH14 : (points_in_bound pts_cur )) (PreH15 : (point_in_bound (point_mk (gx) (gy)) )) (PreH16 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH17 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH18 : (leftmost (point_mk (gx) (gy)) pts_cur )) (PreH19 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_cur low high )) (PreH20 : (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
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
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z)  `(Inhabited Point) (PreH1 : (((@Zlength Point) (pts_cur)) = n)) (PreH2 : ((i + 1 ) <> high)) (PreH3 : (j >= high)) (PreH4 : (((@Zlength Point) (pts_cur)) = n)) (PreH5 : (0 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (0 <= low)) (PreH8 : (low <= high)) (PreH9 : (high < n)) (PreH10 : ((low - 1 ) <= i)) (PreH11 : (i < j)) (PreH12 : (j <= high)) (PreH13 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH14 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH15 : (points_in_bound pts_cur )) (PreH16 : (point_in_bound (point_mk (gx) (gy)) )) (PreH17 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH18 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH19 : (leftmost (point_mk (gx) (gy)) pts_cur )) (PreH20 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_cur low high )) (PreH21 : (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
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
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z)  `(Inhabited Point) (PreH1 : (((@Zlength Point) (pts_cur)) = n)) (PreH2 : ((i + 1 ) <> high)) (PreH3 : (j >= high)) (PreH4 : (((@Zlength Point) (pts_cur)) = n)) (PreH5 : (0 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (0 <= low)) (PreH8 : (low <= high)) (PreH9 : (high < n)) (PreH10 : ((low - 1 ) <= i)) (PreH11 : (i < j)) (PreH12 : (j <= high)) (PreH13 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH14 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH15 : (points_in_bound pts_cur )) (PreH16 : (point_in_bound (point_mk (gx) (gy)) )) (PreH17 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH18 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH19 : (leftmost (point_mk (gx) (gy)) pts_cur )) (PreH20 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_cur low high )) (PreH21 : (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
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
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z)  `(Inhabited Point) (PreH1 : ((i + 1 ) = high)) (PreH2 : (j >= high)) (PreH3 : (((@Zlength Point) (pts_cur)) = n)) (PreH4 : (0 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (0 <= low)) (PreH7 : (low <= high)) (PreH8 : (high < n)) (PreH9 : ((low - 1 ) <= i)) (PreH10 : (i < j)) (PreH11 : (j <= high)) (PreH12 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH13 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH14 : (points_in_bound pts_cur )) (PreH15 : (point_in_bound (point_mk (gx) (gy)) )) (PreH16 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH17 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH18 : (leftmost (point_mk (gx) (gy)) pts_cur )) (PreH19 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_cur low high )) (PreH20 : (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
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
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z)  `(Inhabited Point) (PreH1 : (0 <= low)) (PreH2 : (low <= high)) (PreH3 : (high < n)) (PreH4 : (0 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (((@Zlength Point) (pts_l)) = n)) (PreH7 : (points_in_bound pts_l )) (PreH8 : (point_in_bound (point_mk (gx) (gy)) )) (PreH9 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH10 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_l low high )),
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
  &&  “ (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_cur low high ) ”
  &&  “ (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l pts_cur low high (point_mk ((point_x ((Znth high pts_l inhabitant)))) ((point_y ((Znth high pts_l inhabitant))))) (low - 1 ) low ) ”
  &&  (PointArray.full pts n pts_cur )
) \/
(
forall (pts_l: (@list Point)) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z)  `(Inhabited Point) (PreH1 : (0 <= low)) (PreH2 : (low <= high)) (PreH3 : (high < n)) (PreH4 : (0 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (((@Zlength Point) (pts_l)) = n)) (PreH7 : (points_in_bound pts_l )) (PreH8 : (point_in_bound (point_mk (gx) (gy)) )) (PreH9 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH10 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_l low high )),
  TT && emp 
|--
  “ (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l pts_l low high (point_mk ((point_x ((Znth high pts_l inhabitant)))) ((point_y ((Znth high pts_l inhabitant))))) (low - 1 ) low ) ”
  &&  “ (point_in_bound (point_mk ((point_x ((Znth high pts_l inhabitant)))) ((point_y ((Znth high pts_l inhabitant))))) ) ”
  &&  “ (((Znth high pts_l inhabitant).(y) ) = (point_y ((Znth high pts_l inhabitant)))) ”
  &&  “ (((Znth high pts_l inhabitant).(x) ) = (point_x ((Znth high pts_l inhabitant)))) ”
  &&  emp
).

Definition partition_polar_points_entail_wit_1_split_goal_1 :=
forall (pts_l: (@list Point)) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z)  `(Inhabited Point) (PreH1 : (0 <= low)) (PreH2 : (low <= high)) (PreH3 : (high < n)) (PreH4 : (0 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (((@Zlength Point) (pts_l)) = n)) (PreH7 : (points_in_bound pts_l )) (PreH8 : (point_in_bound (point_mk (gx) (gy)) )) (PreH9 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH10 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_l low high )),
  (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l pts_l low high (point_mk ((point_x ((Znth high pts_l inhabitant)))) ((point_y ((Znth high pts_l inhabitant))))) (low - 1 ) low )
.

Definition partition_polar_points_entail_wit_1_split_goal_2 :=
forall (pts_l: (@list Point)) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z)  `(Inhabited Point) (PreH1 : (0 <= low)) (PreH2 : (low <= high)) (PreH3 : (high < n)) (PreH4 : (0 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (((@Zlength Point) (pts_l)) = n)) (PreH7 : (points_in_bound pts_l )) (PreH8 : (point_in_bound (point_mk (gx) (gy)) )) (PreH9 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH10 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_l low high )),
  (point_in_bound (point_mk ((point_x ((Znth high pts_l inhabitant)))) ((point_y ((Znth high pts_l inhabitant))))) )
.

Definition partition_polar_points_entail_wit_1_split_goal_3 :=
forall (pts_l: (@list Point)) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z)  `(Inhabited Point) (PreH1 : (0 <= low)) (PreH2 : (low <= high)) (PreH3 : (high < n)) (PreH4 : (0 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (((@Zlength Point) (pts_l)) = n)) (PreH7 : (points_in_bound pts_l )) (PreH8 : (point_in_bound (point_mk (gx) (gy)) )) (PreH9 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH10 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_l low high )),
  (((Znth high pts_l inhabitant).(y) ) = (point_y ((Znth high pts_l inhabitant))))
.

Definition partition_polar_points_entail_wit_1_split_goal_4 :=
forall (pts_l: (@list Point)) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z)  `(Inhabited Point) (PreH1 : (0 <= low)) (PreH2 : (low <= high)) (PreH3 : (high < n)) (PreH4 : (0 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (((@Zlength Point) (pts_l)) = n)) (PreH7 : (points_in_bound pts_l )) (PreH8 : (point_in_bound (point_mk (gx) (gy)) )) (PreH9 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH10 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_l low high )),
  (((Znth high pts_l inhabitant).(x) ) = (point_x ((Znth high pts_l inhabitant))))
.

Definition partition_polar_points_entail_wit_2_1 :=
(
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z) (retval: Z)  `(Inhabited Point) (PreH1 : (((@Zlength Point) (pts_cur)) = n)) (PreH2 : ((i + 1 ) <> j)) (PreH3 : (retval <= 0)) (PreH4 : (retval = (point_cmp_polar ((point_mk (gx) (gy))) ((point_mk ((point_x ((Znth j pts_cur inhabitant)))) ((point_y ((Znth j pts_cur inhabitant)))))) ((point_mk (pivot_x) (pivot_y)))))) (PreH5 : (j < high)) (PreH6 : (((@Zlength Point) (pts_cur)) = n)) (PreH7 : (0 <= n)) (PreH8 : (n <= 50000)) (PreH9 : (0 <= low)) (PreH10 : (low <= high)) (PreH11 : (high < n)) (PreH12 : ((low - 1 ) <= i)) (PreH13 : (i < j)) (PreH14 : (j <= high)) (PreH15 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH16 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH17 : (points_in_bound pts_cur )) (PreH18 : (point_in_bound (point_mk (gx) (gy)) )) (PreH19 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH20 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH21 : (leftmost (point_mk (gx) (gy)) pts_cur )) (PreH22 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_cur low high )) (PreH23 : (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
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
  &&  “ (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_cur_2 low high ) ”
  &&  “ (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l pts_cur_2 low high (point_mk (pivot_x) (pivot_y)) (i + 1 ) (j + 1 ) ) ”
  &&  (PointArray.full pts n pts_cur_2 )
) \/
(
forall (pts_l: (@list Point)) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z) (retval: Z)  `(Inhabited Point) (PreH1 : (((@Zlength Point) (pts_cur)) = n)) (PreH2 : ((i + 1 ) <> j)) (PreH3 : (retval <= 0)) (PreH4 : (retval = (point_cmp_polar ((point_mk (gx) (gy))) ((point_mk ((point_x ((Znth j pts_cur inhabitant)))) ((point_y ((Znth j pts_cur inhabitant)))))) ((point_mk (pivot_x) (pivot_y)))))) (PreH5 : (j < high)) (PreH6 : (((@Zlength Point) (pts_cur)) = n)) (PreH7 : (0 <= n)) (PreH8 : (n <= 50000)) (PreH9 : (0 <= low)) (PreH10 : (low <= high)) (PreH11 : (high < n)) (PreH12 : ((low - 1 ) <= i)) (PreH13 : (i < j)) (PreH14 : (j <= high)) (PreH15 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH16 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH17 : (points_in_bound pts_cur )) (PreH18 : (point_in_bound (point_mk (gx) (gy)) )) (PreH19 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH20 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH21 : (leftmost (point_mk (gx) (gy)) pts_cur )) (PreH22 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_cur low high )) (PreH23 : (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
  TT && emp 
|--
  “ (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l (point_swap (pts_cur) ((i + 1 )) (j)) low high (point_mk (pivot_x) (pivot_y)) (i + 1 ) (j + 1 ) ) ”
  &&  “ (point_polar_cmp_safe_range (point_mk (gx) (gy)) (point_swap (pts_cur) ((i + 1 )) (j)) low high ) ”
  &&  “ (leftmost (point_mk (gx) (gy)) (point_swap (pts_cur) ((i + 1 )) (j)) ) ”
  &&  “ (points_in_bound (point_swap (pts_cur) ((i + 1 )) (j)) ) ”
  &&  “ (((Znth high (point_swap (pts_cur) ((i + 1 )) (j)) inhabitant).(y) ) = pivot_y) ”
  &&  “ (((Znth high (point_swap (pts_cur) ((i + 1 )) (j)) inhabitant).(x) ) = pivot_x) ”
  &&  “ (((@Zlength Point) ((point_swap (pts_cur) ((i + 1 )) (j)))) = n) ”
  &&  emp
).

Definition partition_polar_points_entail_wit_2_1_split_goal_1 :=
forall (pts_l: (@list Point)) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z) (retval: Z)  `(Inhabited Point) (PreH1 : (((@Zlength Point) (pts_cur)) = n)) (PreH2 : ((i + 1 ) <> j)) (PreH3 : (retval <= 0)) (PreH4 : (retval = (point_cmp_polar ((point_mk (gx) (gy))) ((point_mk ((point_x ((Znth j pts_cur inhabitant)))) ((point_y ((Znth j pts_cur inhabitant)))))) ((point_mk (pivot_x) (pivot_y)))))) (PreH5 : (j < high)) (PreH6 : (((@Zlength Point) (pts_cur)) = n)) (PreH7 : (0 <= n)) (PreH8 : (n <= 50000)) (PreH9 : (0 <= low)) (PreH10 : (low <= high)) (PreH11 : (high < n)) (PreH12 : ((low - 1 ) <= i)) (PreH13 : (i < j)) (PreH14 : (j <= high)) (PreH15 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH16 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH17 : (points_in_bound pts_cur )) (PreH18 : (point_in_bound (point_mk (gx) (gy)) )) (PreH19 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH20 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH21 : (leftmost (point_mk (gx) (gy)) pts_cur )) (PreH22 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_cur low high )) (PreH23 : (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
  (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l (point_swap (pts_cur) ((i + 1 )) (j)) low high (point_mk (pivot_x) (pivot_y)) (i + 1 ) (j + 1 ) )
.

Definition partition_polar_points_entail_wit_2_1_split_goal_2 :=
forall (pts_l: (@list Point)) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z) (retval: Z)  `(Inhabited Point) (PreH1 : (((@Zlength Point) (pts_cur)) = n)) (PreH2 : ((i + 1 ) <> j)) (PreH3 : (retval <= 0)) (PreH4 : (retval = (point_cmp_polar ((point_mk (gx) (gy))) ((point_mk ((point_x ((Znth j pts_cur inhabitant)))) ((point_y ((Znth j pts_cur inhabitant)))))) ((point_mk (pivot_x) (pivot_y)))))) (PreH5 : (j < high)) (PreH6 : (((@Zlength Point) (pts_cur)) = n)) (PreH7 : (0 <= n)) (PreH8 : (n <= 50000)) (PreH9 : (0 <= low)) (PreH10 : (low <= high)) (PreH11 : (high < n)) (PreH12 : ((low - 1 ) <= i)) (PreH13 : (i < j)) (PreH14 : (j <= high)) (PreH15 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH16 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH17 : (points_in_bound pts_cur )) (PreH18 : (point_in_bound (point_mk (gx) (gy)) )) (PreH19 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH20 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH21 : (leftmost (point_mk (gx) (gy)) pts_cur )) (PreH22 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_cur low high )) (PreH23 : (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
  (point_polar_cmp_safe_range (point_mk (gx) (gy)) (point_swap (pts_cur) ((i + 1 )) (j)) low high )
.

Definition partition_polar_points_entail_wit_2_1_split_goal_3 :=
forall (pts_l: (@list Point)) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z) (retval: Z)  `(Inhabited Point) (PreH1 : (((@Zlength Point) (pts_cur)) = n)) (PreH2 : ((i + 1 ) <> j)) (PreH3 : (retval <= 0)) (PreH4 : (retval = (point_cmp_polar ((point_mk (gx) (gy))) ((point_mk ((point_x ((Znth j pts_cur inhabitant)))) ((point_y ((Znth j pts_cur inhabitant)))))) ((point_mk (pivot_x) (pivot_y)))))) (PreH5 : (j < high)) (PreH6 : (((@Zlength Point) (pts_cur)) = n)) (PreH7 : (0 <= n)) (PreH8 : (n <= 50000)) (PreH9 : (0 <= low)) (PreH10 : (low <= high)) (PreH11 : (high < n)) (PreH12 : ((low - 1 ) <= i)) (PreH13 : (i < j)) (PreH14 : (j <= high)) (PreH15 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH16 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH17 : (points_in_bound pts_cur )) (PreH18 : (point_in_bound (point_mk (gx) (gy)) )) (PreH19 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH20 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH21 : (leftmost (point_mk (gx) (gy)) pts_cur )) (PreH22 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_cur low high )) (PreH23 : (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
  (leftmost (point_mk (gx) (gy)) (point_swap (pts_cur) ((i + 1 )) (j)) )
.

Definition partition_polar_points_entail_wit_2_1_split_goal_4 :=
forall (pts_l: (@list Point)) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z) (retval: Z)  `(Inhabited Point) (PreH1 : (((@Zlength Point) (pts_cur)) = n)) (PreH2 : ((i + 1 ) <> j)) (PreH3 : (retval <= 0)) (PreH4 : (retval = (point_cmp_polar ((point_mk (gx) (gy))) ((point_mk ((point_x ((Znth j pts_cur inhabitant)))) ((point_y ((Znth j pts_cur inhabitant)))))) ((point_mk (pivot_x) (pivot_y)))))) (PreH5 : (j < high)) (PreH6 : (((@Zlength Point) (pts_cur)) = n)) (PreH7 : (0 <= n)) (PreH8 : (n <= 50000)) (PreH9 : (0 <= low)) (PreH10 : (low <= high)) (PreH11 : (high < n)) (PreH12 : ((low - 1 ) <= i)) (PreH13 : (i < j)) (PreH14 : (j <= high)) (PreH15 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH16 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH17 : (points_in_bound pts_cur )) (PreH18 : (point_in_bound (point_mk (gx) (gy)) )) (PreH19 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH20 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH21 : (leftmost (point_mk (gx) (gy)) pts_cur )) (PreH22 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_cur low high )) (PreH23 : (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
  (points_in_bound (point_swap (pts_cur) ((i + 1 )) (j)) )
.

Definition partition_polar_points_entail_wit_2_1_split_goal_5 :=
forall (pts_l: (@list Point)) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z) (retval: Z)  `(Inhabited Point) (PreH1 : (((@Zlength Point) (pts_cur)) = n)) (PreH2 : ((i + 1 ) <> j)) (PreH3 : (retval <= 0)) (PreH4 : (retval = (point_cmp_polar ((point_mk (gx) (gy))) ((point_mk ((point_x ((Znth j pts_cur inhabitant)))) ((point_y ((Znth j pts_cur inhabitant)))))) ((point_mk (pivot_x) (pivot_y)))))) (PreH5 : (j < high)) (PreH6 : (((@Zlength Point) (pts_cur)) = n)) (PreH7 : (0 <= n)) (PreH8 : (n <= 50000)) (PreH9 : (0 <= low)) (PreH10 : (low <= high)) (PreH11 : (high < n)) (PreH12 : ((low - 1 ) <= i)) (PreH13 : (i < j)) (PreH14 : (j <= high)) (PreH15 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH16 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH17 : (points_in_bound pts_cur )) (PreH18 : (point_in_bound (point_mk (gx) (gy)) )) (PreH19 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH20 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH21 : (leftmost (point_mk (gx) (gy)) pts_cur )) (PreH22 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_cur low high )) (PreH23 : (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
  (((Znth high (point_swap (pts_cur) ((i + 1 )) (j)) inhabitant).(y) ) = pivot_y)
.

Definition partition_polar_points_entail_wit_2_1_split_goal_6 :=
forall (pts_l: (@list Point)) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z) (retval: Z)  `(Inhabited Point) (PreH1 : (((@Zlength Point) (pts_cur)) = n)) (PreH2 : ((i + 1 ) <> j)) (PreH3 : (retval <= 0)) (PreH4 : (retval = (point_cmp_polar ((point_mk (gx) (gy))) ((point_mk ((point_x ((Znth j pts_cur inhabitant)))) ((point_y ((Znth j pts_cur inhabitant)))))) ((point_mk (pivot_x) (pivot_y)))))) (PreH5 : (j < high)) (PreH6 : (((@Zlength Point) (pts_cur)) = n)) (PreH7 : (0 <= n)) (PreH8 : (n <= 50000)) (PreH9 : (0 <= low)) (PreH10 : (low <= high)) (PreH11 : (high < n)) (PreH12 : ((low - 1 ) <= i)) (PreH13 : (i < j)) (PreH14 : (j <= high)) (PreH15 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH16 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH17 : (points_in_bound pts_cur )) (PreH18 : (point_in_bound (point_mk (gx) (gy)) )) (PreH19 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH20 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH21 : (leftmost (point_mk (gx) (gy)) pts_cur )) (PreH22 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_cur low high )) (PreH23 : (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
  (((Znth high (point_swap (pts_cur) ((i + 1 )) (j)) inhabitant).(x) ) = pivot_x)
.

Definition partition_polar_points_entail_wit_2_1_split_goal_7 :=
forall (pts_l: (@list Point)) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z) (retval: Z)  `(Inhabited Point) (PreH1 : (((@Zlength Point) (pts_cur)) = n)) (PreH2 : ((i + 1 ) <> j)) (PreH3 : (retval <= 0)) (PreH4 : (retval = (point_cmp_polar ((point_mk (gx) (gy))) ((point_mk ((point_x ((Znth j pts_cur inhabitant)))) ((point_y ((Znth j pts_cur inhabitant)))))) ((point_mk (pivot_x) (pivot_y)))))) (PreH5 : (j < high)) (PreH6 : (((@Zlength Point) (pts_cur)) = n)) (PreH7 : (0 <= n)) (PreH8 : (n <= 50000)) (PreH9 : (0 <= low)) (PreH10 : (low <= high)) (PreH11 : (high < n)) (PreH12 : ((low - 1 ) <= i)) (PreH13 : (i < j)) (PreH14 : (j <= high)) (PreH15 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH16 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH17 : (points_in_bound pts_cur )) (PreH18 : (point_in_bound (point_mk (gx) (gy)) )) (PreH19 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH20 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH21 : (leftmost (point_mk (gx) (gy)) pts_cur )) (PreH22 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_cur low high )) (PreH23 : (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
  (((@Zlength Point) ((point_swap (pts_cur) ((i + 1 )) (j)))) = n)
.

Definition partition_polar_points_entail_wit_2_2 :=
(
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z) (retval: Z)  `(Inhabited Point) (PreH1 : ((i + 1 ) = j)) (PreH2 : (retval <= 0)) (PreH3 : (retval = (point_cmp_polar ((point_mk (gx) (gy))) ((point_mk ((point_x ((Znth j pts_cur inhabitant)))) ((point_y ((Znth j pts_cur inhabitant)))))) ((point_mk (pivot_x) (pivot_y)))))) (PreH4 : (j < high)) (PreH5 : (((@Zlength Point) (pts_cur)) = n)) (PreH6 : (0 <= n)) (PreH7 : (n <= 50000)) (PreH8 : (0 <= low)) (PreH9 : (low <= high)) (PreH10 : (high < n)) (PreH11 : ((low - 1 ) <= i)) (PreH12 : (i < j)) (PreH13 : (j <= high)) (PreH14 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH15 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH16 : (points_in_bound pts_cur )) (PreH17 : (point_in_bound (point_mk (gx) (gy)) )) (PreH18 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH19 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH20 : (leftmost (point_mk (gx) (gy)) pts_cur )) (PreH21 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_cur low high )) (PreH22 : (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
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
  &&  “ (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_cur_2 low high ) ”
  &&  “ (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l pts_cur_2 low high (point_mk (pivot_x) (pivot_y)) (i + 1 ) (j + 1 ) ) ”
  &&  (PointArray.full pts n pts_cur_2 )
) \/
(
forall (pts_l: (@list Point)) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z) (retval: Z)  `(Inhabited Point) (PreH1 : ((i + 1 ) = j)) (PreH2 : (retval <= 0)) (PreH3 : (retval = (point_cmp_polar ((point_mk (gx) (gy))) ((point_mk ((point_x ((Znth j pts_cur inhabitant)))) ((point_y ((Znth j pts_cur inhabitant)))))) ((point_mk (pivot_x) (pivot_y)))))) (PreH4 : (j < high)) (PreH5 : (((@Zlength Point) (pts_cur)) = n)) (PreH6 : (0 <= n)) (PreH7 : (n <= 50000)) (PreH8 : (0 <= low)) (PreH9 : (low <= high)) (PreH10 : (high < n)) (PreH11 : ((low - 1 ) <= i)) (PreH12 : (i < j)) (PreH13 : (j <= high)) (PreH14 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH15 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH16 : (points_in_bound pts_cur )) (PreH17 : (point_in_bound (point_mk (gx) (gy)) )) (PreH18 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH19 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH20 : (leftmost (point_mk (gx) (gy)) pts_cur )) (PreH21 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_cur low high )) (PreH22 : (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
  TT && emp 
|--
  “ (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) (i + 1 ) ((i + 1 ) + 1 ) ) ”
  &&  emp
).

Definition partition_polar_points_entail_wit_2_2_split_goal_1 :=
forall (pts_l: (@list Point)) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z) (retval: Z)  `(Inhabited Point) (PreH1 : ((i + 1 ) = j)) (PreH2 : (retval <= 0)) (PreH3 : (retval = (point_cmp_polar ((point_mk (gx) (gy))) ((point_mk ((point_x ((Znth j pts_cur inhabitant)))) ((point_y ((Znth j pts_cur inhabitant)))))) ((point_mk (pivot_x) (pivot_y)))))) (PreH4 : (j < high)) (PreH5 : (((@Zlength Point) (pts_cur)) = n)) (PreH6 : (0 <= n)) (PreH7 : (n <= 50000)) (PreH8 : (0 <= low)) (PreH9 : (low <= high)) (PreH10 : (high < n)) (PreH11 : ((low - 1 ) <= i)) (PreH12 : (i < j)) (PreH13 : (j <= high)) (PreH14 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH15 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH16 : (points_in_bound pts_cur )) (PreH17 : (point_in_bound (point_mk (gx) (gy)) )) (PreH18 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH19 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH20 : (leftmost (point_mk (gx) (gy)) pts_cur )) (PreH21 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_cur low high )) (PreH22 : (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
  (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) (i + 1 ) ((i + 1 ) + 1 ) )
.

Definition partition_polar_points_entail_wit_2_3 :=
(
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z) (retval: Z)  `(Inhabited Point) (PreH1 : (retval > 0)) (PreH2 : (retval = (point_cmp_polar ((point_mk (gx) (gy))) ((point_mk ((point_x ((Znth j pts_cur inhabitant)))) ((point_y ((Znth j pts_cur inhabitant)))))) ((point_mk (pivot_x) (pivot_y)))))) (PreH3 : (j < high)) (PreH4 : (((@Zlength Point) (pts_cur)) = n)) (PreH5 : (0 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (0 <= low)) (PreH8 : (low <= high)) (PreH9 : (high < n)) (PreH10 : ((low - 1 ) <= i)) (PreH11 : (i < j)) (PreH12 : (j <= high)) (PreH13 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH14 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH15 : (points_in_bound pts_cur )) (PreH16 : (point_in_bound (point_mk (gx) (gy)) )) (PreH17 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH18 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH19 : (leftmost (point_mk (gx) (gy)) pts_cur )) (PreH20 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_cur low high )) (PreH21 : (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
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
  &&  “ (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_cur_2 low high ) ”
  &&  “ (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l pts_cur_2 low high (point_mk (pivot_x) (pivot_y)) i (j + 1 ) ) ”
  &&  (PointArray.full pts n pts_cur_2 )
) \/
(
forall (pts_l: (@list Point)) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z) (retval: Z)  `(Inhabited Point) (PreH1 : (retval > 0)) (PreH2 : (retval = (point_cmp_polar ((point_mk (gx) (gy))) ((point_mk ((point_x ((Znth j pts_cur inhabitant)))) ((point_y ((Znth j pts_cur inhabitant)))))) ((point_mk (pivot_x) (pivot_y)))))) (PreH3 : (j < high)) (PreH4 : (((@Zlength Point) (pts_cur)) = n)) (PreH5 : (0 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (0 <= low)) (PreH8 : (low <= high)) (PreH9 : (high < n)) (PreH10 : ((low - 1 ) <= i)) (PreH11 : (i < j)) (PreH12 : (j <= high)) (PreH13 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH14 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH15 : (points_in_bound pts_cur )) (PreH16 : (point_in_bound (point_mk (gx) (gy)) )) (PreH17 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH18 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH19 : (leftmost (point_mk (gx) (gy)) pts_cur )) (PreH20 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_cur low high )) (PreH21 : (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
  TT && emp 
|--
  “ (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i (j + 1 ) ) ”
  &&  emp
).

Definition partition_polar_points_entail_wit_2_3_split_goal_1 :=
forall (pts_l: (@list Point)) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z) (retval: Z)  `(Inhabited Point) (PreH1 : (retval > 0)) (PreH2 : (retval = (point_cmp_polar ((point_mk (gx) (gy))) ((point_mk ((point_x ((Znth j pts_cur inhabitant)))) ((point_y ((Znth j pts_cur inhabitant)))))) ((point_mk (pivot_x) (pivot_y)))))) (PreH3 : (j < high)) (PreH4 : (((@Zlength Point) (pts_cur)) = n)) (PreH5 : (0 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (0 <= low)) (PreH8 : (low <= high)) (PreH9 : (high < n)) (PreH10 : ((low - 1 ) <= i)) (PreH11 : (i < j)) (PreH12 : (j <= high)) (PreH13 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH14 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH15 : (points_in_bound pts_cur )) (PreH16 : (point_in_bound (point_mk (gx) (gy)) )) (PreH17 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH18 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH19 : (leftmost (point_mk (gx) (gy)) pts_cur )) (PreH20 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_cur low high )) (PreH21 : (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
  (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i (j + 1 ) )
.

Definition partition_polar_points_return_wit_1 :=
(
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z)  `(Inhabited Point) (PreH1 : (((@Zlength Point) (pts_cur)) = n)) (PreH2 : ((i + 1 ) <> high)) (PreH3 : (j >= high)) (PreH4 : (((@Zlength Point) (pts_cur)) = n)) (PreH5 : (0 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (0 <= low)) (PreH8 : (low <= high)) (PreH9 : (high < n)) (PreH10 : ((low - 1 ) <= i)) (PreH11 : (i < j)) (PreH12 : (j <= high)) (PreH13 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH14 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH15 : (points_in_bound pts_cur )) (PreH16 : (point_in_bound (point_mk (gx) (gy)) )) (PreH17 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH18 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH19 : (leftmost (point_mk (gx) (gy)) pts_cur )) (PreH20 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_cur low high )) (PreH21 : (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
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
  &&  “ (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_out low high ) ”
  &&  “ (point_polar_partitioned_at (point_mk (gx) (gy)) pts_out low high (i + 1 ) ) ”
  &&  (PointArray.full pts n pts_out )
) \/
(
forall (pts_l: (@list Point)) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z)  `(Inhabited Point) (PreH1 : (((@Zlength Point) (pts_cur)) = n)) (PreH2 : ((i + 1 ) <> high)) (PreH3 : (j >= high)) (PreH4 : (((@Zlength Point) (pts_cur)) = n)) (PreH5 : (0 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (0 <= low)) (PreH8 : (low <= high)) (PreH9 : (high < n)) (PreH10 : ((low - 1 ) <= i)) (PreH11 : (i < j)) (PreH12 : (j <= high)) (PreH13 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH14 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH15 : (points_in_bound pts_cur )) (PreH16 : (point_in_bound (point_mk (gx) (gy)) )) (PreH17 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH18 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH19 : (leftmost (point_mk (gx) (gy)) pts_cur )) (PreH20 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_cur low high )) (PreH21 : (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
  TT && emp 
|--
  “ (point_polar_partitioned_at (point_mk (gx) (gy)) (point_swap (pts_cur) ((i + 1 )) (high)) low high (i + 1 ) ) ”
  &&  “ (point_polar_cmp_safe_range (point_mk (gx) (gy)) (point_swap (pts_cur) ((i + 1 )) (high)) low high ) ”
  &&  “ (point_same_outside_range pts_l (point_swap (pts_cur) ((i + 1 )) (high)) low high ) ”
  &&  “ (point_permutation pts_l (point_swap (pts_cur) ((i + 1 )) (high)) ) ”
  &&  “ (leftmost (point_mk (gx) (gy)) (point_swap (pts_cur) ((i + 1 )) (high)) ) ”
  &&  “ (points_in_bound (point_swap (pts_cur) ((i + 1 )) (high)) ) ”
  &&  “ (((@Zlength Point) ((point_swap (pts_cur) ((i + 1 )) (high)))) = n) ”
  &&  emp
).

Definition partition_polar_points_return_wit_1_split_goal_1 :=
forall (pts_l: (@list Point)) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z)  `(Inhabited Point) (PreH1 : (((@Zlength Point) (pts_cur)) = n)) (PreH2 : ((i + 1 ) <> high)) (PreH3 : (j >= high)) (PreH4 : (((@Zlength Point) (pts_cur)) = n)) (PreH5 : (0 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (0 <= low)) (PreH8 : (low <= high)) (PreH9 : (high < n)) (PreH10 : ((low - 1 ) <= i)) (PreH11 : (i < j)) (PreH12 : (j <= high)) (PreH13 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH14 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH15 : (points_in_bound pts_cur )) (PreH16 : (point_in_bound (point_mk (gx) (gy)) )) (PreH17 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH18 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH19 : (leftmost (point_mk (gx) (gy)) pts_cur )) (PreH20 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_cur low high )) (PreH21 : (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
  (point_polar_partitioned_at (point_mk (gx) (gy)) (point_swap (pts_cur) ((i + 1 )) (high)) low high (i + 1 ) )
.

Definition partition_polar_points_return_wit_1_split_goal_2 :=
forall (pts_l: (@list Point)) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z)  `(Inhabited Point) (PreH1 : (((@Zlength Point) (pts_cur)) = n)) (PreH2 : ((i + 1 ) <> high)) (PreH3 : (j >= high)) (PreH4 : (((@Zlength Point) (pts_cur)) = n)) (PreH5 : (0 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (0 <= low)) (PreH8 : (low <= high)) (PreH9 : (high < n)) (PreH10 : ((low - 1 ) <= i)) (PreH11 : (i < j)) (PreH12 : (j <= high)) (PreH13 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH14 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH15 : (points_in_bound pts_cur )) (PreH16 : (point_in_bound (point_mk (gx) (gy)) )) (PreH17 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH18 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH19 : (leftmost (point_mk (gx) (gy)) pts_cur )) (PreH20 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_cur low high )) (PreH21 : (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
  (point_polar_cmp_safe_range (point_mk (gx) (gy)) (point_swap (pts_cur) ((i + 1 )) (high)) low high )
.

Definition partition_polar_points_return_wit_1_split_goal_3 :=
forall (pts_l: (@list Point)) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z)  `(Inhabited Point) (PreH1 : (((@Zlength Point) (pts_cur)) = n)) (PreH2 : ((i + 1 ) <> high)) (PreH3 : (j >= high)) (PreH4 : (((@Zlength Point) (pts_cur)) = n)) (PreH5 : (0 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (0 <= low)) (PreH8 : (low <= high)) (PreH9 : (high < n)) (PreH10 : ((low - 1 ) <= i)) (PreH11 : (i < j)) (PreH12 : (j <= high)) (PreH13 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH14 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH15 : (points_in_bound pts_cur )) (PreH16 : (point_in_bound (point_mk (gx) (gy)) )) (PreH17 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH18 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH19 : (leftmost (point_mk (gx) (gy)) pts_cur )) (PreH20 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_cur low high )) (PreH21 : (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
  (point_same_outside_range pts_l (point_swap (pts_cur) ((i + 1 )) (high)) low high )
.

Definition partition_polar_points_return_wit_1_split_goal_4 :=
forall (pts_l: (@list Point)) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z)  `(Inhabited Point) (PreH1 : (((@Zlength Point) (pts_cur)) = n)) (PreH2 : ((i + 1 ) <> high)) (PreH3 : (j >= high)) (PreH4 : (((@Zlength Point) (pts_cur)) = n)) (PreH5 : (0 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (0 <= low)) (PreH8 : (low <= high)) (PreH9 : (high < n)) (PreH10 : ((low - 1 ) <= i)) (PreH11 : (i < j)) (PreH12 : (j <= high)) (PreH13 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH14 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH15 : (points_in_bound pts_cur )) (PreH16 : (point_in_bound (point_mk (gx) (gy)) )) (PreH17 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH18 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH19 : (leftmost (point_mk (gx) (gy)) pts_cur )) (PreH20 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_cur low high )) (PreH21 : (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
  (point_permutation pts_l (point_swap (pts_cur) ((i + 1 )) (high)) )
.

Definition partition_polar_points_return_wit_1_split_goal_5 :=
forall (pts_l: (@list Point)) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z)  `(Inhabited Point) (PreH1 : (((@Zlength Point) (pts_cur)) = n)) (PreH2 : ((i + 1 ) <> high)) (PreH3 : (j >= high)) (PreH4 : (((@Zlength Point) (pts_cur)) = n)) (PreH5 : (0 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (0 <= low)) (PreH8 : (low <= high)) (PreH9 : (high < n)) (PreH10 : ((low - 1 ) <= i)) (PreH11 : (i < j)) (PreH12 : (j <= high)) (PreH13 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH14 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH15 : (points_in_bound pts_cur )) (PreH16 : (point_in_bound (point_mk (gx) (gy)) )) (PreH17 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH18 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH19 : (leftmost (point_mk (gx) (gy)) pts_cur )) (PreH20 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_cur low high )) (PreH21 : (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
  (leftmost (point_mk (gx) (gy)) (point_swap (pts_cur) ((i + 1 )) (high)) )
.

Definition partition_polar_points_return_wit_1_split_goal_6 :=
forall (pts_l: (@list Point)) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z)  `(Inhabited Point) (PreH1 : (((@Zlength Point) (pts_cur)) = n)) (PreH2 : ((i + 1 ) <> high)) (PreH3 : (j >= high)) (PreH4 : (((@Zlength Point) (pts_cur)) = n)) (PreH5 : (0 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (0 <= low)) (PreH8 : (low <= high)) (PreH9 : (high < n)) (PreH10 : ((low - 1 ) <= i)) (PreH11 : (i < j)) (PreH12 : (j <= high)) (PreH13 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH14 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH15 : (points_in_bound pts_cur )) (PreH16 : (point_in_bound (point_mk (gx) (gy)) )) (PreH17 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH18 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH19 : (leftmost (point_mk (gx) (gy)) pts_cur )) (PreH20 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_cur low high )) (PreH21 : (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
  (points_in_bound (point_swap (pts_cur) ((i + 1 )) (high)) )
.

Definition partition_polar_points_return_wit_1_split_goal_7 :=
forall (pts_l: (@list Point)) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z)  `(Inhabited Point) (PreH1 : (((@Zlength Point) (pts_cur)) = n)) (PreH2 : ((i + 1 ) <> high)) (PreH3 : (j >= high)) (PreH4 : (((@Zlength Point) (pts_cur)) = n)) (PreH5 : (0 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (0 <= low)) (PreH8 : (low <= high)) (PreH9 : (high < n)) (PreH10 : ((low - 1 ) <= i)) (PreH11 : (i < j)) (PreH12 : (j <= high)) (PreH13 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH14 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH15 : (points_in_bound pts_cur )) (PreH16 : (point_in_bound (point_mk (gx) (gy)) )) (PreH17 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH18 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH19 : (leftmost (point_mk (gx) (gy)) pts_cur )) (PreH20 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_cur low high )) (PreH21 : (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
  (((@Zlength Point) ((point_swap (pts_cur) ((i + 1 )) (high)))) = n)
.

Definition partition_polar_points_return_wit_2 :=
(
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z)  `(Inhabited Point) (PreH1 : ((i + 1 ) = high)) (PreH2 : (j >= high)) (PreH3 : (((@Zlength Point) (pts_cur)) = n)) (PreH4 : (0 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (0 <= low)) (PreH7 : (low <= high)) (PreH8 : (high < n)) (PreH9 : ((low - 1 ) <= i)) (PreH10 : (i < j)) (PreH11 : (j <= high)) (PreH12 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH13 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH14 : (points_in_bound pts_cur )) (PreH15 : (point_in_bound (point_mk (gx) (gy)) )) (PreH16 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH17 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH18 : (leftmost (point_mk (gx) (gy)) pts_cur )) (PreH19 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_cur low high )) (PreH20 : (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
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
  &&  “ (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_out low high ) ”
  &&  “ (point_polar_partitioned_at (point_mk (gx) (gy)) pts_out low high (i + 1 ) ) ”
  &&  (PointArray.full pts n pts_out )
) \/
(
forall (pts_l: (@list Point)) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z)  `(Inhabited Point) (PreH1 : ((i + 1 ) = high)) (PreH2 : (j >= high)) (PreH3 : (((@Zlength Point) (pts_cur)) = n)) (PreH4 : (0 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (0 <= low)) (PreH7 : (low <= high)) (PreH8 : (high < n)) (PreH9 : ((low - 1 ) <= i)) (PreH10 : (i < j)) (PreH11 : (j <= high)) (PreH12 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH13 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH14 : (points_in_bound pts_cur )) (PreH15 : (point_in_bound (point_mk (gx) (gy)) )) (PreH16 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH17 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH18 : (leftmost (point_mk (gx) (gy)) pts_cur )) (PreH19 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_cur low high )) (PreH20 : (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
  TT && emp 
|--
  “ (point_polar_partitioned_at (point_mk (gx) (gy)) pts_cur low (i + 1 ) (i + 1 ) ) ”
  &&  “ (point_same_outside_range pts_l pts_cur low (i + 1 ) ) ”
  &&  “ (point_permutation pts_l pts_cur ) ”
  &&  emp
).

Definition partition_polar_points_return_wit_2_split_goal_1 :=
forall (pts_l: (@list Point)) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z)  `(Inhabited Point) (PreH1 : ((i + 1 ) = high)) (PreH2 : (j >= high)) (PreH3 : (((@Zlength Point) (pts_cur)) = n)) (PreH4 : (0 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (0 <= low)) (PreH7 : (low <= high)) (PreH8 : (high < n)) (PreH9 : ((low - 1 ) <= i)) (PreH10 : (i < j)) (PreH11 : (j <= high)) (PreH12 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH13 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH14 : (points_in_bound pts_cur )) (PreH15 : (point_in_bound (point_mk (gx) (gy)) )) (PreH16 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH17 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH18 : (leftmost (point_mk (gx) (gy)) pts_cur )) (PreH19 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_cur low high )) (PreH20 : (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
  (point_polar_partitioned_at (point_mk (gx) (gy)) pts_cur low (i + 1 ) (i + 1 ) )
.

Definition partition_polar_points_return_wit_2_split_goal_2 :=
forall (pts_l: (@list Point)) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z)  `(Inhabited Point) (PreH1 : ((i + 1 ) = high)) (PreH2 : (j >= high)) (PreH3 : (((@Zlength Point) (pts_cur)) = n)) (PreH4 : (0 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (0 <= low)) (PreH7 : (low <= high)) (PreH8 : (high < n)) (PreH9 : ((low - 1 ) <= i)) (PreH10 : (i < j)) (PreH11 : (j <= high)) (PreH12 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH13 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH14 : (points_in_bound pts_cur )) (PreH15 : (point_in_bound (point_mk (gx) (gy)) )) (PreH16 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH17 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH18 : (leftmost (point_mk (gx) (gy)) pts_cur )) (PreH19 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_cur low high )) (PreH20 : (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
  (point_same_outside_range pts_l pts_cur low (i + 1 ) )
.

Definition partition_polar_points_return_wit_2_split_goal_3 :=
forall (pts_l: (@list Point)) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z)  `(Inhabited Point) (PreH1 : ((i + 1 ) = high)) (PreH2 : (j >= high)) (PreH3 : (((@Zlength Point) (pts_cur)) = n)) (PreH4 : (0 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (0 <= low)) (PreH7 : (low <= high)) (PreH8 : (high < n)) (PreH9 : ((low - 1 ) <= i)) (PreH10 : (i < j)) (PreH11 : (j <= high)) (PreH12 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH13 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH14 : (points_in_bound pts_cur )) (PreH15 : (point_in_bound (point_mk (gx) (gy)) )) (PreH16 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH17 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH18 : (leftmost (point_mk (gx) (gy)) pts_cur )) (PreH19 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_cur low high )) (PreH20 : (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
  (point_permutation pts_l pts_cur )
.

Definition partition_polar_points_partial_solve_wit_1 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z)  `(Inhabited Point) (PreH1 : (0 <= low)) (PreH2 : (low <= high)) (PreH3 : (high < n)) (PreH4 : (0 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (((@Zlength Point) (pts_l)) = n)) (PreH7 : (points_in_bound pts_l )) (PreH8 : (point_in_bound (point_mk (gx) (gy)) )) (PreH9 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH10 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_l low high )),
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
  &&  “ (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_l low high ) ”
  &&  ((&(((pts + (high * sizeof( "Point" ))))  # "Point" ->ₛ "x")) # Int  |-> (point_x ((Znth high pts_l inhabitant))))
  **  (PointArray.missing_i pts high 0 n pts_l )
  **  ((&(((pts + (high * sizeof( "Point" ))))  # "Point" ->ₛ "y")) # Int  |-> (point_y ((Znth high pts_l inhabitant))))
.

Definition partition_polar_points_partial_solve_wit_2 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z)  `(Inhabited Point) (PreH1 : (0 <= low)) (PreH2 : (low <= high)) (PreH3 : (high < n)) (PreH4 : (0 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (((@Zlength Point) (pts_l)) = n)) (PreH7 : (points_in_bound pts_l )) (PreH8 : (point_in_bound (point_mk (gx) (gy)) )) (PreH9 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH10 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_l low high )),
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
  &&  “ (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_l low high ) ”
  &&  ((&(((pts + (high * sizeof( "Point" ))))  # "Point" ->ₛ "y")) # Int  |-> (point_y ((Znth high pts_l inhabitant))))
  **  (PointArray.missing_i pts high 0 n pts_l )
  **  ((&(((pts + (high * sizeof( "Point" ))))  # "Point" ->ₛ "x")) # Int  |-> (point_x ((Znth high pts_l inhabitant))))
.

Definition partition_polar_points_partial_solve_wit_3 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z)  `(Inhabited Point) (PreH1 : (j < high)) (PreH2 : (((@Zlength Point) (pts_cur)) = n)) (PreH3 : (0 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (0 <= low)) (PreH6 : (low <= high)) (PreH7 : (high < n)) (PreH8 : ((low - 1 ) <= i)) (PreH9 : (i < j)) (PreH10 : (j <= high)) (PreH11 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH12 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH13 : (points_in_bound pts_cur )) (PreH14 : (point_in_bound (point_mk (gx) (gy)) )) (PreH15 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH16 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH17 : (leftmost (point_mk (gx) (gy)) pts_cur )) (PreH18 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_cur low high )) (PreH19 : (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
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
  &&  “ (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_cur low high ) ”
  &&  “ (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j ) ”
  &&  ((&(((pts + (j * sizeof( "Point" ))))  # "Point" ->ₛ "x")) # Int  |-> (point_x ((Znth j pts_cur inhabitant))))
  **  (PointArray.missing_i pts j 0 n pts_cur )
  **  ((&(((pts + (j * sizeof( "Point" ))))  # "Point" ->ₛ "y")) # Int  |-> (point_y ((Znth j pts_cur inhabitant))))
.

Definition partition_polar_points_partial_solve_wit_4 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z)  `(Inhabited Point) (PreH1 : (j < high)) (PreH2 : (((@Zlength Point) (pts_cur)) = n)) (PreH3 : (0 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (0 <= low)) (PreH6 : (low <= high)) (PreH7 : (high < n)) (PreH8 : ((low - 1 ) <= i)) (PreH9 : (i < j)) (PreH10 : (j <= high)) (PreH11 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH12 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH13 : (points_in_bound pts_cur )) (PreH14 : (point_in_bound (point_mk (gx) (gy)) )) (PreH15 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH16 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH17 : (leftmost (point_mk (gx) (gy)) pts_cur )) (PreH18 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_cur low high )) (PreH19 : (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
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
  &&  “ (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_cur low high ) ”
  &&  “ (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j ) ”
  &&  ((&(((pts + (j * sizeof( "Point" ))))  # "Point" ->ₛ "y")) # Int  |-> (point_y ((Znth j pts_cur inhabitant))))
  **  (PointArray.missing_i pts j 0 n pts_cur )
  **  ((&(((pts + (j * sizeof( "Point" ))))  # "Point" ->ₛ "x")) # Int  |-> (point_x ((Znth j pts_cur inhabitant))))
.

Definition partition_polar_points_partial_solve_wit_5_pure :=
(
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z)  `(Inhabited Point) (PreH1 : (j < high)) (PreH2 : (((@Zlength Point) (pts_cur)) = n)) (PreH3 : (0 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (0 <= low)) (PreH6 : (low <= high)) (PreH7 : (high < n)) (PreH8 : ((low - 1 ) <= i)) (PreH9 : (i < j)) (PreH10 : (j <= high)) (PreH11 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH12 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH13 : (points_in_bound pts_cur )) (PreH14 : (point_in_bound (point_mk (gx) (gy)) )) (PreH15 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH16 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH17 : (leftmost (point_mk (gx) (gy)) pts_cur )) (PreH18 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_cur low high )) (PreH19 : (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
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
  “ (point_polar_cmp_safe_pair (point_mk (gx) (gy)) (point_mk ((point_x ((Znth j pts_cur inhabitant)))) ((point_y ((Znth j pts_cur inhabitant))))) (point_mk (pivot_x) (pivot_y)) ) ”
  &&  “ (point_in_bound (point_mk ((point_x ((Znth j pts_cur inhabitant)))) ((point_y ((Znth j pts_cur inhabitant))))) ) ”
) \/
(
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z)  `(Inhabited Point) (PreH1 : (pivot_y <= INT_MAX)) (PreH2 : (pivot_x <= INT_MAX)) (PreH3 : (j <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : (gy <= INT_MAX)) (PreH6 : (gx <= INT_MAX)) (PreH7 : (high <= INT_MAX)) (PreH8 : (low <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : ((point_x ((Znth j pts_cur inhabitant))) <= INT_MAX)) (PreH11 : ((point_y ((Znth j pts_cur inhabitant))) <= INT_MAX)) (PreH12 : (pivot_y >= INT_MIN)) (PreH13 : (pivot_x >= INT_MIN)) (PreH14 : (j >= INT_MIN)) (PreH15 : (i >= INT_MIN)) (PreH16 : (gy >= INT_MIN)) (PreH17 : (gx >= INT_MIN)) (PreH18 : (high >= INT_MIN)) (PreH19 : (low >= INT_MIN)) (PreH20 : (n >= INT_MIN)) (PreH21 : ((point_x ((Znth j pts_cur inhabitant))) >= INT_MIN)) (PreH22 : ((point_y ((Znth j pts_cur inhabitant))) >= INT_MIN)) (PreH23 : (j < high)) (PreH24 : (((@Zlength Point) (pts_cur)) = n)) (PreH25 : (0 <= n)) (PreH26 : (n <= 50000)) (PreH27 : (0 <= low)) (PreH28 : (low <= high)) (PreH29 : (high < n)) (PreH30 : ((low - 1 ) <= i)) (PreH31 : (i < j)) (PreH32 : (j <= high)) (PreH33 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH34 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH35 : (points_in_bound pts_cur )) (PreH36 : (point_in_bound (point_mk (gx) (gy)) )) (PreH37 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH38 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH39 : (leftmost (point_mk (gx) (gy)) pts_cur )) (PreH40 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_cur low high )) (PreH41 : (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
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
  &&  “ (point_polar_cmp_safe_pair (point_mk (gx) (gy)) (point_mk ((point_x ((Znth j pts_cur inhabitant)))) ((point_y ((Znth j pts_cur inhabitant))))) (point_mk (pivot_x) (pivot_y)) ) ”
).

Definition partition_polar_points_partial_solve_wit_5_pure_split_goal_1 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z)  `(Inhabited Point) (PreH1 : (pivot_y <= INT_MAX)) (PreH2 : (pivot_x <= INT_MAX)) (PreH3 : (j <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : (gy <= INT_MAX)) (PreH6 : (gx <= INT_MAX)) (PreH7 : (high <= INT_MAX)) (PreH8 : (low <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : ((point_x ((Znth j pts_cur inhabitant))) <= INT_MAX)) (PreH11 : ((point_y ((Znth j pts_cur inhabitant))) <= INT_MAX)) (PreH12 : (pivot_y >= INT_MIN)) (PreH13 : (pivot_x >= INT_MIN)) (PreH14 : (j >= INT_MIN)) (PreH15 : (i >= INT_MIN)) (PreH16 : (gy >= INT_MIN)) (PreH17 : (gx >= INT_MIN)) (PreH18 : (high >= INT_MIN)) (PreH19 : (low >= INT_MIN)) (PreH20 : (n >= INT_MIN)) (PreH21 : ((point_x ((Znth j pts_cur inhabitant))) >= INT_MIN)) (PreH22 : ((point_y ((Znth j pts_cur inhabitant))) >= INT_MIN)) (PreH23 : (j < high)) (PreH24 : (((@Zlength Point) (pts_cur)) = n)) (PreH25 : (0 <= n)) (PreH26 : (n <= 50000)) (PreH27 : (0 <= low)) (PreH28 : (low <= high)) (PreH29 : (high < n)) (PreH30 : ((low - 1 ) <= i)) (PreH31 : (i < j)) (PreH32 : (j <= high)) (PreH33 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH34 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH35 : (points_in_bound pts_cur )) (PreH36 : (point_in_bound (point_mk (gx) (gy)) )) (PreH37 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH38 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH39 : (leftmost (point_mk (gx) (gy)) pts_cur )) (PreH40 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_cur low high )) (PreH41 : (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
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

Definition partition_polar_points_partial_solve_wit_5_pure_split_goal_2 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z)  `(Inhabited Point) (PreH1 : (pivot_y <= INT_MAX)) (PreH2 : (pivot_x <= INT_MAX)) (PreH3 : (j <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : (gy <= INT_MAX)) (PreH6 : (gx <= INT_MAX)) (PreH7 : (high <= INT_MAX)) (PreH8 : (low <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : ((point_x ((Znth j pts_cur inhabitant))) <= INT_MAX)) (PreH11 : ((point_y ((Znth j pts_cur inhabitant))) <= INT_MAX)) (PreH12 : (pivot_y >= INT_MIN)) (PreH13 : (pivot_x >= INT_MIN)) (PreH14 : (j >= INT_MIN)) (PreH15 : (i >= INT_MIN)) (PreH16 : (gy >= INT_MIN)) (PreH17 : (gx >= INT_MIN)) (PreH18 : (high >= INT_MIN)) (PreH19 : (low >= INT_MIN)) (PreH20 : (n >= INT_MIN)) (PreH21 : ((point_x ((Znth j pts_cur inhabitant))) >= INT_MIN)) (PreH22 : ((point_y ((Znth j pts_cur inhabitant))) >= INT_MIN)) (PreH23 : (j < high)) (PreH24 : (((@Zlength Point) (pts_cur)) = n)) (PreH25 : (0 <= n)) (PreH26 : (n <= 50000)) (PreH27 : (0 <= low)) (PreH28 : (low <= high)) (PreH29 : (high < n)) (PreH30 : ((low - 1 ) <= i)) (PreH31 : (i < j)) (PreH32 : (j <= high)) (PreH33 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH34 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH35 : (points_in_bound pts_cur )) (PreH36 : (point_in_bound (point_mk (gx) (gy)) )) (PreH37 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH38 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH39 : (leftmost (point_mk (gx) (gy)) pts_cur )) (PreH40 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_cur low high )) (PreH41 : (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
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
  “ (point_polar_cmp_safe_pair (point_mk (gx) (gy)) (point_mk ((point_x ((Znth j pts_cur inhabitant)))) ((point_y ((Znth j pts_cur inhabitant))))) (point_mk (pivot_x) (pivot_y)) ) ”
.

Definition partition_polar_points_partial_solve_wit_5_aux :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z)  `(Inhabited Point) (PreH1 : (j < high)) (PreH2 : (((@Zlength Point) (pts_cur)) = n)) (PreH3 : (0 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (0 <= low)) (PreH6 : (low <= high)) (PreH7 : (high < n)) (PreH8 : ((low - 1 ) <= i)) (PreH9 : (i < j)) (PreH10 : (j <= high)) (PreH11 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH12 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH13 : (points_in_bound pts_cur )) (PreH14 : (point_in_bound (point_mk (gx) (gy)) )) (PreH15 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH16 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH17 : (leftmost (point_mk (gx) (gy)) pts_cur )) (PreH18 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_cur low high )) (PreH19 : (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
  (PointArray.full pts n pts_cur )
|--
  “ (point_in_bound (point_mk (gx) (gy)) ) ”
  &&  “ (point_in_bound (point_mk ((point_x ((Znth j pts_cur inhabitant)))) ((point_y ((Znth j pts_cur inhabitant))))) ) ”
  &&  “ (point_in_bound (point_mk (pivot_x) (pivot_y)) ) ”
  &&  “ (point_polar_cmp_safe_pair (point_mk (gx) (gy)) (point_mk ((point_x ((Znth j pts_cur inhabitant)))) ((point_y ((Znth j pts_cur inhabitant))))) (point_mk (pivot_x) (pivot_y)) ) ”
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
  &&  “ (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_cur low high ) ”
  &&  “ (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j ) ”
  &&  (PointArray.full pts n pts_cur )
.

Definition partition_polar_points_partial_solve_wit_5 := partition_polar_points_partial_solve_wit_5_pure -> partition_polar_points_partial_solve_wit_5_aux.

Definition partition_polar_points_partial_solve_wit_6 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z) (retval: Z)  `(Inhabited Point) (PreH1 : ((i + 1 ) <> j)) (PreH2 : (retval <= 0)) (PreH3 : (retval = (point_cmp_polar ((point_mk (gx) (gy))) ((point_mk ((point_x ((Znth j pts_cur inhabitant)))) ((point_y ((Znth j pts_cur inhabitant)))))) ((point_mk (pivot_x) (pivot_y)))))) (PreH4 : (j < high)) (PreH5 : (((@Zlength Point) (pts_cur)) = n)) (PreH6 : (0 <= n)) (PreH7 : (n <= 50000)) (PreH8 : (0 <= low)) (PreH9 : (low <= high)) (PreH10 : (high < n)) (PreH11 : ((low - 1 ) <= i)) (PreH12 : (i < j)) (PreH13 : (j <= high)) (PreH14 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH15 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH16 : (points_in_bound pts_cur )) (PreH17 : (point_in_bound (point_mk (gx) (gy)) )) (PreH18 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH19 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH20 : (leftmost (point_mk (gx) (gy)) pts_cur )) (PreH21 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_cur low high )) (PreH22 : (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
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
  &&  “ (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_cur low high ) ”
  &&  “ (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j ) ”
  &&  (PointArray.full pts n pts_cur )
.

Definition partition_polar_points_partial_solve_wit_7 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (low: Z) (high: Z) (gx: Z) (gy: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z)  `(Inhabited Point) (PreH1 : ((i + 1 ) <> high)) (PreH2 : (j >= high)) (PreH3 : (((@Zlength Point) (pts_cur)) = n)) (PreH4 : (0 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (0 <= low)) (PreH7 : (low <= high)) (PreH8 : (high < n)) (PreH9 : ((low - 1 ) <= i)) (PreH10 : (i < j)) (PreH11 : (j <= high)) (PreH12 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH13 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH14 : (points_in_bound pts_cur )) (PreH15 : (point_in_bound (point_mk (gx) (gy)) )) (PreH16 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH17 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH18 : (leftmost (point_mk (gx) (gy)) pts_cur )) (PreH19 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_cur low high )) (PreH20 : (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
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
  &&  “ (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_cur low high ) ”
  &&  “ (point_polar_partition_scan_inv (point_mk (gx) (gy)) pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j ) ”
  &&  (PointArray.full pts n pts_cur )
.

(*----- Function quicksort_polar_points -----*)

Definition quicksort_polar_points_safety_wit_1 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (left: Z) (right: Z) (gx: Z) (gy: Z) (retval: Z) (pts_out: (@list Point))  (PreH1 : (retval > left)) (PreH2 : (left <= retval)) (PreH3 : (retval <= right)) (PreH4 : (((@Zlength Point) (pts_out)) = n)) (PreH5 : (points_in_bound pts_out )) (PreH6 : (leftmost (point_mk (gx) (gy)) pts_out )) (PreH7 : (point_permutation pts_l pts_out )) (PreH8 : (point_same_outside_range pts_l pts_out left right )) (PreH9 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_out left right )) (PreH10 : (point_polar_partitioned_at (point_mk (gx) (gy)) pts_out left right retval )) (PreH11 : (left < right)) (PreH12 : (0 <= n)) (PreH13 : (n <= 50000)) (PreH14 : (0 <= left)) (PreH15 : ((-1) <= right)) (PreH16 : (right < n)) (PreH17 : (((@Zlength Point) (pts_l)) = n)) (PreH18 : (points_in_bound pts_l )) (PreH19 : (point_in_bound (point_mk (gx) (gy)) )) (PreH20 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH21 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_l left right )),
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
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (left: Z) (right: Z) (gx: Z) (gy: Z) (retval: Z) (pts_out: (@list Point))  (PreH1 : (retval > left)) (PreH2 : (left <= retval)) (PreH3 : (retval <= right)) (PreH4 : (((@Zlength Point) (pts_out)) = n)) (PreH5 : (points_in_bound pts_out )) (PreH6 : (leftmost (point_mk (gx) (gy)) pts_out )) (PreH7 : (point_permutation pts_l pts_out )) (PreH8 : (point_same_outside_range pts_l pts_out left right )) (PreH9 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_out left right )) (PreH10 : (point_polar_partitioned_at (point_mk (gx) (gy)) pts_out left right retval )) (PreH11 : (left < right)) (PreH12 : (0 <= n)) (PreH13 : (n <= 50000)) (PreH14 : (0 <= left)) (PreH15 : ((-1) <= right)) (PreH16 : (right < n)) (PreH17 : (((@Zlength Point) (pts_l)) = n)) (PreH18 : (points_in_bound pts_l )) (PreH19 : (point_in_bound (point_mk (gx) (gy)) )) (PreH20 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH21 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_l left right )),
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
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (left: Z) (right: Z) (gx: Z) (gy: Z) (retval: Z) (pts_out: (@list Point))  (PreH1 : (retval >= right)) (PreH2 : (retval <= left)) (PreH3 : (left <= retval)) (PreH4 : (retval <= right)) (PreH5 : (((@Zlength Point) (pts_out)) = n)) (PreH6 : (points_in_bound pts_out )) (PreH7 : (leftmost (point_mk (gx) (gy)) pts_out )) (PreH8 : (point_permutation pts_l pts_out )) (PreH9 : (point_same_outside_range pts_l pts_out left right )) (PreH10 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_out left right )) (PreH11 : (point_polar_partitioned_at (point_mk (gx) (gy)) pts_out left right retval )) (PreH12 : (left < right)) (PreH13 : (0 <= n)) (PreH14 : (n <= 50000)) (PreH15 : (0 <= left)) (PreH16 : ((-1) <= right)) (PreH17 : (right < n)) (PreH18 : (((@Zlength Point) (pts_l)) = n)) (PreH19 : (points_in_bound pts_l )) (PreH20 : (point_in_bound (point_mk (gx) (gy)) )) (PreH21 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH22 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_l left right )),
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
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (left: Z) (right: Z) (gx: Z) (gy: Z) (retval: Z) (pts_out: (@list Point)) (pts_out_2: (@list Point))  (PreH1 : (retval < right)) (PreH2 : (((@Zlength Point) (pts_out_2)) = n)) (PreH3 : (points_in_bound pts_out_2 )) (PreH4 : (leftmost (point_mk (gx) (gy)) pts_out_2 )) (PreH5 : (point_permutation pts_out pts_out_2 )) (PreH6 : (point_same_outside_range pts_out pts_out_2 left (retval - 1 ) )) (PreH7 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_out_2 left (retval - 1 ) )) (PreH8 : (point_sorted_range (point_mk (gx) (gy)) pts_out_2 left (retval - 1 ) )) (PreH9 : (retval > left)) (PreH10 : (left <= retval)) (PreH11 : (retval <= right)) (PreH12 : (((@Zlength Point) (pts_out)) = n)) (PreH13 : (points_in_bound pts_out )) (PreH14 : (leftmost (point_mk (gx) (gy)) pts_out )) (PreH15 : (point_permutation pts_l pts_out )) (PreH16 : (point_same_outside_range pts_l pts_out left right )) (PreH17 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_out left right )) (PreH18 : (point_polar_partitioned_at (point_mk (gx) (gy)) pts_out left right retval )) (PreH19 : (left < right)) (PreH20 : (0 <= n)) (PreH21 : (n <= 50000)) (PreH22 : (0 <= left)) (PreH23 : ((-1) <= right)) (PreH24 : (right < n)) (PreH25 : (((@Zlength Point) (pts_l)) = n)) (PreH26 : (points_in_bound pts_l )) (PreH27 : (point_in_bound (point_mk (gx) (gy)) )) (PreH28 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH29 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_l left right )),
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
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (left: Z) (right: Z) (gx: Z) (gy: Z) (retval: Z) (pts_out: (@list Point)) (pts_out_2: (@list Point))  (PreH1 : (retval < right)) (PreH2 : (((@Zlength Point) (pts_out_2)) = n)) (PreH3 : (points_in_bound pts_out_2 )) (PreH4 : (leftmost (point_mk (gx) (gy)) pts_out_2 )) (PreH5 : (point_permutation pts_out pts_out_2 )) (PreH6 : (point_same_outside_range pts_out pts_out_2 left (retval - 1 ) )) (PreH7 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_out_2 left (retval - 1 ) )) (PreH8 : (point_sorted_range (point_mk (gx) (gy)) pts_out_2 left (retval - 1 ) )) (PreH9 : (retval > left)) (PreH10 : (left <= retval)) (PreH11 : (retval <= right)) (PreH12 : (((@Zlength Point) (pts_out)) = n)) (PreH13 : (points_in_bound pts_out )) (PreH14 : (leftmost (point_mk (gx) (gy)) pts_out )) (PreH15 : (point_permutation pts_l pts_out )) (PreH16 : (point_same_outside_range pts_l pts_out left right )) (PreH17 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_out left right )) (PreH18 : (point_polar_partitioned_at (point_mk (gx) (gy)) pts_out left right retval )) (PreH19 : (left < right)) (PreH20 : (0 <= n)) (PreH21 : (n <= 50000)) (PreH22 : (0 <= left)) (PreH23 : ((-1) <= right)) (PreH24 : (right < n)) (PreH25 : (((@Zlength Point) (pts_l)) = n)) (PreH26 : (points_in_bound pts_l )) (PreH27 : (point_in_bound (point_mk (gx) (gy)) )) (PreH28 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH29 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_l left right )),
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
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (left: Z) (right: Z) (gx: Z) (gy: Z) (retval: Z) (pts_out: (@list Point))  (PreH1 : (retval < right)) (PreH2 : (retval <= left)) (PreH3 : (left <= retval)) (PreH4 : (retval <= right)) (PreH5 : (((@Zlength Point) (pts_out)) = n)) (PreH6 : (points_in_bound pts_out )) (PreH7 : (leftmost (point_mk (gx) (gy)) pts_out )) (PreH8 : (point_permutation pts_l pts_out )) (PreH9 : (point_same_outside_range pts_l pts_out left right )) (PreH10 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_out left right )) (PreH11 : (point_polar_partitioned_at (point_mk (gx) (gy)) pts_out left right retval )) (PreH12 : (left < right)) (PreH13 : (0 <= n)) (PreH14 : (n <= 50000)) (PreH15 : (0 <= left)) (PreH16 : ((-1) <= right)) (PreH17 : (right < n)) (PreH18 : (((@Zlength Point) (pts_l)) = n)) (PreH19 : (points_in_bound pts_l )) (PreH20 : (point_in_bound (point_mk (gx) (gy)) )) (PreH21 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH22 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_l left right )),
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
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (left: Z) (right: Z) (gx: Z) (gy: Z) (retval: Z) (pts_out: (@list Point))  (PreH1 : (retval < right)) (PreH2 : (retval <= left)) (PreH3 : (left <= retval)) (PreH4 : (retval <= right)) (PreH5 : (((@Zlength Point) (pts_out)) = n)) (PreH6 : (points_in_bound pts_out )) (PreH7 : (leftmost (point_mk (gx) (gy)) pts_out )) (PreH8 : (point_permutation pts_l pts_out )) (PreH9 : (point_same_outside_range pts_l pts_out left right )) (PreH10 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_out left right )) (PreH11 : (point_polar_partitioned_at (point_mk (gx) (gy)) pts_out left right retval )) (PreH12 : (left < right)) (PreH13 : (0 <= n)) (PreH14 : (n <= 50000)) (PreH15 : (0 <= left)) (PreH16 : ((-1) <= right)) (PreH17 : (right < n)) (PreH18 : (((@Zlength Point) (pts_l)) = n)) (PreH19 : (points_in_bound pts_l )) (PreH20 : (point_in_bound (point_mk (gx) (gy)) )) (PreH21 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH22 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_l left right )),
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
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (left: Z) (right: Z) (gx: Z) (gy: Z) (retval: Z) (pts_out: (@list Point)) (pts_out_2: (@list Point)) (pts_out_3: (@list Point))  (PreH1 : (((@Zlength Point) (pts_out_3)) = n)) (PreH2 : (points_in_bound pts_out_3 )) (PreH3 : (leftmost (point_mk (gx) (gy)) pts_out_3 )) (PreH4 : (point_permutation pts_out_2 pts_out_3 )) (PreH5 : (point_same_outside_range pts_out_2 pts_out_3 (retval + 1 ) right )) (PreH6 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_out_3 (retval + 1 ) right )) (PreH7 : (point_sorted_range (point_mk (gx) (gy)) pts_out_3 (retval + 1 ) right )) (PreH8 : (retval < right)) (PreH9 : (((@Zlength Point) (pts_out_2)) = n)) (PreH10 : (points_in_bound pts_out_2 )) (PreH11 : (leftmost (point_mk (gx) (gy)) pts_out_2 )) (PreH12 : (point_permutation pts_out pts_out_2 )) (PreH13 : (point_same_outside_range pts_out pts_out_2 left (retval - 1 ) )) (PreH14 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_out_2 left (retval - 1 ) )) (PreH15 : (point_sorted_range (point_mk (gx) (gy)) pts_out_2 left (retval - 1 ) )) (PreH16 : (retval > left)) (PreH17 : (left <= retval)) (PreH18 : (retval <= right)) (PreH19 : (((@Zlength Point) (pts_out)) = n)) (PreH20 : (points_in_bound pts_out )) (PreH21 : (leftmost (point_mk (gx) (gy)) pts_out )) (PreH22 : (point_permutation pts_l pts_out )) (PreH23 : (point_same_outside_range pts_l pts_out left right )) (PreH24 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_out left right )) (PreH25 : (point_polar_partitioned_at (point_mk (gx) (gy)) pts_out left right retval )) (PreH26 : (left < right)) (PreH27 : (0 <= n)) (PreH28 : (n <= 50000)) (PreH29 : (0 <= left)) (PreH30 : ((-1) <= right)) (PreH31 : (right < n)) (PreH32 : (((@Zlength Point) (pts_l)) = n)) (PreH33 : (points_in_bound pts_l )) (PreH34 : (point_in_bound (point_mk (gx) (gy)) )) (PreH35 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH36 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_l left right )),
  (PointArray.full pts n pts_out_3 )
|--
  EX (pts_out_4: (@list Point)) ,
  “ (((@Zlength Point) (pts_out_4)) = n) ”
  &&  “ (points_in_bound pts_out_4 ) ”
  &&  “ (leftmost (point_mk (gx) (gy)) pts_out_4 ) ”
  &&  “ (point_permutation pts_l pts_out_4 ) ”
  &&  “ (point_same_outside_range pts_l pts_out_4 left right ) ”
  &&  “ (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_out_4 left right ) ”
  &&  “ (point_sorted_range (point_mk (gx) (gy)) pts_out_4 left right ) ”
  &&  (PointArray.full pts n pts_out_4 )
) \/
(
forall (pts_l: (@list Point)) (n: Z) (left: Z) (right: Z) (gx: Z) (gy: Z) (retval: Z) (pts_out: (@list Point)) (pts_out_2: (@list Point)) (pts_out_3: (@list Point))  (PreH1 : (((@Zlength Point) (pts_out_3)) = n)) (PreH2 : (points_in_bound pts_out_3 )) (PreH3 : (leftmost (point_mk (gx) (gy)) pts_out_3 )) (PreH4 : (point_permutation pts_out_2 pts_out_3 )) (PreH5 : (point_same_outside_range pts_out_2 pts_out_3 (retval + 1 ) right )) (PreH6 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_out_3 (retval + 1 ) right )) (PreH7 : (point_sorted_range (point_mk (gx) (gy)) pts_out_3 (retval + 1 ) right )) (PreH8 : (retval < right)) (PreH9 : (((@Zlength Point) (pts_out_2)) = n)) (PreH10 : (points_in_bound pts_out_2 )) (PreH11 : (leftmost (point_mk (gx) (gy)) pts_out_2 )) (PreH12 : (point_permutation pts_out pts_out_2 )) (PreH13 : (point_same_outside_range pts_out pts_out_2 left (retval - 1 ) )) (PreH14 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_out_2 left (retval - 1 ) )) (PreH15 : (point_sorted_range (point_mk (gx) (gy)) pts_out_2 left (retval - 1 ) )) (PreH16 : (retval > left)) (PreH17 : (left <= retval)) (PreH18 : (retval <= right)) (PreH19 : (((@Zlength Point) (pts_out)) = n)) (PreH20 : (points_in_bound pts_out )) (PreH21 : (leftmost (point_mk (gx) (gy)) pts_out )) (PreH22 : (point_permutation pts_l pts_out )) (PreH23 : (point_same_outside_range pts_l pts_out left right )) (PreH24 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_out left right )) (PreH25 : (point_polar_partitioned_at (point_mk (gx) (gy)) pts_out left right retval )) (PreH26 : (left < right)) (PreH27 : (0 <= n)) (PreH28 : (n <= 50000)) (PreH29 : (0 <= left)) (PreH30 : ((-1) <= right)) (PreH31 : (right < n)) (PreH32 : (((@Zlength Point) (pts_l)) = n)) (PreH33 : (points_in_bound pts_l )) (PreH34 : (point_in_bound (point_mk (gx) (gy)) )) (PreH35 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH36 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_l left right )),
  TT && emp 
|--
  “ (point_sorted_range (point_mk (gx) (gy)) pts_out_3 left right ) ”
  &&  “ (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_out_3 left right ) ”
  &&  “ (point_same_outside_range pts_l pts_out_3 left right ) ”
  &&  “ (point_permutation pts_l pts_out_3 ) ”
  &&  emp
).

Definition quicksort_polar_points_return_wit_1_split_goal_1 :=
forall (pts_l: (@list Point)) (n: Z) (left: Z) (right: Z) (gx: Z) (gy: Z) (retval: Z) (pts_out: (@list Point)) (pts_out_2: (@list Point)) (pts_out_3: (@list Point))  (PreH1 : (((@Zlength Point) (pts_out_3)) = n)) (PreH2 : (points_in_bound pts_out_3 )) (PreH3 : (leftmost (point_mk (gx) (gy)) pts_out_3 )) (PreH4 : (point_permutation pts_out_2 pts_out_3 )) (PreH5 : (point_same_outside_range pts_out_2 pts_out_3 (retval + 1 ) right )) (PreH6 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_out_3 (retval + 1 ) right )) (PreH7 : (point_sorted_range (point_mk (gx) (gy)) pts_out_3 (retval + 1 ) right )) (PreH8 : (retval < right)) (PreH9 : (((@Zlength Point) (pts_out_2)) = n)) (PreH10 : (points_in_bound pts_out_2 )) (PreH11 : (leftmost (point_mk (gx) (gy)) pts_out_2 )) (PreH12 : (point_permutation pts_out pts_out_2 )) (PreH13 : (point_same_outside_range pts_out pts_out_2 left (retval - 1 ) )) (PreH14 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_out_2 left (retval - 1 ) )) (PreH15 : (point_sorted_range (point_mk (gx) (gy)) pts_out_2 left (retval - 1 ) )) (PreH16 : (retval > left)) (PreH17 : (left <= retval)) (PreH18 : (retval <= right)) (PreH19 : (((@Zlength Point) (pts_out)) = n)) (PreH20 : (points_in_bound pts_out )) (PreH21 : (leftmost (point_mk (gx) (gy)) pts_out )) (PreH22 : (point_permutation pts_l pts_out )) (PreH23 : (point_same_outside_range pts_l pts_out left right )) (PreH24 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_out left right )) (PreH25 : (point_polar_partitioned_at (point_mk (gx) (gy)) pts_out left right retval )) (PreH26 : (left < right)) (PreH27 : (0 <= n)) (PreH28 : (n <= 50000)) (PreH29 : (0 <= left)) (PreH30 : ((-1) <= right)) (PreH31 : (right < n)) (PreH32 : (((@Zlength Point) (pts_l)) = n)) (PreH33 : (points_in_bound pts_l )) (PreH34 : (point_in_bound (point_mk (gx) (gy)) )) (PreH35 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH36 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_l left right )),
  (point_sorted_range (point_mk (gx) (gy)) pts_out_3 left right )
.

Definition quicksort_polar_points_return_wit_1_split_goal_2 :=
forall (pts_l: (@list Point)) (n: Z) (left: Z) (right: Z) (gx: Z) (gy: Z) (retval: Z) (pts_out: (@list Point)) (pts_out_2: (@list Point)) (pts_out_3: (@list Point))  (PreH1 : (((@Zlength Point) (pts_out_3)) = n)) (PreH2 : (points_in_bound pts_out_3 )) (PreH3 : (leftmost (point_mk (gx) (gy)) pts_out_3 )) (PreH4 : (point_permutation pts_out_2 pts_out_3 )) (PreH5 : (point_same_outside_range pts_out_2 pts_out_3 (retval + 1 ) right )) (PreH6 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_out_3 (retval + 1 ) right )) (PreH7 : (point_sorted_range (point_mk (gx) (gy)) pts_out_3 (retval + 1 ) right )) (PreH8 : (retval < right)) (PreH9 : (((@Zlength Point) (pts_out_2)) = n)) (PreH10 : (points_in_bound pts_out_2 )) (PreH11 : (leftmost (point_mk (gx) (gy)) pts_out_2 )) (PreH12 : (point_permutation pts_out pts_out_2 )) (PreH13 : (point_same_outside_range pts_out pts_out_2 left (retval - 1 ) )) (PreH14 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_out_2 left (retval - 1 ) )) (PreH15 : (point_sorted_range (point_mk (gx) (gy)) pts_out_2 left (retval - 1 ) )) (PreH16 : (retval > left)) (PreH17 : (left <= retval)) (PreH18 : (retval <= right)) (PreH19 : (((@Zlength Point) (pts_out)) = n)) (PreH20 : (points_in_bound pts_out )) (PreH21 : (leftmost (point_mk (gx) (gy)) pts_out )) (PreH22 : (point_permutation pts_l pts_out )) (PreH23 : (point_same_outside_range pts_l pts_out left right )) (PreH24 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_out left right )) (PreH25 : (point_polar_partitioned_at (point_mk (gx) (gy)) pts_out left right retval )) (PreH26 : (left < right)) (PreH27 : (0 <= n)) (PreH28 : (n <= 50000)) (PreH29 : (0 <= left)) (PreH30 : ((-1) <= right)) (PreH31 : (right < n)) (PreH32 : (((@Zlength Point) (pts_l)) = n)) (PreH33 : (points_in_bound pts_l )) (PreH34 : (point_in_bound (point_mk (gx) (gy)) )) (PreH35 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH36 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_l left right )),
  (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_out_3 left right )
.

Definition quicksort_polar_points_return_wit_1_split_goal_3 :=
forall (pts_l: (@list Point)) (n: Z) (left: Z) (right: Z) (gx: Z) (gy: Z) (retval: Z) (pts_out: (@list Point)) (pts_out_2: (@list Point)) (pts_out_3: (@list Point))  (PreH1 : (((@Zlength Point) (pts_out_3)) = n)) (PreH2 : (points_in_bound pts_out_3 )) (PreH3 : (leftmost (point_mk (gx) (gy)) pts_out_3 )) (PreH4 : (point_permutation pts_out_2 pts_out_3 )) (PreH5 : (point_same_outside_range pts_out_2 pts_out_3 (retval + 1 ) right )) (PreH6 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_out_3 (retval + 1 ) right )) (PreH7 : (point_sorted_range (point_mk (gx) (gy)) pts_out_3 (retval + 1 ) right )) (PreH8 : (retval < right)) (PreH9 : (((@Zlength Point) (pts_out_2)) = n)) (PreH10 : (points_in_bound pts_out_2 )) (PreH11 : (leftmost (point_mk (gx) (gy)) pts_out_2 )) (PreH12 : (point_permutation pts_out pts_out_2 )) (PreH13 : (point_same_outside_range pts_out pts_out_2 left (retval - 1 ) )) (PreH14 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_out_2 left (retval - 1 ) )) (PreH15 : (point_sorted_range (point_mk (gx) (gy)) pts_out_2 left (retval - 1 ) )) (PreH16 : (retval > left)) (PreH17 : (left <= retval)) (PreH18 : (retval <= right)) (PreH19 : (((@Zlength Point) (pts_out)) = n)) (PreH20 : (points_in_bound pts_out )) (PreH21 : (leftmost (point_mk (gx) (gy)) pts_out )) (PreH22 : (point_permutation pts_l pts_out )) (PreH23 : (point_same_outside_range pts_l pts_out left right )) (PreH24 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_out left right )) (PreH25 : (point_polar_partitioned_at (point_mk (gx) (gy)) pts_out left right retval )) (PreH26 : (left < right)) (PreH27 : (0 <= n)) (PreH28 : (n <= 50000)) (PreH29 : (0 <= left)) (PreH30 : ((-1) <= right)) (PreH31 : (right < n)) (PreH32 : (((@Zlength Point) (pts_l)) = n)) (PreH33 : (points_in_bound pts_l )) (PreH34 : (point_in_bound (point_mk (gx) (gy)) )) (PreH35 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH36 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_l left right )),
  (point_same_outside_range pts_l pts_out_3 left right )
.

Definition quicksort_polar_points_return_wit_1_split_goal_4 :=
forall (pts_l: (@list Point)) (n: Z) (left: Z) (right: Z) (gx: Z) (gy: Z) (retval: Z) (pts_out: (@list Point)) (pts_out_2: (@list Point)) (pts_out_3: (@list Point))  (PreH1 : (((@Zlength Point) (pts_out_3)) = n)) (PreH2 : (points_in_bound pts_out_3 )) (PreH3 : (leftmost (point_mk (gx) (gy)) pts_out_3 )) (PreH4 : (point_permutation pts_out_2 pts_out_3 )) (PreH5 : (point_same_outside_range pts_out_2 pts_out_3 (retval + 1 ) right )) (PreH6 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_out_3 (retval + 1 ) right )) (PreH7 : (point_sorted_range (point_mk (gx) (gy)) pts_out_3 (retval + 1 ) right )) (PreH8 : (retval < right)) (PreH9 : (((@Zlength Point) (pts_out_2)) = n)) (PreH10 : (points_in_bound pts_out_2 )) (PreH11 : (leftmost (point_mk (gx) (gy)) pts_out_2 )) (PreH12 : (point_permutation pts_out pts_out_2 )) (PreH13 : (point_same_outside_range pts_out pts_out_2 left (retval - 1 ) )) (PreH14 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_out_2 left (retval - 1 ) )) (PreH15 : (point_sorted_range (point_mk (gx) (gy)) pts_out_2 left (retval - 1 ) )) (PreH16 : (retval > left)) (PreH17 : (left <= retval)) (PreH18 : (retval <= right)) (PreH19 : (((@Zlength Point) (pts_out)) = n)) (PreH20 : (points_in_bound pts_out )) (PreH21 : (leftmost (point_mk (gx) (gy)) pts_out )) (PreH22 : (point_permutation pts_l pts_out )) (PreH23 : (point_same_outside_range pts_l pts_out left right )) (PreH24 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_out left right )) (PreH25 : (point_polar_partitioned_at (point_mk (gx) (gy)) pts_out left right retval )) (PreH26 : (left < right)) (PreH27 : (0 <= n)) (PreH28 : (n <= 50000)) (PreH29 : (0 <= left)) (PreH30 : ((-1) <= right)) (PreH31 : (right < n)) (PreH32 : (((@Zlength Point) (pts_l)) = n)) (PreH33 : (points_in_bound pts_l )) (PreH34 : (point_in_bound (point_mk (gx) (gy)) )) (PreH35 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH36 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_l left right )),
  (point_permutation pts_l pts_out_3 )
.

Definition quicksort_polar_points_return_wit_2 :=
(
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (left: Z) (right: Z) (gx: Z) (gy: Z) (retval: Z) (pts_out: (@list Point)) (pts_out_2: (@list Point))  (PreH1 : (((@Zlength Point) (pts_out_2)) = n)) (PreH2 : (points_in_bound pts_out_2 )) (PreH3 : (leftmost (point_mk (gx) (gy)) pts_out_2 )) (PreH4 : (point_permutation pts_out pts_out_2 )) (PreH5 : (point_same_outside_range pts_out pts_out_2 (retval + 1 ) right )) (PreH6 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_out_2 (retval + 1 ) right )) (PreH7 : (point_sorted_range (point_mk (gx) (gy)) pts_out_2 (retval + 1 ) right )) (PreH8 : (retval < right)) (PreH9 : (retval <= left)) (PreH10 : (left <= retval)) (PreH11 : (retval <= right)) (PreH12 : (((@Zlength Point) (pts_out)) = n)) (PreH13 : (points_in_bound pts_out )) (PreH14 : (leftmost (point_mk (gx) (gy)) pts_out )) (PreH15 : (point_permutation pts_l pts_out )) (PreH16 : (point_same_outside_range pts_l pts_out left right )) (PreH17 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_out left right )) (PreH18 : (point_polar_partitioned_at (point_mk (gx) (gy)) pts_out left right retval )) (PreH19 : (left < right)) (PreH20 : (0 <= n)) (PreH21 : (n <= 50000)) (PreH22 : (0 <= left)) (PreH23 : ((-1) <= right)) (PreH24 : (right < n)) (PreH25 : (((@Zlength Point) (pts_l)) = n)) (PreH26 : (points_in_bound pts_l )) (PreH27 : (point_in_bound (point_mk (gx) (gy)) )) (PreH28 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH29 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_l left right )),
  (PointArray.full pts n pts_out_2 )
|--
  EX (pts_out_3: (@list Point)) ,
  “ (((@Zlength Point) (pts_out_3)) = n) ”
  &&  “ (points_in_bound pts_out_3 ) ”
  &&  “ (leftmost (point_mk (gx) (gy)) pts_out_3 ) ”
  &&  “ (point_permutation pts_l pts_out_3 ) ”
  &&  “ (point_same_outside_range pts_l pts_out_3 left right ) ”
  &&  “ (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_out_3 left right ) ”
  &&  “ (point_sorted_range (point_mk (gx) (gy)) pts_out_3 left right ) ”
  &&  (PointArray.full pts n pts_out_3 )
) \/
(
forall (pts_l: (@list Point)) (n: Z) (left: Z) (right: Z) (gx: Z) (gy: Z) (retval: Z) (pts_out: (@list Point)) (pts_out_2: (@list Point))  (PreH1 : (((@Zlength Point) (pts_out_2)) = n)) (PreH2 : (points_in_bound pts_out_2 )) (PreH3 : (leftmost (point_mk (gx) (gy)) pts_out_2 )) (PreH4 : (point_permutation pts_out pts_out_2 )) (PreH5 : (point_same_outside_range pts_out pts_out_2 (retval + 1 ) right )) (PreH6 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_out_2 (retval + 1 ) right )) (PreH7 : (point_sorted_range (point_mk (gx) (gy)) pts_out_2 (retval + 1 ) right )) (PreH8 : (retval < right)) (PreH9 : (retval <= left)) (PreH10 : (left <= retval)) (PreH11 : (retval <= right)) (PreH12 : (((@Zlength Point) (pts_out)) = n)) (PreH13 : (points_in_bound pts_out )) (PreH14 : (leftmost (point_mk (gx) (gy)) pts_out )) (PreH15 : (point_permutation pts_l pts_out )) (PreH16 : (point_same_outside_range pts_l pts_out left right )) (PreH17 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_out left right )) (PreH18 : (point_polar_partitioned_at (point_mk (gx) (gy)) pts_out left right retval )) (PreH19 : (left < right)) (PreH20 : (0 <= n)) (PreH21 : (n <= 50000)) (PreH22 : (0 <= left)) (PreH23 : ((-1) <= right)) (PreH24 : (right < n)) (PreH25 : (((@Zlength Point) (pts_l)) = n)) (PreH26 : (points_in_bound pts_l )) (PreH27 : (point_in_bound (point_mk (gx) (gy)) )) (PreH28 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH29 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_l left right )),
  TT && emp 
|--
  “ (point_sorted_range (point_mk (gx) (gy)) pts_out_2 left right ) ”
  &&  “ (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_out_2 left right ) ”
  &&  “ (point_same_outside_range pts_l pts_out_2 left right ) ”
  &&  “ (point_permutation pts_l pts_out_2 ) ”
  &&  emp
).

Definition quicksort_polar_points_return_wit_2_split_goal_1 :=
forall (pts_l: (@list Point)) (n: Z) (left: Z) (right: Z) (gx: Z) (gy: Z) (retval: Z) (pts_out: (@list Point)) (pts_out_2: (@list Point))  (PreH1 : (((@Zlength Point) (pts_out_2)) = n)) (PreH2 : (points_in_bound pts_out_2 )) (PreH3 : (leftmost (point_mk (gx) (gy)) pts_out_2 )) (PreH4 : (point_permutation pts_out pts_out_2 )) (PreH5 : (point_same_outside_range pts_out pts_out_2 (retval + 1 ) right )) (PreH6 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_out_2 (retval + 1 ) right )) (PreH7 : (point_sorted_range (point_mk (gx) (gy)) pts_out_2 (retval + 1 ) right )) (PreH8 : (retval < right)) (PreH9 : (retval <= left)) (PreH10 : (left <= retval)) (PreH11 : (retval <= right)) (PreH12 : (((@Zlength Point) (pts_out)) = n)) (PreH13 : (points_in_bound pts_out )) (PreH14 : (leftmost (point_mk (gx) (gy)) pts_out )) (PreH15 : (point_permutation pts_l pts_out )) (PreH16 : (point_same_outside_range pts_l pts_out left right )) (PreH17 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_out left right )) (PreH18 : (point_polar_partitioned_at (point_mk (gx) (gy)) pts_out left right retval )) (PreH19 : (left < right)) (PreH20 : (0 <= n)) (PreH21 : (n <= 50000)) (PreH22 : (0 <= left)) (PreH23 : ((-1) <= right)) (PreH24 : (right < n)) (PreH25 : (((@Zlength Point) (pts_l)) = n)) (PreH26 : (points_in_bound pts_l )) (PreH27 : (point_in_bound (point_mk (gx) (gy)) )) (PreH28 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH29 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_l left right )),
  (point_sorted_range (point_mk (gx) (gy)) pts_out_2 left right )
.

Definition quicksort_polar_points_return_wit_2_split_goal_2 :=
forall (pts_l: (@list Point)) (n: Z) (left: Z) (right: Z) (gx: Z) (gy: Z) (retval: Z) (pts_out: (@list Point)) (pts_out_2: (@list Point))  (PreH1 : (((@Zlength Point) (pts_out_2)) = n)) (PreH2 : (points_in_bound pts_out_2 )) (PreH3 : (leftmost (point_mk (gx) (gy)) pts_out_2 )) (PreH4 : (point_permutation pts_out pts_out_2 )) (PreH5 : (point_same_outside_range pts_out pts_out_2 (retval + 1 ) right )) (PreH6 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_out_2 (retval + 1 ) right )) (PreH7 : (point_sorted_range (point_mk (gx) (gy)) pts_out_2 (retval + 1 ) right )) (PreH8 : (retval < right)) (PreH9 : (retval <= left)) (PreH10 : (left <= retval)) (PreH11 : (retval <= right)) (PreH12 : (((@Zlength Point) (pts_out)) = n)) (PreH13 : (points_in_bound pts_out )) (PreH14 : (leftmost (point_mk (gx) (gy)) pts_out )) (PreH15 : (point_permutation pts_l pts_out )) (PreH16 : (point_same_outside_range pts_l pts_out left right )) (PreH17 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_out left right )) (PreH18 : (point_polar_partitioned_at (point_mk (gx) (gy)) pts_out left right retval )) (PreH19 : (left < right)) (PreH20 : (0 <= n)) (PreH21 : (n <= 50000)) (PreH22 : (0 <= left)) (PreH23 : ((-1) <= right)) (PreH24 : (right < n)) (PreH25 : (((@Zlength Point) (pts_l)) = n)) (PreH26 : (points_in_bound pts_l )) (PreH27 : (point_in_bound (point_mk (gx) (gy)) )) (PreH28 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH29 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_l left right )),
  (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_out_2 left right )
.

Definition quicksort_polar_points_return_wit_2_split_goal_3 :=
forall (pts_l: (@list Point)) (n: Z) (left: Z) (right: Z) (gx: Z) (gy: Z) (retval: Z) (pts_out: (@list Point)) (pts_out_2: (@list Point))  (PreH1 : (((@Zlength Point) (pts_out_2)) = n)) (PreH2 : (points_in_bound pts_out_2 )) (PreH3 : (leftmost (point_mk (gx) (gy)) pts_out_2 )) (PreH4 : (point_permutation pts_out pts_out_2 )) (PreH5 : (point_same_outside_range pts_out pts_out_2 (retval + 1 ) right )) (PreH6 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_out_2 (retval + 1 ) right )) (PreH7 : (point_sorted_range (point_mk (gx) (gy)) pts_out_2 (retval + 1 ) right )) (PreH8 : (retval < right)) (PreH9 : (retval <= left)) (PreH10 : (left <= retval)) (PreH11 : (retval <= right)) (PreH12 : (((@Zlength Point) (pts_out)) = n)) (PreH13 : (points_in_bound pts_out )) (PreH14 : (leftmost (point_mk (gx) (gy)) pts_out )) (PreH15 : (point_permutation pts_l pts_out )) (PreH16 : (point_same_outside_range pts_l pts_out left right )) (PreH17 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_out left right )) (PreH18 : (point_polar_partitioned_at (point_mk (gx) (gy)) pts_out left right retval )) (PreH19 : (left < right)) (PreH20 : (0 <= n)) (PreH21 : (n <= 50000)) (PreH22 : (0 <= left)) (PreH23 : ((-1) <= right)) (PreH24 : (right < n)) (PreH25 : (((@Zlength Point) (pts_l)) = n)) (PreH26 : (points_in_bound pts_l )) (PreH27 : (point_in_bound (point_mk (gx) (gy)) )) (PreH28 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH29 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_l left right )),
  (point_same_outside_range pts_l pts_out_2 left right )
.

Definition quicksort_polar_points_return_wit_2_split_goal_4 :=
forall (pts_l: (@list Point)) (n: Z) (left: Z) (right: Z) (gx: Z) (gy: Z) (retval: Z) (pts_out: (@list Point)) (pts_out_2: (@list Point))  (PreH1 : (((@Zlength Point) (pts_out_2)) = n)) (PreH2 : (points_in_bound pts_out_2 )) (PreH3 : (leftmost (point_mk (gx) (gy)) pts_out_2 )) (PreH4 : (point_permutation pts_out pts_out_2 )) (PreH5 : (point_same_outside_range pts_out pts_out_2 (retval + 1 ) right )) (PreH6 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_out_2 (retval + 1 ) right )) (PreH7 : (point_sorted_range (point_mk (gx) (gy)) pts_out_2 (retval + 1 ) right )) (PreH8 : (retval < right)) (PreH9 : (retval <= left)) (PreH10 : (left <= retval)) (PreH11 : (retval <= right)) (PreH12 : (((@Zlength Point) (pts_out)) = n)) (PreH13 : (points_in_bound pts_out )) (PreH14 : (leftmost (point_mk (gx) (gy)) pts_out )) (PreH15 : (point_permutation pts_l pts_out )) (PreH16 : (point_same_outside_range pts_l pts_out left right )) (PreH17 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_out left right )) (PreH18 : (point_polar_partitioned_at (point_mk (gx) (gy)) pts_out left right retval )) (PreH19 : (left < right)) (PreH20 : (0 <= n)) (PreH21 : (n <= 50000)) (PreH22 : (0 <= left)) (PreH23 : ((-1) <= right)) (PreH24 : (right < n)) (PreH25 : (((@Zlength Point) (pts_l)) = n)) (PreH26 : (points_in_bound pts_l )) (PreH27 : (point_in_bound (point_mk (gx) (gy)) )) (PreH28 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH29 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_l left right )),
  (point_permutation pts_l pts_out_2 )
.

Definition quicksort_polar_points_return_wit_3 :=
(
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (left: Z) (right: Z) (gx: Z) (gy: Z) (retval: Z) (pts_out: (@list Point)) (pts_out_2: (@list Point))  (PreH1 : (retval >= right)) (PreH2 : (((@Zlength Point) (pts_out_2)) = n)) (PreH3 : (points_in_bound pts_out_2 )) (PreH4 : (leftmost (point_mk (gx) (gy)) pts_out_2 )) (PreH5 : (point_permutation pts_out pts_out_2 )) (PreH6 : (point_same_outside_range pts_out pts_out_2 left (retval - 1 ) )) (PreH7 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_out_2 left (retval - 1 ) )) (PreH8 : (point_sorted_range (point_mk (gx) (gy)) pts_out_2 left (retval - 1 ) )) (PreH9 : (retval > left)) (PreH10 : (left <= retval)) (PreH11 : (retval <= right)) (PreH12 : (((@Zlength Point) (pts_out)) = n)) (PreH13 : (points_in_bound pts_out )) (PreH14 : (leftmost (point_mk (gx) (gy)) pts_out )) (PreH15 : (point_permutation pts_l pts_out )) (PreH16 : (point_same_outside_range pts_l pts_out left right )) (PreH17 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_out left right )) (PreH18 : (point_polar_partitioned_at (point_mk (gx) (gy)) pts_out left right retval )) (PreH19 : (left < right)) (PreH20 : (0 <= n)) (PreH21 : (n <= 50000)) (PreH22 : (0 <= left)) (PreH23 : ((-1) <= right)) (PreH24 : (right < n)) (PreH25 : (((@Zlength Point) (pts_l)) = n)) (PreH26 : (points_in_bound pts_l )) (PreH27 : (point_in_bound (point_mk (gx) (gy)) )) (PreH28 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH29 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_l left right )),
  (PointArray.full pts n pts_out_2 )
|--
  EX (pts_out_3: (@list Point)) ,
  “ (((@Zlength Point) (pts_out_3)) = n) ”
  &&  “ (points_in_bound pts_out_3 ) ”
  &&  “ (leftmost (point_mk (gx) (gy)) pts_out_3 ) ”
  &&  “ (point_permutation pts_l pts_out_3 ) ”
  &&  “ (point_same_outside_range pts_l pts_out_3 left right ) ”
  &&  “ (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_out_3 left right ) ”
  &&  “ (point_sorted_range (point_mk (gx) (gy)) pts_out_3 left right ) ”
  &&  (PointArray.full pts n pts_out_3 )
) \/
(
forall (pts_l: (@list Point)) (n: Z) (left: Z) (right: Z) (gx: Z) (gy: Z) (retval: Z) (pts_out: (@list Point)) (pts_out_2: (@list Point))  (PreH1 : (retval >= right)) (PreH2 : (((@Zlength Point) (pts_out_2)) = n)) (PreH3 : (points_in_bound pts_out_2 )) (PreH4 : (leftmost (point_mk (gx) (gy)) pts_out_2 )) (PreH5 : (point_permutation pts_out pts_out_2 )) (PreH6 : (point_same_outside_range pts_out pts_out_2 left (retval - 1 ) )) (PreH7 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_out_2 left (retval - 1 ) )) (PreH8 : (point_sorted_range (point_mk (gx) (gy)) pts_out_2 left (retval - 1 ) )) (PreH9 : (retval > left)) (PreH10 : (left <= retval)) (PreH11 : (retval <= right)) (PreH12 : (((@Zlength Point) (pts_out)) = n)) (PreH13 : (points_in_bound pts_out )) (PreH14 : (leftmost (point_mk (gx) (gy)) pts_out )) (PreH15 : (point_permutation pts_l pts_out )) (PreH16 : (point_same_outside_range pts_l pts_out left right )) (PreH17 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_out left right )) (PreH18 : (point_polar_partitioned_at (point_mk (gx) (gy)) pts_out left right retval )) (PreH19 : (left < right)) (PreH20 : (0 <= n)) (PreH21 : (n <= 50000)) (PreH22 : (0 <= left)) (PreH23 : ((-1) <= right)) (PreH24 : (right < n)) (PreH25 : (((@Zlength Point) (pts_l)) = n)) (PreH26 : (points_in_bound pts_l )) (PreH27 : (point_in_bound (point_mk (gx) (gy)) )) (PreH28 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH29 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_l left right )),
  TT && emp 
|--
  “ (point_sorted_range (point_mk (gx) (gy)) pts_out_2 left right ) ”
  &&  “ (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_out_2 left right ) ”
  &&  “ (point_same_outside_range pts_l pts_out_2 left right ) ”
  &&  “ (point_permutation pts_l pts_out_2 ) ”
  &&  emp
).

Definition quicksort_polar_points_return_wit_3_split_goal_1 :=
forall (pts_l: (@list Point)) (n: Z) (left: Z) (right: Z) (gx: Z) (gy: Z) (retval: Z) (pts_out: (@list Point)) (pts_out_2: (@list Point))  (PreH1 : (retval >= right)) (PreH2 : (((@Zlength Point) (pts_out_2)) = n)) (PreH3 : (points_in_bound pts_out_2 )) (PreH4 : (leftmost (point_mk (gx) (gy)) pts_out_2 )) (PreH5 : (point_permutation pts_out pts_out_2 )) (PreH6 : (point_same_outside_range pts_out pts_out_2 left (retval - 1 ) )) (PreH7 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_out_2 left (retval - 1 ) )) (PreH8 : (point_sorted_range (point_mk (gx) (gy)) pts_out_2 left (retval - 1 ) )) (PreH9 : (retval > left)) (PreH10 : (left <= retval)) (PreH11 : (retval <= right)) (PreH12 : (((@Zlength Point) (pts_out)) = n)) (PreH13 : (points_in_bound pts_out )) (PreH14 : (leftmost (point_mk (gx) (gy)) pts_out )) (PreH15 : (point_permutation pts_l pts_out )) (PreH16 : (point_same_outside_range pts_l pts_out left right )) (PreH17 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_out left right )) (PreH18 : (point_polar_partitioned_at (point_mk (gx) (gy)) pts_out left right retval )) (PreH19 : (left < right)) (PreH20 : (0 <= n)) (PreH21 : (n <= 50000)) (PreH22 : (0 <= left)) (PreH23 : ((-1) <= right)) (PreH24 : (right < n)) (PreH25 : (((@Zlength Point) (pts_l)) = n)) (PreH26 : (points_in_bound pts_l )) (PreH27 : (point_in_bound (point_mk (gx) (gy)) )) (PreH28 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH29 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_l left right )),
  (point_sorted_range (point_mk (gx) (gy)) pts_out_2 left right )
.

Definition quicksort_polar_points_return_wit_3_split_goal_2 :=
forall (pts_l: (@list Point)) (n: Z) (left: Z) (right: Z) (gx: Z) (gy: Z) (retval: Z) (pts_out: (@list Point)) (pts_out_2: (@list Point))  (PreH1 : (retval >= right)) (PreH2 : (((@Zlength Point) (pts_out_2)) = n)) (PreH3 : (points_in_bound pts_out_2 )) (PreH4 : (leftmost (point_mk (gx) (gy)) pts_out_2 )) (PreH5 : (point_permutation pts_out pts_out_2 )) (PreH6 : (point_same_outside_range pts_out pts_out_2 left (retval - 1 ) )) (PreH7 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_out_2 left (retval - 1 ) )) (PreH8 : (point_sorted_range (point_mk (gx) (gy)) pts_out_2 left (retval - 1 ) )) (PreH9 : (retval > left)) (PreH10 : (left <= retval)) (PreH11 : (retval <= right)) (PreH12 : (((@Zlength Point) (pts_out)) = n)) (PreH13 : (points_in_bound pts_out )) (PreH14 : (leftmost (point_mk (gx) (gy)) pts_out )) (PreH15 : (point_permutation pts_l pts_out )) (PreH16 : (point_same_outside_range pts_l pts_out left right )) (PreH17 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_out left right )) (PreH18 : (point_polar_partitioned_at (point_mk (gx) (gy)) pts_out left right retval )) (PreH19 : (left < right)) (PreH20 : (0 <= n)) (PreH21 : (n <= 50000)) (PreH22 : (0 <= left)) (PreH23 : ((-1) <= right)) (PreH24 : (right < n)) (PreH25 : (((@Zlength Point) (pts_l)) = n)) (PreH26 : (points_in_bound pts_l )) (PreH27 : (point_in_bound (point_mk (gx) (gy)) )) (PreH28 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH29 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_l left right )),
  (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_out_2 left right )
.

Definition quicksort_polar_points_return_wit_3_split_goal_3 :=
forall (pts_l: (@list Point)) (n: Z) (left: Z) (right: Z) (gx: Z) (gy: Z) (retval: Z) (pts_out: (@list Point)) (pts_out_2: (@list Point))  (PreH1 : (retval >= right)) (PreH2 : (((@Zlength Point) (pts_out_2)) = n)) (PreH3 : (points_in_bound pts_out_2 )) (PreH4 : (leftmost (point_mk (gx) (gy)) pts_out_2 )) (PreH5 : (point_permutation pts_out pts_out_2 )) (PreH6 : (point_same_outside_range pts_out pts_out_2 left (retval - 1 ) )) (PreH7 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_out_2 left (retval - 1 ) )) (PreH8 : (point_sorted_range (point_mk (gx) (gy)) pts_out_2 left (retval - 1 ) )) (PreH9 : (retval > left)) (PreH10 : (left <= retval)) (PreH11 : (retval <= right)) (PreH12 : (((@Zlength Point) (pts_out)) = n)) (PreH13 : (points_in_bound pts_out )) (PreH14 : (leftmost (point_mk (gx) (gy)) pts_out )) (PreH15 : (point_permutation pts_l pts_out )) (PreH16 : (point_same_outside_range pts_l pts_out left right )) (PreH17 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_out left right )) (PreH18 : (point_polar_partitioned_at (point_mk (gx) (gy)) pts_out left right retval )) (PreH19 : (left < right)) (PreH20 : (0 <= n)) (PreH21 : (n <= 50000)) (PreH22 : (0 <= left)) (PreH23 : ((-1) <= right)) (PreH24 : (right < n)) (PreH25 : (((@Zlength Point) (pts_l)) = n)) (PreH26 : (points_in_bound pts_l )) (PreH27 : (point_in_bound (point_mk (gx) (gy)) )) (PreH28 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH29 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_l left right )),
  (point_same_outside_range pts_l pts_out_2 left right )
.

Definition quicksort_polar_points_return_wit_3_split_goal_4 :=
forall (pts_l: (@list Point)) (n: Z) (left: Z) (right: Z) (gx: Z) (gy: Z) (retval: Z) (pts_out: (@list Point)) (pts_out_2: (@list Point))  (PreH1 : (retval >= right)) (PreH2 : (((@Zlength Point) (pts_out_2)) = n)) (PreH3 : (points_in_bound pts_out_2 )) (PreH4 : (leftmost (point_mk (gx) (gy)) pts_out_2 )) (PreH5 : (point_permutation pts_out pts_out_2 )) (PreH6 : (point_same_outside_range pts_out pts_out_2 left (retval - 1 ) )) (PreH7 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_out_2 left (retval - 1 ) )) (PreH8 : (point_sorted_range (point_mk (gx) (gy)) pts_out_2 left (retval - 1 ) )) (PreH9 : (retval > left)) (PreH10 : (left <= retval)) (PreH11 : (retval <= right)) (PreH12 : (((@Zlength Point) (pts_out)) = n)) (PreH13 : (points_in_bound pts_out )) (PreH14 : (leftmost (point_mk (gx) (gy)) pts_out )) (PreH15 : (point_permutation pts_l pts_out )) (PreH16 : (point_same_outside_range pts_l pts_out left right )) (PreH17 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_out left right )) (PreH18 : (point_polar_partitioned_at (point_mk (gx) (gy)) pts_out left right retval )) (PreH19 : (left < right)) (PreH20 : (0 <= n)) (PreH21 : (n <= 50000)) (PreH22 : (0 <= left)) (PreH23 : ((-1) <= right)) (PreH24 : (right < n)) (PreH25 : (((@Zlength Point) (pts_l)) = n)) (PreH26 : (points_in_bound pts_l )) (PreH27 : (point_in_bound (point_mk (gx) (gy)) )) (PreH28 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH29 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_l left right )),
  (point_permutation pts_l pts_out_2 )
.

Definition quicksort_polar_points_return_wit_4 :=
(
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (left: Z) (right: Z) (gx: Z) (gy: Z)  (PreH1 : (left >= right)) (PreH2 : (0 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= left)) (PreH5 : ((-1) <= right)) (PreH6 : (right < n)) (PreH7 : (((@Zlength Point) (pts_l)) = n)) (PreH8 : (points_in_bound pts_l )) (PreH9 : (point_in_bound (point_mk (gx) (gy)) )) (PreH10 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH11 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_l left right )),
  (PointArray.full pts n pts_l )
|--
  EX (pts_out: (@list Point)) ,
  “ (((@Zlength Point) (pts_out)) = n) ”
  &&  “ (points_in_bound pts_out ) ”
  &&  “ (leftmost (point_mk (gx) (gy)) pts_out ) ”
  &&  “ (point_permutation pts_l pts_out ) ”
  &&  “ (point_same_outside_range pts_l pts_out left right ) ”
  &&  “ (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_out left right ) ”
  &&  “ (point_sorted_range (point_mk (gx) (gy)) pts_out left right ) ”
  &&  (PointArray.full pts n pts_out )
) \/
(
forall (pts_l: (@list Point)) (n: Z) (left: Z) (right: Z) (gx: Z) (gy: Z)  (PreH1 : (left >= right)) (PreH2 : (0 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= left)) (PreH5 : ((-1) <= right)) (PreH6 : (right < n)) (PreH7 : (((@Zlength Point) (pts_l)) = n)) (PreH8 : (points_in_bound pts_l )) (PreH9 : (point_in_bound (point_mk (gx) (gy)) )) (PreH10 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH11 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_l left right )),
  TT && emp 
|--
  “ (point_sorted_range (point_mk (gx) (gy)) pts_l left right ) ”
  &&  “ (point_same_outside_range pts_l pts_l left right ) ”
  &&  “ (point_permutation pts_l pts_l ) ”
  &&  emp
).

Definition quicksort_polar_points_return_wit_4_split_goal_1 :=
forall (pts_l: (@list Point)) (n: Z) (left: Z) (right: Z) (gx: Z) (gy: Z)  (PreH1 : (left >= right)) (PreH2 : (0 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= left)) (PreH5 : ((-1) <= right)) (PreH6 : (right < n)) (PreH7 : (((@Zlength Point) (pts_l)) = n)) (PreH8 : (points_in_bound pts_l )) (PreH9 : (point_in_bound (point_mk (gx) (gy)) )) (PreH10 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH11 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_l left right )),
  (point_sorted_range (point_mk (gx) (gy)) pts_l left right )
.

Definition quicksort_polar_points_return_wit_4_split_goal_2 :=
forall (pts_l: (@list Point)) (n: Z) (left: Z) (right: Z) (gx: Z) (gy: Z)  (PreH1 : (left >= right)) (PreH2 : (0 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= left)) (PreH5 : ((-1) <= right)) (PreH6 : (right < n)) (PreH7 : (((@Zlength Point) (pts_l)) = n)) (PreH8 : (points_in_bound pts_l )) (PreH9 : (point_in_bound (point_mk (gx) (gy)) )) (PreH10 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH11 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_l left right )),
  (point_same_outside_range pts_l pts_l left right )
.

Definition quicksort_polar_points_return_wit_4_split_goal_3 :=
forall (pts_l: (@list Point)) (n: Z) (left: Z) (right: Z) (gx: Z) (gy: Z)  (PreH1 : (left >= right)) (PreH2 : (0 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= left)) (PreH5 : ((-1) <= right)) (PreH6 : (right < n)) (PreH7 : (((@Zlength Point) (pts_l)) = n)) (PreH8 : (points_in_bound pts_l )) (PreH9 : (point_in_bound (point_mk (gx) (gy)) )) (PreH10 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH11 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_l left right )),
  (point_permutation pts_l pts_l )
.

Definition quicksort_polar_points_partial_solve_wit_1 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (left: Z) (right: Z) (gx: Z) (gy: Z)  (PreH1 : (left < right)) (PreH2 : (0 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= left)) (PreH5 : ((-1) <= right)) (PreH6 : (right < n)) (PreH7 : (((@Zlength Point) (pts_l)) = n)) (PreH8 : (points_in_bound pts_l )) (PreH9 : (point_in_bound (point_mk (gx) (gy)) )) (PreH10 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH11 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_l left right )),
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
  &&  “ (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_l left right ) ”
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
  &&  “ (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_l left right ) ”
  &&  (PointArray.full pts n pts_l )
.

Definition quicksort_polar_points_partial_solve_wit_2_pure :=
(
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (left: Z) (right: Z) (gx: Z) (gy: Z) (retval: Z) (pts_out: (@list Point))  (PreH1 : (retval > left)) (PreH2 : (left <= retval)) (PreH3 : (retval <= right)) (PreH4 : (((@Zlength Point) (pts_out)) = n)) (PreH5 : (points_in_bound pts_out )) (PreH6 : (leftmost (point_mk (gx) (gy)) pts_out )) (PreH7 : (point_permutation pts_l pts_out )) (PreH8 : (point_same_outside_range pts_l pts_out left right )) (PreH9 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_out left right )) (PreH10 : (point_polar_partitioned_at (point_mk (gx) (gy)) pts_out left right retval )) (PreH11 : (left < right)) (PreH12 : (0 <= n)) (PreH13 : (n <= 50000)) (PreH14 : (0 <= left)) (PreH15 : ((-1) <= right)) (PreH16 : (right < n)) (PreH17 : (((@Zlength Point) (pts_l)) = n)) (PreH18 : (points_in_bound pts_l )) (PreH19 : (point_in_bound (point_mk (gx) (gy)) )) (PreH20 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH21 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_l left right )),
  (PointArray.full pts n pts_out )
  **  ((( &( "p" ) )) # Int  |-> retval)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
|--
  “ (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_out left (retval - 1 ) ) ”
) \/
(
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (left: Z) (right: Z) (gx: Z) (gy: Z) (retval: Z) (pts_out: (@list Point))  (PreH1 : (gy <= INT_MAX)) (PreH2 : (gx <= INT_MAX)) (PreH3 : (right <= INT_MAX)) (PreH4 : (left <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (retval <= INT_MAX)) (PreH7 : (gy >= INT_MIN)) (PreH8 : (gx >= INT_MIN)) (PreH9 : (right >= INT_MIN)) (PreH10 : (left >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (retval >= INT_MIN)) (PreH13 : (retval > left)) (PreH14 : (left <= retval)) (PreH15 : (retval <= right)) (PreH16 : (((@Zlength Point) (pts_out)) = n)) (PreH17 : (points_in_bound pts_out )) (PreH18 : (leftmost (point_mk (gx) (gy)) pts_out )) (PreH19 : (point_permutation pts_l pts_out )) (PreH20 : (point_same_outside_range pts_l pts_out left right )) (PreH21 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_out left right )) (PreH22 : (point_polar_partitioned_at (point_mk (gx) (gy)) pts_out left right retval )) (PreH23 : (left < right)) (PreH24 : (0 <= n)) (PreH25 : (n <= 50000)) (PreH26 : (0 <= left)) (PreH27 : ((-1) <= right)) (PreH28 : (right < n)) (PreH29 : (((@Zlength Point) (pts_l)) = n)) (PreH30 : (points_in_bound pts_l )) (PreH31 : (point_in_bound (point_mk (gx) (gy)) )) (PreH32 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH33 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_l left right )),
  (PointArray.full pts n pts_out )
  **  ((( &( "p" ) )) # Int  |-> retval)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
|--
  “ (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_out left (retval - 1 ) ) ”
).

Definition quicksort_polar_points_partial_solve_wit_2_pure_split_goal_1 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (left: Z) (right: Z) (gx: Z) (gy: Z) (retval: Z) (pts_out: (@list Point))  (PreH1 : (gy <= INT_MAX)) (PreH2 : (gx <= INT_MAX)) (PreH3 : (right <= INT_MAX)) (PreH4 : (left <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (retval <= INT_MAX)) (PreH7 : (gy >= INT_MIN)) (PreH8 : (gx >= INT_MIN)) (PreH9 : (right >= INT_MIN)) (PreH10 : (left >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (retval >= INT_MIN)) (PreH13 : (retval > left)) (PreH14 : (left <= retval)) (PreH15 : (retval <= right)) (PreH16 : (((@Zlength Point) (pts_out)) = n)) (PreH17 : (points_in_bound pts_out )) (PreH18 : (leftmost (point_mk (gx) (gy)) pts_out )) (PreH19 : (point_permutation pts_l pts_out )) (PreH20 : (point_same_outside_range pts_l pts_out left right )) (PreH21 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_out left right )) (PreH22 : (point_polar_partitioned_at (point_mk (gx) (gy)) pts_out left right retval )) (PreH23 : (left < right)) (PreH24 : (0 <= n)) (PreH25 : (n <= 50000)) (PreH26 : (0 <= left)) (PreH27 : ((-1) <= right)) (PreH28 : (right < n)) (PreH29 : (((@Zlength Point) (pts_l)) = n)) (PreH30 : (points_in_bound pts_l )) (PreH31 : (point_in_bound (point_mk (gx) (gy)) )) (PreH32 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH33 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_l left right )),
  (PointArray.full pts n pts_out )
  **  ((( &( "p" ) )) # Int  |-> retval)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
|--
  “ (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_out left (retval - 1 ) ) ”
.

Definition quicksort_polar_points_partial_solve_wit_2_aux :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (left: Z) (right: Z) (gx: Z) (gy: Z) (retval: Z) (pts_out: (@list Point))  (PreH1 : (retval > left)) (PreH2 : (left <= retval)) (PreH3 : (retval <= right)) (PreH4 : (((@Zlength Point) (pts_out)) = n)) (PreH5 : (points_in_bound pts_out )) (PreH6 : (leftmost (point_mk (gx) (gy)) pts_out )) (PreH7 : (point_permutation pts_l pts_out )) (PreH8 : (point_same_outside_range pts_l pts_out left right )) (PreH9 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_out left right )) (PreH10 : (point_polar_partitioned_at (point_mk (gx) (gy)) pts_out left right retval )) (PreH11 : (left < right)) (PreH12 : (0 <= n)) (PreH13 : (n <= 50000)) (PreH14 : (0 <= left)) (PreH15 : ((-1) <= right)) (PreH16 : (right < n)) (PreH17 : (((@Zlength Point) (pts_l)) = n)) (PreH18 : (points_in_bound pts_l )) (PreH19 : (point_in_bound (point_mk (gx) (gy)) )) (PreH20 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH21 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_l left right )),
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
  &&  “ (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_out left (retval - 1 ) ) ”
  &&  “ (retval > left) ”
  &&  “ (left <= retval) ”
  &&  “ (retval <= right) ”
  &&  “ (((@Zlength Point) (pts_out)) = n) ”
  &&  “ (points_in_bound pts_out ) ”
  &&  “ (leftmost (point_mk (gx) (gy)) pts_out ) ”
  &&  “ (point_permutation pts_l pts_out ) ”
  &&  “ (point_same_outside_range pts_l pts_out left right ) ”
  &&  “ (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_out left right ) ”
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
  &&  “ (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_l left right ) ”
  &&  (PointArray.full pts n pts_out )
.

Definition quicksort_polar_points_partial_solve_wit_2 := quicksort_polar_points_partial_solve_wit_2_pure -> quicksort_polar_points_partial_solve_wit_2_aux.

Definition quicksort_polar_points_partial_solve_wit_3_pure :=
(
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (left: Z) (right: Z) (gx: Z) (gy: Z) (retval: Z) (pts_out: (@list Point)) (pts_out_2: (@list Point))  (PreH1 : (retval < right)) (PreH2 : (((@Zlength Point) (pts_out_2)) = n)) (PreH3 : (points_in_bound pts_out_2 )) (PreH4 : (leftmost (point_mk (gx) (gy)) pts_out_2 )) (PreH5 : (point_permutation pts_out pts_out_2 )) (PreH6 : (point_same_outside_range pts_out pts_out_2 left (retval - 1 ) )) (PreH7 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_out_2 left (retval - 1 ) )) (PreH8 : (point_sorted_range (point_mk (gx) (gy)) pts_out_2 left (retval - 1 ) )) (PreH9 : (retval > left)) (PreH10 : (left <= retval)) (PreH11 : (retval <= right)) (PreH12 : (((@Zlength Point) (pts_out)) = n)) (PreH13 : (points_in_bound pts_out )) (PreH14 : (leftmost (point_mk (gx) (gy)) pts_out )) (PreH15 : (point_permutation pts_l pts_out )) (PreH16 : (point_same_outside_range pts_l pts_out left right )) (PreH17 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_out left right )) (PreH18 : (point_polar_partitioned_at (point_mk (gx) (gy)) pts_out left right retval )) (PreH19 : (left < right)) (PreH20 : (0 <= n)) (PreH21 : (n <= 50000)) (PreH22 : (0 <= left)) (PreH23 : ((-1) <= right)) (PreH24 : (right < n)) (PreH25 : (((@Zlength Point) (pts_l)) = n)) (PreH26 : (points_in_bound pts_l )) (PreH27 : (point_in_bound (point_mk (gx) (gy)) )) (PreH28 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH29 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_l left right )),
  (PointArray.full pts n pts_out_2 )
  **  ((( &( "p" ) )) # Int  |-> retval)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
|--
  “ (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_out_2 (retval + 1 ) right ) ”
) \/
(
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (left: Z) (right: Z) (gx: Z) (gy: Z) (retval: Z) (pts_out: (@list Point)) (pts_out_2: (@list Point))  (PreH1 : (gy <= INT_MAX)) (PreH2 : (gx <= INT_MAX)) (PreH3 : (right <= INT_MAX)) (PreH4 : (left <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (retval <= INT_MAX)) (PreH7 : (gy >= INT_MIN)) (PreH8 : (gx >= INT_MIN)) (PreH9 : (right >= INT_MIN)) (PreH10 : (left >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (retval >= INT_MIN)) (PreH13 : (retval < right)) (PreH14 : (((@Zlength Point) (pts_out_2)) = n)) (PreH15 : (points_in_bound pts_out_2 )) (PreH16 : (leftmost (point_mk (gx) (gy)) pts_out_2 )) (PreH17 : (point_permutation pts_out pts_out_2 )) (PreH18 : (point_same_outside_range pts_out pts_out_2 left (retval - 1 ) )) (PreH19 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_out_2 left (retval - 1 ) )) (PreH20 : (point_sorted_range (point_mk (gx) (gy)) pts_out_2 left (retval - 1 ) )) (PreH21 : (retval > left)) (PreH22 : (left <= retval)) (PreH23 : (retval <= right)) (PreH24 : (((@Zlength Point) (pts_out)) = n)) (PreH25 : (points_in_bound pts_out )) (PreH26 : (leftmost (point_mk (gx) (gy)) pts_out )) (PreH27 : (point_permutation pts_l pts_out )) (PreH28 : (point_same_outside_range pts_l pts_out left right )) (PreH29 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_out left right )) (PreH30 : (point_polar_partitioned_at (point_mk (gx) (gy)) pts_out left right retval )) (PreH31 : (left < right)) (PreH32 : (0 <= n)) (PreH33 : (n <= 50000)) (PreH34 : (0 <= left)) (PreH35 : ((-1) <= right)) (PreH36 : (right < n)) (PreH37 : (((@Zlength Point) (pts_l)) = n)) (PreH38 : (points_in_bound pts_l )) (PreH39 : (point_in_bound (point_mk (gx) (gy)) )) (PreH40 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH41 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_l left right )),
  (PointArray.full pts n pts_out_2 )
  **  ((( &( "p" ) )) # Int  |-> retval)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
|--
  “ (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_out_2 (retval + 1 ) right ) ”
).

Definition quicksort_polar_points_partial_solve_wit_3_pure_split_goal_1 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (left: Z) (right: Z) (gx: Z) (gy: Z) (retval: Z) (pts_out: (@list Point)) (pts_out_2: (@list Point))  (PreH1 : (gy <= INT_MAX)) (PreH2 : (gx <= INT_MAX)) (PreH3 : (right <= INT_MAX)) (PreH4 : (left <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (retval <= INT_MAX)) (PreH7 : (gy >= INT_MIN)) (PreH8 : (gx >= INT_MIN)) (PreH9 : (right >= INT_MIN)) (PreH10 : (left >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (retval >= INT_MIN)) (PreH13 : (retval < right)) (PreH14 : (((@Zlength Point) (pts_out_2)) = n)) (PreH15 : (points_in_bound pts_out_2 )) (PreH16 : (leftmost (point_mk (gx) (gy)) pts_out_2 )) (PreH17 : (point_permutation pts_out pts_out_2 )) (PreH18 : (point_same_outside_range pts_out pts_out_2 left (retval - 1 ) )) (PreH19 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_out_2 left (retval - 1 ) )) (PreH20 : (point_sorted_range (point_mk (gx) (gy)) pts_out_2 left (retval - 1 ) )) (PreH21 : (retval > left)) (PreH22 : (left <= retval)) (PreH23 : (retval <= right)) (PreH24 : (((@Zlength Point) (pts_out)) = n)) (PreH25 : (points_in_bound pts_out )) (PreH26 : (leftmost (point_mk (gx) (gy)) pts_out )) (PreH27 : (point_permutation pts_l pts_out )) (PreH28 : (point_same_outside_range pts_l pts_out left right )) (PreH29 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_out left right )) (PreH30 : (point_polar_partitioned_at (point_mk (gx) (gy)) pts_out left right retval )) (PreH31 : (left < right)) (PreH32 : (0 <= n)) (PreH33 : (n <= 50000)) (PreH34 : (0 <= left)) (PreH35 : ((-1) <= right)) (PreH36 : (right < n)) (PreH37 : (((@Zlength Point) (pts_l)) = n)) (PreH38 : (points_in_bound pts_l )) (PreH39 : (point_in_bound (point_mk (gx) (gy)) )) (PreH40 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH41 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_l left right )),
  (PointArray.full pts n pts_out_2 )
  **  ((( &( "p" ) )) # Int  |-> retval)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
|--
  “ (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_out_2 (retval + 1 ) right ) ”
.

Definition quicksort_polar_points_partial_solve_wit_3_aux :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (left: Z) (right: Z) (gx: Z) (gy: Z) (retval: Z) (pts_out: (@list Point)) (pts_out_2: (@list Point))  (PreH1 : (retval < right)) (PreH2 : (((@Zlength Point) (pts_out_2)) = n)) (PreH3 : (points_in_bound pts_out_2 )) (PreH4 : (leftmost (point_mk (gx) (gy)) pts_out_2 )) (PreH5 : (point_permutation pts_out pts_out_2 )) (PreH6 : (point_same_outside_range pts_out pts_out_2 left (retval - 1 ) )) (PreH7 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_out_2 left (retval - 1 ) )) (PreH8 : (point_sorted_range (point_mk (gx) (gy)) pts_out_2 left (retval - 1 ) )) (PreH9 : (retval > left)) (PreH10 : (left <= retval)) (PreH11 : (retval <= right)) (PreH12 : (((@Zlength Point) (pts_out)) = n)) (PreH13 : (points_in_bound pts_out )) (PreH14 : (leftmost (point_mk (gx) (gy)) pts_out )) (PreH15 : (point_permutation pts_l pts_out )) (PreH16 : (point_same_outside_range pts_l pts_out left right )) (PreH17 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_out left right )) (PreH18 : (point_polar_partitioned_at (point_mk (gx) (gy)) pts_out left right retval )) (PreH19 : (left < right)) (PreH20 : (0 <= n)) (PreH21 : (n <= 50000)) (PreH22 : (0 <= left)) (PreH23 : ((-1) <= right)) (PreH24 : (right < n)) (PreH25 : (((@Zlength Point) (pts_l)) = n)) (PreH26 : (points_in_bound pts_l )) (PreH27 : (point_in_bound (point_mk (gx) (gy)) )) (PreH28 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH29 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_l left right )),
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
  &&  “ (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_out_2 (retval + 1 ) right ) ”
  &&  “ (retval < right) ”
  &&  “ (((@Zlength Point) (pts_out_2)) = n) ”
  &&  “ (points_in_bound pts_out_2 ) ”
  &&  “ (leftmost (point_mk (gx) (gy)) pts_out_2 ) ”
  &&  “ (point_permutation pts_out pts_out_2 ) ”
  &&  “ (point_same_outside_range pts_out pts_out_2 left (retval - 1 ) ) ”
  &&  “ (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_out_2 left (retval - 1 ) ) ”
  &&  “ (point_sorted_range (point_mk (gx) (gy)) pts_out_2 left (retval - 1 ) ) ”
  &&  “ (retval > left) ”
  &&  “ (left <= retval) ”
  &&  “ (retval <= right) ”
  &&  “ (((@Zlength Point) (pts_out)) = n) ”
  &&  “ (points_in_bound pts_out ) ”
  &&  “ (leftmost (point_mk (gx) (gy)) pts_out ) ”
  &&  “ (point_permutation pts_l pts_out ) ”
  &&  “ (point_same_outside_range pts_l pts_out left right ) ”
  &&  “ (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_out left right ) ”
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
  &&  “ (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_l left right ) ”
  &&  (PointArray.full pts n pts_out_2 )
.

Definition quicksort_polar_points_partial_solve_wit_3 := quicksort_polar_points_partial_solve_wit_3_pure -> quicksort_polar_points_partial_solve_wit_3_aux.

Definition quicksort_polar_points_partial_solve_wit_4_pure :=
(
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (left: Z) (right: Z) (gx: Z) (gy: Z) (retval: Z) (pts_out: (@list Point))  (PreH1 : (retval < right)) (PreH2 : (retval <= left)) (PreH3 : (left <= retval)) (PreH4 : (retval <= right)) (PreH5 : (((@Zlength Point) (pts_out)) = n)) (PreH6 : (points_in_bound pts_out )) (PreH7 : (leftmost (point_mk (gx) (gy)) pts_out )) (PreH8 : (point_permutation pts_l pts_out )) (PreH9 : (point_same_outside_range pts_l pts_out left right )) (PreH10 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_out left right )) (PreH11 : (point_polar_partitioned_at (point_mk (gx) (gy)) pts_out left right retval )) (PreH12 : (left < right)) (PreH13 : (0 <= n)) (PreH14 : (n <= 50000)) (PreH15 : (0 <= left)) (PreH16 : ((-1) <= right)) (PreH17 : (right < n)) (PreH18 : (((@Zlength Point) (pts_l)) = n)) (PreH19 : (points_in_bound pts_l )) (PreH20 : (point_in_bound (point_mk (gx) (gy)) )) (PreH21 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH22 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_l left right )),
  (PointArray.full pts n pts_out )
  **  ((( &( "p" ) )) # Int  |-> retval)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
|--
  “ (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_out (retval + 1 ) right ) ”
) \/
(
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (left: Z) (right: Z) (gx: Z) (gy: Z) (retval: Z) (pts_out: (@list Point))  (PreH1 : (gy <= INT_MAX)) (PreH2 : (gx <= INT_MAX)) (PreH3 : (right <= INT_MAX)) (PreH4 : (left <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (retval <= INT_MAX)) (PreH7 : (gy >= INT_MIN)) (PreH8 : (gx >= INT_MIN)) (PreH9 : (right >= INT_MIN)) (PreH10 : (left >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (retval >= INT_MIN)) (PreH13 : (retval < right)) (PreH14 : (retval <= left)) (PreH15 : (left <= retval)) (PreH16 : (retval <= right)) (PreH17 : (((@Zlength Point) (pts_out)) = n)) (PreH18 : (points_in_bound pts_out )) (PreH19 : (leftmost (point_mk (gx) (gy)) pts_out )) (PreH20 : (point_permutation pts_l pts_out )) (PreH21 : (point_same_outside_range pts_l pts_out left right )) (PreH22 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_out left right )) (PreH23 : (point_polar_partitioned_at (point_mk (gx) (gy)) pts_out left right retval )) (PreH24 : (left < right)) (PreH25 : (0 <= n)) (PreH26 : (n <= 50000)) (PreH27 : (0 <= left)) (PreH28 : ((-1) <= right)) (PreH29 : (right < n)) (PreH30 : (((@Zlength Point) (pts_l)) = n)) (PreH31 : (points_in_bound pts_l )) (PreH32 : (point_in_bound (point_mk (gx) (gy)) )) (PreH33 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH34 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_l left right )),
  (PointArray.full pts n pts_out )
  **  ((( &( "p" ) )) # Int  |-> retval)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
|--
  “ (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_out (retval + 1 ) right ) ”
).

Definition quicksort_polar_points_partial_solve_wit_4_pure_split_goal_1 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (left: Z) (right: Z) (gx: Z) (gy: Z) (retval: Z) (pts_out: (@list Point))  (PreH1 : (gy <= INT_MAX)) (PreH2 : (gx <= INT_MAX)) (PreH3 : (right <= INT_MAX)) (PreH4 : (left <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (retval <= INT_MAX)) (PreH7 : (gy >= INT_MIN)) (PreH8 : (gx >= INT_MIN)) (PreH9 : (right >= INT_MIN)) (PreH10 : (left >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (retval >= INT_MIN)) (PreH13 : (retval < right)) (PreH14 : (retval <= left)) (PreH15 : (left <= retval)) (PreH16 : (retval <= right)) (PreH17 : (((@Zlength Point) (pts_out)) = n)) (PreH18 : (points_in_bound pts_out )) (PreH19 : (leftmost (point_mk (gx) (gy)) pts_out )) (PreH20 : (point_permutation pts_l pts_out )) (PreH21 : (point_same_outside_range pts_l pts_out left right )) (PreH22 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_out left right )) (PreH23 : (point_polar_partitioned_at (point_mk (gx) (gy)) pts_out left right retval )) (PreH24 : (left < right)) (PreH25 : (0 <= n)) (PreH26 : (n <= 50000)) (PreH27 : (0 <= left)) (PreH28 : ((-1) <= right)) (PreH29 : (right < n)) (PreH30 : (((@Zlength Point) (pts_l)) = n)) (PreH31 : (points_in_bound pts_l )) (PreH32 : (point_in_bound (point_mk (gx) (gy)) )) (PreH33 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH34 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_l left right )),
  (PointArray.full pts n pts_out )
  **  ((( &( "p" ) )) # Int  |-> retval)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "gy" ) )) # Int  |-> gy)
|--
  “ (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_out (retval + 1 ) right ) ”
.

Definition quicksort_polar_points_partial_solve_wit_4_aux :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (left: Z) (right: Z) (gx: Z) (gy: Z) (retval: Z) (pts_out: (@list Point))  (PreH1 : (retval < right)) (PreH2 : (retval <= left)) (PreH3 : (left <= retval)) (PreH4 : (retval <= right)) (PreH5 : (((@Zlength Point) (pts_out)) = n)) (PreH6 : (points_in_bound pts_out )) (PreH7 : (leftmost (point_mk (gx) (gy)) pts_out )) (PreH8 : (point_permutation pts_l pts_out )) (PreH9 : (point_same_outside_range pts_l pts_out left right )) (PreH10 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_out left right )) (PreH11 : (point_polar_partitioned_at (point_mk (gx) (gy)) pts_out left right retval )) (PreH12 : (left < right)) (PreH13 : (0 <= n)) (PreH14 : (n <= 50000)) (PreH15 : (0 <= left)) (PreH16 : ((-1) <= right)) (PreH17 : (right < n)) (PreH18 : (((@Zlength Point) (pts_l)) = n)) (PreH19 : (points_in_bound pts_l )) (PreH20 : (point_in_bound (point_mk (gx) (gy)) )) (PreH21 : (leftmost (point_mk (gx) (gy)) pts_l )) (PreH22 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_l left right )),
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
  &&  “ (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_out (retval + 1 ) right ) ”
  &&  “ (retval < right) ”
  &&  “ (retval <= left) ”
  &&  “ (left <= retval) ”
  &&  “ (retval <= right) ”
  &&  “ (((@Zlength Point) (pts_out)) = n) ”
  &&  “ (points_in_bound pts_out ) ”
  &&  “ (leftmost (point_mk (gx) (gy)) pts_out ) ”
  &&  “ (point_permutation pts_l pts_out ) ”
  &&  “ (point_same_outside_range pts_l pts_out left right ) ”
  &&  “ (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_out left right ) ”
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
  &&  “ (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_l left right ) ”
  &&  (PointArray.full pts n pts_out )
.

Definition quicksort_polar_points_partial_solve_wit_4 := quicksort_polar_points_partial_solve_wit_4_pure -> quicksort_polar_points_partial_solve_wit_4_aux.

(*----- Function dedup_points_and_find_leftmost -----*)

Definition dedup_points_and_find_leftmost_safety_wit_1 :=
forall (pts_l: (@list Point)) (pivot0: Z) (pts: Z) (n: Z) (pivot_idx: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 50000)) (PreH3 : (((@Zlength Point) (pts_l)) = n)) (PreH4 : (0 <= pivot0)) (PreH5 : (pivot0 < n)) (PreH6 : (points_in_bound pts_l )),
  ((( &( "unique_n" ) )) # Int  |->_)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pivot_idx" ) )) # Ptr  |-> pivot_idx)
  **  (PointArray.full pts n pts_l )
  **  ((pivot_idx) # Int  |-> pivot0)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition dedup_points_and_find_leftmost_safety_wit_2 :=
forall (pts_l: (@list Point)) (pivot0: Z) (pts: Z) (n: Z) (pivot_idx: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 50000)) (PreH3 : (((@Zlength Point) (pts_l)) = n)) (PreH4 : (0 <= pivot0)) (PreH5 : (pivot0 < n)) (PreH6 : (points_in_bound pts_l )),
  ((( &( "read" ) )) # Int  |->_)
  **  ((( &( "unique_n" ) )) # Int  |-> 0)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pivot_idx" ) )) # Ptr  |-> pivot_idx)
  **  (PointArray.full pts n pts_l )
  **  ((pivot_idx) # Int  |-> pivot0)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition dedup_points_and_find_leftmost_safety_wit_3 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (pivot_idx: Z) (pts_cur: (@list Point)) (pivot_cur: Z) (read: Z) (unique_n: Z)  (PreH1 : (read < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (((@Zlength Point) (pts_l)) = n)) (PreH5 : (((@Zlength Point) (pts_cur)) = n)) (PreH6 : (0 <= read)) (PreH7 : (read <= n)) (PreH8 : (0 <= unique_n)) (PreH9 : (unique_n <= read)) (PreH10 : (0 <= pivot_cur)) (PreH11 : (pivot_cur < n)) (PreH12 : (points_in_bound pts_cur )) (PreH13 : (point_dedup_scan_inv pts_l pts_cur read unique_n pivot_cur )),
  ((( &( "duplicate" ) )) # Int  |->_)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pivot_idx" ) )) # Ptr  |-> pivot_idx)
  **  ((( &( "read" ) )) # Int  |-> read)
  **  ((( &( "unique_n" ) )) # Int  |-> unique_n)
  **  (PointArray.full pts n pts_cur )
  **  ((pivot_idx) # Int  |-> pivot_cur)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition dedup_points_and_find_leftmost_safety_wit_4 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (pivot_idx: Z) (pts_cur: (@list Point)) (pivot_cur: Z) (read: Z) (unique_n: Z)  (PreH1 : (read < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (((@Zlength Point) (pts_l)) = n)) (PreH5 : (((@Zlength Point) (pts_cur)) = n)) (PreH6 : (0 <= read)) (PreH7 : (read <= n)) (PreH8 : (0 <= unique_n)) (PreH9 : (unique_n <= read)) (PreH10 : (0 <= pivot_cur)) (PreH11 : (pivot_cur < n)) (PreH12 : (points_in_bound pts_cur )) (PreH13 : (point_dedup_scan_inv pts_l pts_cur read unique_n pivot_cur )),
  ((( &( "scan" ) )) # Int  |->_)
  **  ((( &( "duplicate" ) )) # Int  |-> 0)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pivot_idx" ) )) # Ptr  |-> pivot_idx)
  **  ((( &( "read" ) )) # Int  |-> read)
  **  ((( &( "unique_n" ) )) # Int  |-> unique_n)
  **  (PointArray.full pts n pts_cur )
  **  ((pivot_idx) # Int  |-> pivot_cur)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition dedup_points_and_find_leftmost_safety_wit_5 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (pivot_idx: Z) (pts_cur: (@list Point)) (pivot_cur: Z) (read: Z) (scan: Z) (unique_n: Z) (duplicate: Z)  `(Inhabited Point) (PreH1 : ((point_y ((Znth scan pts_cur inhabitant))) = (point_y ((Znth read pts_cur inhabitant))))) (PreH2 : ((point_x ((Znth scan pts_cur inhabitant))) = (point_x ((Znth read pts_cur inhabitant))))) (PreH3 : (scan < unique_n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (((@Zlength Point) (pts_l)) = n)) (PreH7 : (((@Zlength Point) (pts_cur)) = n)) (PreH8 : (0 <= read)) (PreH9 : (read < n)) (PreH10 : (0 <= scan)) (PreH11 : (scan <= unique_n)) (PreH12 : (0 <= unique_n)) (PreH13 : (unique_n <= read)) (PreH14 : (0 <= pivot_cur)) (PreH15 : (pivot_cur < n)) (PreH16 : (points_in_bound pts_cur )) (PreH17 : (point_dedup_scan_inv pts_l pts_cur read unique_n pivot_cur )) (PreH18 : (point_dedup_inner_scan_inv pts_cur unique_n read scan duplicate )),
  (PointArray.full pts n pts_cur )
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pivot_idx" ) )) # Ptr  |-> pivot_idx)
  **  ((( &( "read" ) )) # Int  |-> read)
  **  ((( &( "scan" ) )) # Int  |-> scan)
  **  ((( &( "unique_n" ) )) # Int  |-> unique_n)
  **  ((( &( "duplicate" ) )) # Int  |-> duplicate)
  **  ((pivot_idx) # Int  |-> pivot_cur)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition dedup_points_and_find_leftmost_safety_wit_6 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (pivot_idx: Z) (pts_cur: (@list Point)) (pivot_cur: Z) (read: Z) (scan: Z) (unique_n: Z) (duplicate: Z)  `(Inhabited Point) (PreH1 : ((point_x ((Znth scan pts_cur inhabitant))) <> (point_x ((Znth read pts_cur inhabitant))))) (PreH2 : (scan < unique_n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (((@Zlength Point) (pts_l)) = n)) (PreH6 : (((@Zlength Point) (pts_cur)) = n)) (PreH7 : (0 <= read)) (PreH8 : (read < n)) (PreH9 : (0 <= scan)) (PreH10 : (scan <= unique_n)) (PreH11 : (0 <= unique_n)) (PreH12 : (unique_n <= read)) (PreH13 : (0 <= pivot_cur)) (PreH14 : (pivot_cur < n)) (PreH15 : (points_in_bound pts_cur )) (PreH16 : (point_dedup_scan_inv pts_l pts_cur read unique_n pivot_cur )) (PreH17 : (point_dedup_inner_scan_inv pts_cur unique_n read scan duplicate )),
  (PointArray.full pts n pts_cur )
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pivot_idx" ) )) # Ptr  |-> pivot_idx)
  **  ((( &( "read" ) )) # Int  |-> read)
  **  ((( &( "scan" ) )) # Int  |-> scan)
  **  ((( &( "unique_n" ) )) # Int  |-> unique_n)
  **  ((( &( "duplicate" ) )) # Int  |-> duplicate)
  **  ((pivot_idx) # Int  |-> pivot_cur)
|--
  “ ((scan + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (scan + 1 )) ”
.

Definition dedup_points_and_find_leftmost_safety_wit_7 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (pivot_idx: Z) (pts_cur: (@list Point)) (pivot_cur: Z) (read: Z) (scan: Z) (unique_n: Z) (duplicate: Z)  `(Inhabited Point) (PreH1 : ((point_x ((Znth scan pts_cur inhabitant))) <> (point_x ((Znth read pts_cur inhabitant))))) (PreH2 : (scan < unique_n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (((@Zlength Point) (pts_l)) = n)) (PreH6 : (((@Zlength Point) (pts_cur)) = n)) (PreH7 : (0 <= read)) (PreH8 : (read < n)) (PreH9 : (0 <= scan)) (PreH10 : (scan <= unique_n)) (PreH11 : (0 <= unique_n)) (PreH12 : (unique_n <= read)) (PreH13 : (0 <= pivot_cur)) (PreH14 : (pivot_cur < n)) (PreH15 : (points_in_bound pts_cur )) (PreH16 : (point_dedup_scan_inv pts_l pts_cur read unique_n pivot_cur )) (PreH17 : (point_dedup_inner_scan_inv pts_cur unique_n read scan duplicate )),
  (PointArray.full pts n pts_cur )
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pivot_idx" ) )) # Ptr  |-> pivot_idx)
  **  ((( &( "read" ) )) # Int  |-> read)
  **  ((( &( "scan" ) )) # Int  |-> scan)
  **  ((( &( "unique_n" ) )) # Int  |-> unique_n)
  **  ((( &( "duplicate" ) )) # Int  |-> duplicate)
  **  ((pivot_idx) # Int  |-> pivot_cur)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition dedup_points_and_find_leftmost_safety_wit_8 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (pivot_idx: Z) (pts_cur: (@list Point)) (pivot_cur: Z) (read: Z) (scan: Z) (unique_n: Z) (duplicate: Z)  `(Inhabited Point) (PreH1 : ((point_y ((Znth scan pts_cur inhabitant))) <> (point_y ((Znth read pts_cur inhabitant))))) (PreH2 : ((point_x ((Znth scan pts_cur inhabitant))) = (point_x ((Znth read pts_cur inhabitant))))) (PreH3 : (scan < unique_n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (((@Zlength Point) (pts_l)) = n)) (PreH7 : (((@Zlength Point) (pts_cur)) = n)) (PreH8 : (0 <= read)) (PreH9 : (read < n)) (PreH10 : (0 <= scan)) (PreH11 : (scan <= unique_n)) (PreH12 : (0 <= unique_n)) (PreH13 : (unique_n <= read)) (PreH14 : (0 <= pivot_cur)) (PreH15 : (pivot_cur < n)) (PreH16 : (points_in_bound pts_cur )) (PreH17 : (point_dedup_scan_inv pts_l pts_cur read unique_n pivot_cur )) (PreH18 : (point_dedup_inner_scan_inv pts_cur unique_n read scan duplicate )),
  (PointArray.full pts n pts_cur )
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pivot_idx" ) )) # Ptr  |-> pivot_idx)
  **  ((( &( "read" ) )) # Int  |-> read)
  **  ((( &( "scan" ) )) # Int  |-> scan)
  **  ((( &( "unique_n" ) )) # Int  |-> unique_n)
  **  ((( &( "duplicate" ) )) # Int  |-> duplicate)
  **  ((pivot_idx) # Int  |-> pivot_cur)
|--
  “ ((scan + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (scan + 1 )) ”
.

Definition dedup_points_and_find_leftmost_safety_wit_9 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (pivot_idx: Z) (pts_cur: (@list Point)) (pivot_cur: Z) (read: Z) (scan: Z) (unique_n: Z) (duplicate: Z)  `(Inhabited Point) (PreH1 : ((point_y ((Znth scan pts_cur inhabitant))) <> (point_y ((Znth read pts_cur inhabitant))))) (PreH2 : ((point_x ((Znth scan pts_cur inhabitant))) = (point_x ((Znth read pts_cur inhabitant))))) (PreH3 : (scan < unique_n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (((@Zlength Point) (pts_l)) = n)) (PreH7 : (((@Zlength Point) (pts_cur)) = n)) (PreH8 : (0 <= read)) (PreH9 : (read < n)) (PreH10 : (0 <= scan)) (PreH11 : (scan <= unique_n)) (PreH12 : (0 <= unique_n)) (PreH13 : (unique_n <= read)) (PreH14 : (0 <= pivot_cur)) (PreH15 : (pivot_cur < n)) (PreH16 : (points_in_bound pts_cur )) (PreH17 : (point_dedup_scan_inv pts_l pts_cur read unique_n pivot_cur )) (PreH18 : (point_dedup_inner_scan_inv pts_cur unique_n read scan duplicate )),
  (PointArray.full pts n pts_cur )
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pivot_idx" ) )) # Ptr  |-> pivot_idx)
  **  ((( &( "read" ) )) # Int  |-> read)
  **  ((( &( "scan" ) )) # Int  |-> scan)
  **  ((( &( "unique_n" ) )) # Int  |-> unique_n)
  **  ((( &( "duplicate" ) )) # Int  |-> duplicate)
  **  ((pivot_idx) # Int  |-> pivot_cur)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition dedup_points_and_find_leftmost_safety_wit_10 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (pivot_idx: Z) (pts_cur: (@list Point)) (pivot_cur: Z) (read: Z) (unique_n: Z) (duplicate_p_v: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 50000)) (PreH3 : (((@Zlength Point) (pts_l)) = n)) (PreH4 : (((@Zlength Point) (pts_cur)) = n)) (PreH5 : (0 <= read)) (PreH6 : (read < n)) (PreH7 : (0 <= unique_n)) (PreH8 : (unique_n <= read)) (PreH9 : (0 <= pivot_cur)) (PreH10 : (pivot_cur < n)) (PreH11 : (points_in_bound pts_cur )) (PreH12 : (point_permutation pts_l pts_cur )) (PreH13 : (point_no_dup_prefix pts_cur (unique_n + 1 ) )) (PreH14 : (point_prefix_represents_range pts_cur (unique_n + 1 ) (unique_n + 1 ) (read + 1 ) )) (PreH15 : (unique_n = 0)),
  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pivot_idx" ) )) # Ptr  |-> pivot_idx)
  **  ((( &( "read" ) )) # Int  |-> read)
  **  ((( &( "unique_n" ) )) # Int  |-> unique_n)
  **  ((( &( "duplicate" ) )) # Int  |-> duplicate_p_v)
  **  (PointArray.full pts n pts_cur )
  **  ((pivot_idx) # Int  |-> pivot_cur)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition dedup_points_and_find_leftmost_safety_wit_11 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (pivot_idx: Z) (pts_cur: (@list Point)) (pivot_cur: Z) (read: Z) (unique_n: Z) (duplicate_p_v: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 50000)) (PreH3 : (((@Zlength Point) (pts_l)) = n)) (PreH4 : (((@Zlength Point) (pts_cur)) = n)) (PreH5 : (0 <= read)) (PreH6 : (read < n)) (PreH7 : (0 <= unique_n)) (PreH8 : (unique_n <= read)) (PreH9 : (0 <= pivot_cur)) (PreH10 : (pivot_cur < n)) (PreH11 : (points_in_bound pts_cur )) (PreH12 : (point_permutation pts_l pts_cur )) (PreH13 : (point_no_dup_prefix pts_cur (unique_n + 1 ) )) (PreH14 : (point_prefix_represents_range pts_cur (unique_n + 1 ) (unique_n + 1 ) (read + 1 ) )) (PreH15 : (point_leftmost_prefix pts_cur pivot_cur unique_n )),
  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pivot_idx" ) )) # Ptr  |-> pivot_idx)
  **  ((( &( "read" ) )) # Int  |-> read)
  **  ((( &( "unique_n" ) )) # Int  |-> unique_n)
  **  ((( &( "duplicate" ) )) # Int  |-> duplicate_p_v)
  **  (PointArray.full pts n pts_cur )
  **  ((pivot_idx) # Int  |-> pivot_cur)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition dedup_points_and_find_leftmost_safety_wit_12 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (pivot_idx: Z) (pts_cur: (@list Point)) (pivot_cur: Z) (read: Z) (unique_n: Z) (duplicate_p_v: Z)  (PreH1 : (unique_n <> 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (((@Zlength Point) (pts_l)) = n)) (PreH5 : (((@Zlength Point) (pts_cur)) = n)) (PreH6 : (0 <= read)) (PreH7 : (read < n)) (PreH8 : (0 <= unique_n)) (PreH9 : (unique_n <= read)) (PreH10 : (0 <= pivot_cur)) (PreH11 : (pivot_cur < n)) (PreH12 : (points_in_bound pts_cur )) (PreH13 : (point_permutation pts_l pts_cur )) (PreH14 : (point_no_dup_prefix pts_cur (unique_n + 1 ) )) (PreH15 : (point_prefix_represents_range pts_cur (unique_n + 1 ) (unique_n + 1 ) (read + 1 ) )) (PreH16 : (unique_n = 0)),
  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pivot_idx" ) )) # Ptr  |-> pivot_idx)
  **  ((( &( "read" ) )) # Int  |-> read)
  **  ((( &( "unique_n" ) )) # Int  |-> unique_n)
  **  ((( &( "duplicate" ) )) # Int  |-> duplicate_p_v)
  **  (PointArray.full pts n pts_cur )
  **  ((pivot_idx) # Int  |-> pivot_cur)
|--
  “ False ”
.

Definition dedup_points_and_find_leftmost_safety_wit_13 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (pivot_idx: Z) (pts_cur: (@list Point)) (pivot_cur: Z) (read: Z) (unique_n: Z) (duplicate_p_v: Z) (retval: Z)  `(Inhabited Point) (PreH1 : (retval = (point_cmp_leftdown ((point_mk ((point_x ((Znth unique_n pts_cur inhabitant)))) ((point_y ((Znth unique_n pts_cur inhabitant)))))) ((point_mk ((point_x ((Znth pivot_cur pts_cur inhabitant)))) ((point_y ((Znth pivot_cur pts_cur inhabitant))))))))) (PreH2 : (unique_n <> 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (((@Zlength Point) (pts_l)) = n)) (PreH6 : (((@Zlength Point) (pts_cur)) = n)) (PreH7 : (0 <= read)) (PreH8 : (read < n)) (PreH9 : (0 <= unique_n)) (PreH10 : (unique_n <= read)) (PreH11 : (0 <= pivot_cur)) (PreH12 : (pivot_cur < n)) (PreH13 : (points_in_bound pts_cur )) (PreH14 : (point_permutation pts_l pts_cur )) (PreH15 : (point_no_dup_prefix pts_cur (unique_n + 1 ) )) (PreH16 : (point_prefix_represents_range pts_cur (unique_n + 1 ) (unique_n + 1 ) (read + 1 ) )) (PreH17 : (point_leftmost_prefix pts_cur pivot_cur unique_n )),
  (PointArray.full pts n pts_cur )
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pivot_idx" ) )) # Ptr  |-> pivot_idx)
  **  ((( &( "read" ) )) # Int  |-> read)
  **  ((( &( "unique_n" ) )) # Int  |-> unique_n)
  **  ((( &( "duplicate" ) )) # Int  |-> duplicate_p_v)
  **  ((pivot_idx) # Int  |-> pivot_cur)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition dedup_points_and_find_leftmost_safety_wit_14 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (pivot_idx: Z) (pts_cur: (@list Point)) (pivot_cur: Z) (read: Z) (unique_n: Z) (duplicate_p_v: Z)  (PreH1 : (unique_n = 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (((@Zlength Point) (pts_l)) = n)) (PreH5 : (((@Zlength Point) (pts_cur)) = n)) (PreH6 : (0 <= read)) (PreH7 : (read < n)) (PreH8 : (0 <= unique_n)) (PreH9 : (unique_n <= read)) (PreH10 : (0 <= pivot_cur)) (PreH11 : (pivot_cur < n)) (PreH12 : (points_in_bound pts_cur )) (PreH13 : (point_permutation pts_l pts_cur )) (PreH14 : (point_no_dup_prefix pts_cur (unique_n + 1 ) )) (PreH15 : (point_prefix_represents_range pts_cur (unique_n + 1 ) (unique_n + 1 ) (read + 1 ) )) (PreH16 : (point_leftmost_prefix pts_cur pivot_cur unique_n )),
  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pivot_idx" ) )) # Ptr  |-> pivot_idx)
  **  ((( &( "read" ) )) # Int  |-> read)
  **  ((( &( "unique_n" ) )) # Int  |-> unique_n)
  **  ((( &( "duplicate" ) )) # Int  |-> duplicate_p_v)
  **  (PointArray.full pts n pts_cur )
  **  ((pivot_idx) # Int  |-> unique_n)
|--
  “ ((unique_n + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (unique_n + 1 )) ”
.

Definition dedup_points_and_find_leftmost_safety_wit_15 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (pivot_idx: Z) (pts_cur: (@list Point)) (pivot_cur: Z) (read: Z) (unique_n: Z) (duplicate_p_v: Z)  (PreH1 : (unique_n = 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (((@Zlength Point) (pts_l)) = n)) (PreH5 : (((@Zlength Point) (pts_cur)) = n)) (PreH6 : (0 <= read)) (PreH7 : (read < n)) (PreH8 : (0 <= unique_n)) (PreH9 : (unique_n <= read)) (PreH10 : (0 <= pivot_cur)) (PreH11 : (pivot_cur < n)) (PreH12 : (points_in_bound pts_cur )) (PreH13 : (point_permutation pts_l pts_cur )) (PreH14 : (point_no_dup_prefix pts_cur (unique_n + 1 ) )) (PreH15 : (point_prefix_represents_range pts_cur (unique_n + 1 ) (unique_n + 1 ) (read + 1 ) )) (PreH16 : (point_leftmost_prefix pts_cur pivot_cur unique_n )),
  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pivot_idx" ) )) # Ptr  |-> pivot_idx)
  **  ((( &( "read" ) )) # Int  |-> read)
  **  ((( &( "unique_n" ) )) # Int  |-> unique_n)
  **  ((( &( "duplicate" ) )) # Int  |-> duplicate_p_v)
  **  (PointArray.full pts n pts_cur )
  **  ((pivot_idx) # Int  |-> unique_n)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition dedup_points_and_find_leftmost_safety_wit_16 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (pivot_idx: Z) (pts_cur: (@list Point)) (pivot_cur: Z) (read: Z) (unique_n: Z) (duplicate_p_v: Z)  (PreH1 : (unique_n = 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (((@Zlength Point) (pts_l)) = n)) (PreH5 : (((@Zlength Point) (pts_cur)) = n)) (PreH6 : (0 <= read)) (PreH7 : (read < n)) (PreH8 : (0 <= unique_n)) (PreH9 : (unique_n <= read)) (PreH10 : (0 <= pivot_cur)) (PreH11 : (pivot_cur < n)) (PreH12 : (points_in_bound pts_cur )) (PreH13 : (point_permutation pts_l pts_cur )) (PreH14 : (point_no_dup_prefix pts_cur (unique_n + 1 ) )) (PreH15 : (point_prefix_represents_range pts_cur (unique_n + 1 ) (unique_n + 1 ) (read + 1 ) )) (PreH16 : (unique_n = 0)),
  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pivot_idx" ) )) # Ptr  |-> pivot_idx)
  **  ((( &( "read" ) )) # Int  |-> read)
  **  ((( &( "unique_n" ) )) # Int  |-> unique_n)
  **  ((( &( "duplicate" ) )) # Int  |-> duplicate_p_v)
  **  (PointArray.full pts n pts_cur )
  **  ((pivot_idx) # Int  |-> unique_n)
|--
  “ ((unique_n + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (unique_n + 1 )) ”
.

Definition dedup_points_and_find_leftmost_safety_wit_17 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (pivot_idx: Z) (pts_cur: (@list Point)) (pivot_cur: Z) (read: Z) (unique_n: Z) (duplicate_p_v: Z)  (PreH1 : (unique_n = 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (((@Zlength Point) (pts_l)) = n)) (PreH5 : (((@Zlength Point) (pts_cur)) = n)) (PreH6 : (0 <= read)) (PreH7 : (read < n)) (PreH8 : (0 <= unique_n)) (PreH9 : (unique_n <= read)) (PreH10 : (0 <= pivot_cur)) (PreH11 : (pivot_cur < n)) (PreH12 : (points_in_bound pts_cur )) (PreH13 : (point_permutation pts_l pts_cur )) (PreH14 : (point_no_dup_prefix pts_cur (unique_n + 1 ) )) (PreH15 : (point_prefix_represents_range pts_cur (unique_n + 1 ) (unique_n + 1 ) (read + 1 ) )) (PreH16 : (unique_n = 0)),
  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pivot_idx" ) )) # Ptr  |-> pivot_idx)
  **  ((( &( "read" ) )) # Int  |-> read)
  **  ((( &( "unique_n" ) )) # Int  |-> unique_n)
  **  ((( &( "duplicate" ) )) # Int  |-> duplicate_p_v)
  **  (PointArray.full pts n pts_cur )
  **  ((pivot_idx) # Int  |-> unique_n)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition dedup_points_and_find_leftmost_safety_wit_18 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (pivot_idx: Z) (pts_cur: (@list Point)) (pivot_cur: Z) (read: Z) (unique_n: Z) (duplicate_p_v: Z) (retval: Z)  `(Inhabited Point) (PreH1 : (retval < 0)) (PreH2 : (retval = (point_cmp_leftdown ((point_mk ((point_x ((Znth unique_n pts_cur inhabitant)))) ((point_y ((Znth unique_n pts_cur inhabitant)))))) ((point_mk ((point_x ((Znth pivot_cur pts_cur inhabitant)))) ((point_y ((Znth pivot_cur pts_cur inhabitant))))))))) (PreH3 : (unique_n <> 0)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (((@Zlength Point) (pts_l)) = n)) (PreH7 : (((@Zlength Point) (pts_cur)) = n)) (PreH8 : (0 <= read)) (PreH9 : (read < n)) (PreH10 : (0 <= unique_n)) (PreH11 : (unique_n <= read)) (PreH12 : (0 <= pivot_cur)) (PreH13 : (pivot_cur < n)) (PreH14 : (points_in_bound pts_cur )) (PreH15 : (point_permutation pts_l pts_cur )) (PreH16 : (point_no_dup_prefix pts_cur (unique_n + 1 ) )) (PreH17 : (point_prefix_represents_range pts_cur (unique_n + 1 ) (unique_n + 1 ) (read + 1 ) )) (PreH18 : (point_leftmost_prefix pts_cur pivot_cur unique_n )),
  (PointArray.full pts n pts_cur )
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pivot_idx" ) )) # Ptr  |-> pivot_idx)
  **  ((( &( "read" ) )) # Int  |-> read)
  **  ((( &( "unique_n" ) )) # Int  |-> unique_n)
  **  ((( &( "duplicate" ) )) # Int  |-> duplicate_p_v)
  **  ((pivot_idx) # Int  |-> unique_n)
|--
  “ ((unique_n + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (unique_n + 1 )) ”
.

Definition dedup_points_and_find_leftmost_safety_wit_19 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (pivot_idx: Z) (pts_cur: (@list Point)) (pivot_cur: Z) (read: Z) (unique_n: Z) (duplicate_p_v: Z) (retval: Z)  `(Inhabited Point) (PreH1 : (retval < 0)) (PreH2 : (retval = (point_cmp_leftdown ((point_mk ((point_x ((Znth unique_n pts_cur inhabitant)))) ((point_y ((Znth unique_n pts_cur inhabitant)))))) ((point_mk ((point_x ((Znth pivot_cur pts_cur inhabitant)))) ((point_y ((Znth pivot_cur pts_cur inhabitant))))))))) (PreH3 : (unique_n <> 0)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (((@Zlength Point) (pts_l)) = n)) (PreH7 : (((@Zlength Point) (pts_cur)) = n)) (PreH8 : (0 <= read)) (PreH9 : (read < n)) (PreH10 : (0 <= unique_n)) (PreH11 : (unique_n <= read)) (PreH12 : (0 <= pivot_cur)) (PreH13 : (pivot_cur < n)) (PreH14 : (points_in_bound pts_cur )) (PreH15 : (point_permutation pts_l pts_cur )) (PreH16 : (point_no_dup_prefix pts_cur (unique_n + 1 ) )) (PreH17 : (point_prefix_represents_range pts_cur (unique_n + 1 ) (unique_n + 1 ) (read + 1 ) )) (PreH18 : (point_leftmost_prefix pts_cur pivot_cur unique_n )),
  (PointArray.full pts n pts_cur )
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pivot_idx" ) )) # Ptr  |-> pivot_idx)
  **  ((( &( "read" ) )) # Int  |-> read)
  **  ((( &( "unique_n" ) )) # Int  |-> unique_n)
  **  ((( &( "duplicate" ) )) # Int  |-> duplicate_p_v)
  **  ((pivot_idx) # Int  |-> unique_n)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition dedup_points_and_find_leftmost_safety_wit_20 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (pivot_idx: Z) (pts_cur: (@list Point)) (pivot_cur: Z) (read: Z) (unique_n: Z) (duplicate_p_v: Z) (retval: Z)  `(Inhabited Point) (PreH1 : (retval >= 0)) (PreH2 : (retval = (point_cmp_leftdown ((point_mk ((point_x ((Znth unique_n pts_cur inhabitant)))) ((point_y ((Znth unique_n pts_cur inhabitant)))))) ((point_mk ((point_x ((Znth pivot_cur pts_cur inhabitant)))) ((point_y ((Znth pivot_cur pts_cur inhabitant))))))))) (PreH3 : (unique_n <> 0)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (((@Zlength Point) (pts_l)) = n)) (PreH7 : (((@Zlength Point) (pts_cur)) = n)) (PreH8 : (0 <= read)) (PreH9 : (read < n)) (PreH10 : (0 <= unique_n)) (PreH11 : (unique_n <= read)) (PreH12 : (0 <= pivot_cur)) (PreH13 : (pivot_cur < n)) (PreH14 : (points_in_bound pts_cur )) (PreH15 : (point_permutation pts_l pts_cur )) (PreH16 : (point_no_dup_prefix pts_cur (unique_n + 1 ) )) (PreH17 : (point_prefix_represents_range pts_cur (unique_n + 1 ) (unique_n + 1 ) (read + 1 ) )) (PreH18 : (point_leftmost_prefix pts_cur pivot_cur unique_n )),
  (PointArray.full pts n pts_cur )
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pivot_idx" ) )) # Ptr  |-> pivot_idx)
  **  ((( &( "read" ) )) # Int  |-> read)
  **  ((( &( "unique_n" ) )) # Int  |-> unique_n)
  **  ((( &( "duplicate" ) )) # Int  |-> duplicate_p_v)
  **  ((pivot_idx) # Int  |-> pivot_cur)
|--
  “ ((unique_n + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (unique_n + 1 )) ”
.

Definition dedup_points_and_find_leftmost_safety_wit_21 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (pivot_idx: Z) (pts_cur: (@list Point)) (pivot_cur: Z) (read: Z) (unique_n: Z) (duplicate_p_v: Z) (retval: Z)  `(Inhabited Point) (PreH1 : (retval >= 0)) (PreH2 : (retval = (point_cmp_leftdown ((point_mk ((point_x ((Znth unique_n pts_cur inhabitant)))) ((point_y ((Znth unique_n pts_cur inhabitant)))))) ((point_mk ((point_x ((Znth pivot_cur pts_cur inhabitant)))) ((point_y ((Znth pivot_cur pts_cur inhabitant))))))))) (PreH3 : (unique_n <> 0)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (((@Zlength Point) (pts_l)) = n)) (PreH7 : (((@Zlength Point) (pts_cur)) = n)) (PreH8 : (0 <= read)) (PreH9 : (read < n)) (PreH10 : (0 <= unique_n)) (PreH11 : (unique_n <= read)) (PreH12 : (0 <= pivot_cur)) (PreH13 : (pivot_cur < n)) (PreH14 : (points_in_bound pts_cur )) (PreH15 : (point_permutation pts_l pts_cur )) (PreH16 : (point_no_dup_prefix pts_cur (unique_n + 1 ) )) (PreH17 : (point_prefix_represents_range pts_cur (unique_n + 1 ) (unique_n + 1 ) (read + 1 ) )) (PreH18 : (point_leftmost_prefix pts_cur pivot_cur unique_n )),
  (PointArray.full pts n pts_cur )
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pivot_idx" ) )) # Ptr  |-> pivot_idx)
  **  ((( &( "read" ) )) # Int  |-> read)
  **  ((( &( "unique_n" ) )) # Int  |-> unique_n)
  **  ((( &( "duplicate" ) )) # Int  |-> duplicate_p_v)
  **  ((pivot_idx) # Int  |-> pivot_cur)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition dedup_points_and_find_leftmost_safety_wit_22 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (pivot_idx: Z) (pts_cur: (@list Point)) (pivot_cur: Z) (read: Z) (unique_n: Z)  (PreH1 : (unique_n = 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (((@Zlength Point) (pts_l)) = n)) (PreH5 : (((@Zlength Point) (pts_cur)) = n)) (PreH6 : (0 <= read)) (PreH7 : (read < n)) (PreH8 : (0 <= unique_n)) (PreH9 : (unique_n <= read)) (PreH10 : (0 <= pivot_cur)) (PreH11 : (pivot_cur < n)) (PreH12 : (points_in_bound pts_cur )) (PreH13 : (point_permutation pts_l pts_cur )) (PreH14 : (point_no_dup_prefix pts_cur (unique_n + 1 ) )) (PreH15 : (point_prefix_represents_range pts_cur (unique_n + 1 ) (unique_n + 1 ) (read + 1 ) )) (PreH16 : (point_leftmost_prefix pts_cur pivot_cur unique_n )),
  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pivot_idx" ) )) # Ptr  |-> pivot_idx)
  **  ((( &( "read" ) )) # Int  |-> read)
  **  ((( &( "unique_n" ) )) # Int  |-> (unique_n + 1 ))
  **  (PointArray.full pts n pts_cur )
  **  ((pivot_idx) # Int  |-> unique_n)
|--
  “ ((read + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (read + 1 )) ”
.

Definition dedup_points_and_find_leftmost_safety_wit_23 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (pivot_idx: Z) (pts_cur: (@list Point)) (pivot_cur: Z) (read: Z) (unique_n: Z)  (PreH1 : (unique_n = 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (((@Zlength Point) (pts_l)) = n)) (PreH5 : (((@Zlength Point) (pts_cur)) = n)) (PreH6 : (0 <= read)) (PreH7 : (read < n)) (PreH8 : (0 <= unique_n)) (PreH9 : (unique_n <= read)) (PreH10 : (0 <= pivot_cur)) (PreH11 : (pivot_cur < n)) (PreH12 : (points_in_bound pts_cur )) (PreH13 : (point_permutation pts_l pts_cur )) (PreH14 : (point_no_dup_prefix pts_cur (unique_n + 1 ) )) (PreH15 : (point_prefix_represents_range pts_cur (unique_n + 1 ) (unique_n + 1 ) (read + 1 ) )) (PreH16 : (point_leftmost_prefix pts_cur pivot_cur unique_n )),
  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pivot_idx" ) )) # Ptr  |-> pivot_idx)
  **  ((( &( "read" ) )) # Int  |-> read)
  **  ((( &( "unique_n" ) )) # Int  |-> (unique_n + 1 ))
  **  (PointArray.full pts n pts_cur )
  **  ((pivot_idx) # Int  |-> unique_n)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition dedup_points_and_find_leftmost_safety_wit_24 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (pivot_idx: Z) (pts_cur: (@list Point)) (pivot_cur: Z) (read: Z) (unique_n: Z)  (PreH1 : (unique_n = 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (((@Zlength Point) (pts_l)) = n)) (PreH5 : (((@Zlength Point) (pts_cur)) = n)) (PreH6 : (0 <= read)) (PreH7 : (read < n)) (PreH8 : (0 <= unique_n)) (PreH9 : (unique_n <= read)) (PreH10 : (0 <= pivot_cur)) (PreH11 : (pivot_cur < n)) (PreH12 : (points_in_bound pts_cur )) (PreH13 : (point_permutation pts_l pts_cur )) (PreH14 : (point_no_dup_prefix pts_cur (unique_n + 1 ) )) (PreH15 : (point_prefix_represents_range pts_cur (unique_n + 1 ) (unique_n + 1 ) (read + 1 ) )) (PreH16 : (unique_n = 0)),
  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pivot_idx" ) )) # Ptr  |-> pivot_idx)
  **  ((( &( "read" ) )) # Int  |-> read)
  **  ((( &( "unique_n" ) )) # Int  |-> (unique_n + 1 ))
  **  (PointArray.full pts n pts_cur )
  **  ((pivot_idx) # Int  |-> unique_n)
|--
  “ ((read + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (read + 1 )) ”
.

Definition dedup_points_and_find_leftmost_safety_wit_25 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (pivot_idx: Z) (pts_cur: (@list Point)) (pivot_cur: Z) (read: Z) (unique_n: Z)  (PreH1 : (unique_n = 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (((@Zlength Point) (pts_l)) = n)) (PreH5 : (((@Zlength Point) (pts_cur)) = n)) (PreH6 : (0 <= read)) (PreH7 : (read < n)) (PreH8 : (0 <= unique_n)) (PreH9 : (unique_n <= read)) (PreH10 : (0 <= pivot_cur)) (PreH11 : (pivot_cur < n)) (PreH12 : (points_in_bound pts_cur )) (PreH13 : (point_permutation pts_l pts_cur )) (PreH14 : (point_no_dup_prefix pts_cur (unique_n + 1 ) )) (PreH15 : (point_prefix_represents_range pts_cur (unique_n + 1 ) (unique_n + 1 ) (read + 1 ) )) (PreH16 : (unique_n = 0)),
  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pivot_idx" ) )) # Ptr  |-> pivot_idx)
  **  ((( &( "read" ) )) # Int  |-> read)
  **  ((( &( "unique_n" ) )) # Int  |-> (unique_n + 1 ))
  **  (PointArray.full pts n pts_cur )
  **  ((pivot_idx) # Int  |-> unique_n)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition dedup_points_and_find_leftmost_safety_wit_26 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (pivot_idx: Z) (pts_cur: (@list Point)) (pivot_cur: Z) (read: Z) (unique_n: Z) (retval: Z)  `(Inhabited Point) (PreH1 : (retval < 0)) (PreH2 : (retval = (point_cmp_leftdown ((point_mk ((point_x ((Znth unique_n pts_cur inhabitant)))) ((point_y ((Znth unique_n pts_cur inhabitant)))))) ((point_mk ((point_x ((Znth pivot_cur pts_cur inhabitant)))) ((point_y ((Znth pivot_cur pts_cur inhabitant))))))))) (PreH3 : (unique_n <> 0)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (((@Zlength Point) (pts_l)) = n)) (PreH7 : (((@Zlength Point) (pts_cur)) = n)) (PreH8 : (0 <= read)) (PreH9 : (read < n)) (PreH10 : (0 <= unique_n)) (PreH11 : (unique_n <= read)) (PreH12 : (0 <= pivot_cur)) (PreH13 : (pivot_cur < n)) (PreH14 : (points_in_bound pts_cur )) (PreH15 : (point_permutation pts_l pts_cur )) (PreH16 : (point_no_dup_prefix pts_cur (unique_n + 1 ) )) (PreH17 : (point_prefix_represents_range pts_cur (unique_n + 1 ) (unique_n + 1 ) (read + 1 ) )) (PreH18 : (point_leftmost_prefix pts_cur pivot_cur unique_n )),
  (PointArray.full pts n pts_cur )
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pivot_idx" ) )) # Ptr  |-> pivot_idx)
  **  ((( &( "read" ) )) # Int  |-> read)
  **  ((( &( "unique_n" ) )) # Int  |-> (unique_n + 1 ))
  **  ((pivot_idx) # Int  |-> unique_n)
|--
  “ ((read + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (read + 1 )) ”
.

Definition dedup_points_and_find_leftmost_safety_wit_27 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (pivot_idx: Z) (pts_cur: (@list Point)) (pivot_cur: Z) (read: Z) (unique_n: Z) (retval: Z)  `(Inhabited Point) (PreH1 : (retval < 0)) (PreH2 : (retval = (point_cmp_leftdown ((point_mk ((point_x ((Znth unique_n pts_cur inhabitant)))) ((point_y ((Znth unique_n pts_cur inhabitant)))))) ((point_mk ((point_x ((Znth pivot_cur pts_cur inhabitant)))) ((point_y ((Znth pivot_cur pts_cur inhabitant))))))))) (PreH3 : (unique_n <> 0)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (((@Zlength Point) (pts_l)) = n)) (PreH7 : (((@Zlength Point) (pts_cur)) = n)) (PreH8 : (0 <= read)) (PreH9 : (read < n)) (PreH10 : (0 <= unique_n)) (PreH11 : (unique_n <= read)) (PreH12 : (0 <= pivot_cur)) (PreH13 : (pivot_cur < n)) (PreH14 : (points_in_bound pts_cur )) (PreH15 : (point_permutation pts_l pts_cur )) (PreH16 : (point_no_dup_prefix pts_cur (unique_n + 1 ) )) (PreH17 : (point_prefix_represents_range pts_cur (unique_n + 1 ) (unique_n + 1 ) (read + 1 ) )) (PreH18 : (point_leftmost_prefix pts_cur pivot_cur unique_n )),
  (PointArray.full pts n pts_cur )
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pivot_idx" ) )) # Ptr  |-> pivot_idx)
  **  ((( &( "read" ) )) # Int  |-> read)
  **  ((( &( "unique_n" ) )) # Int  |-> (unique_n + 1 ))
  **  ((pivot_idx) # Int  |-> unique_n)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition dedup_points_and_find_leftmost_safety_wit_28 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (pivot_idx: Z) (pts_cur: (@list Point)) (pivot_cur: Z) (read: Z) (unique_n: Z) (retval: Z)  `(Inhabited Point) (PreH1 : (retval >= 0)) (PreH2 : (retval = (point_cmp_leftdown ((point_mk ((point_x ((Znth unique_n pts_cur inhabitant)))) ((point_y ((Znth unique_n pts_cur inhabitant)))))) ((point_mk ((point_x ((Znth pivot_cur pts_cur inhabitant)))) ((point_y ((Znth pivot_cur pts_cur inhabitant))))))))) (PreH3 : (unique_n <> 0)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (((@Zlength Point) (pts_l)) = n)) (PreH7 : (((@Zlength Point) (pts_cur)) = n)) (PreH8 : (0 <= read)) (PreH9 : (read < n)) (PreH10 : (0 <= unique_n)) (PreH11 : (unique_n <= read)) (PreH12 : (0 <= pivot_cur)) (PreH13 : (pivot_cur < n)) (PreH14 : (points_in_bound pts_cur )) (PreH15 : (point_permutation pts_l pts_cur )) (PreH16 : (point_no_dup_prefix pts_cur (unique_n + 1 ) )) (PreH17 : (point_prefix_represents_range pts_cur (unique_n + 1 ) (unique_n + 1 ) (read + 1 ) )) (PreH18 : (point_leftmost_prefix pts_cur pivot_cur unique_n )),
  (PointArray.full pts n pts_cur )
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pivot_idx" ) )) # Ptr  |-> pivot_idx)
  **  ((( &( "read" ) )) # Int  |-> read)
  **  ((( &( "unique_n" ) )) # Int  |-> (unique_n + 1 ))
  **  ((pivot_idx) # Int  |-> pivot_cur)
|--
  “ ((read + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (read + 1 )) ”
.

Definition dedup_points_and_find_leftmost_safety_wit_29 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (pivot_idx: Z) (pts_cur: (@list Point)) (pivot_cur: Z) (read: Z) (unique_n: Z) (retval: Z)  `(Inhabited Point) (PreH1 : (retval >= 0)) (PreH2 : (retval = (point_cmp_leftdown ((point_mk ((point_x ((Znth unique_n pts_cur inhabitant)))) ((point_y ((Znth unique_n pts_cur inhabitant)))))) ((point_mk ((point_x ((Znth pivot_cur pts_cur inhabitant)))) ((point_y ((Znth pivot_cur pts_cur inhabitant))))))))) (PreH3 : (unique_n <> 0)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (((@Zlength Point) (pts_l)) = n)) (PreH7 : (((@Zlength Point) (pts_cur)) = n)) (PreH8 : (0 <= read)) (PreH9 : (read < n)) (PreH10 : (0 <= unique_n)) (PreH11 : (unique_n <= read)) (PreH12 : (0 <= pivot_cur)) (PreH13 : (pivot_cur < n)) (PreH14 : (points_in_bound pts_cur )) (PreH15 : (point_permutation pts_l pts_cur )) (PreH16 : (point_no_dup_prefix pts_cur (unique_n + 1 ) )) (PreH17 : (point_prefix_represents_range pts_cur (unique_n + 1 ) (unique_n + 1 ) (read + 1 ) )) (PreH18 : (point_leftmost_prefix pts_cur pivot_cur unique_n )),
  (PointArray.full pts n pts_cur )
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pivot_idx" ) )) # Ptr  |-> pivot_idx)
  **  ((( &( "read" ) )) # Int  |-> read)
  **  ((( &( "unique_n" ) )) # Int  |-> (unique_n + 1 ))
  **  ((pivot_idx) # Int  |-> pivot_cur)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition dedup_points_and_find_leftmost_safety_wit_30 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (pivot_idx: Z) (pts_cur: (@list Point)) (pivot_cur: Z) (read: Z) (scan: Z) (unique_n: Z) (duplicate: Z)  (PreH1 : (scan >= unique_n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (((@Zlength Point) (pts_l)) = n)) (PreH5 : (((@Zlength Point) (pts_cur)) = n)) (PreH6 : (0 <= read)) (PreH7 : (read < n)) (PreH8 : (0 <= scan)) (PreH9 : (scan <= unique_n)) (PreH10 : (0 <= unique_n)) (PreH11 : (unique_n <= read)) (PreH12 : (0 <= pivot_cur)) (PreH13 : (pivot_cur < n)) (PreH14 : (points_in_bound pts_cur )) (PreH15 : (point_dedup_scan_inv pts_l pts_cur read unique_n pivot_cur )) (PreH16 : (point_dedup_inner_scan_inv pts_cur unique_n read scan duplicate )) (PreH17 : (duplicate <> 0)),
  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pivot_idx" ) )) # Ptr  |-> pivot_idx)
  **  ((( &( "read" ) )) # Int  |-> read)
  **  ((( &( "unique_n" ) )) # Int  |-> unique_n)
  **  (PointArray.full pts n pts_cur )
  **  ((pivot_idx) # Int  |-> pivot_cur)
|--
  “ ((read + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (read + 1 )) ”
.

Definition dedup_points_and_find_leftmost_safety_wit_31 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (pivot_idx: Z) (pts_cur: (@list Point)) (pivot_cur: Z) (read: Z) (scan: Z) (unique_n: Z) (duplicate: Z)  (PreH1 : (scan >= unique_n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (((@Zlength Point) (pts_l)) = n)) (PreH5 : (((@Zlength Point) (pts_cur)) = n)) (PreH6 : (0 <= read)) (PreH7 : (read < n)) (PreH8 : (0 <= scan)) (PreH9 : (scan <= unique_n)) (PreH10 : (0 <= unique_n)) (PreH11 : (unique_n <= read)) (PreH12 : (0 <= pivot_cur)) (PreH13 : (pivot_cur < n)) (PreH14 : (points_in_bound pts_cur )) (PreH15 : (point_dedup_scan_inv pts_l pts_cur read unique_n pivot_cur )) (PreH16 : (point_dedup_inner_scan_inv pts_cur unique_n read scan duplicate )) (PreH17 : (duplicate <> 0)),
  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pivot_idx" ) )) # Ptr  |-> pivot_idx)
  **  ((( &( "read" ) )) # Int  |-> read)
  **  ((( &( "unique_n" ) )) # Int  |-> unique_n)
  **  (PointArray.full pts n pts_cur )
  **  ((pivot_idx) # Int  |-> pivot_cur)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition dedup_points_and_find_leftmost_safety_wit_32 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (pivot_idx: Z) (pts_cur: (@list Point)) (pivot_cur: Z) (read: Z) (scan: Z) (unique_n: Z) (duplicate: Z)  `(Inhabited Point) (PreH1 : ((point_y ((Znth scan pts_cur inhabitant))) = (point_y ((Znth read pts_cur inhabitant))))) (PreH2 : ((point_x ((Znth scan pts_cur inhabitant))) = (point_x ((Znth read pts_cur inhabitant))))) (PreH3 : (scan < unique_n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (((@Zlength Point) (pts_l)) = n)) (PreH7 : (((@Zlength Point) (pts_cur)) = n)) (PreH8 : (0 <= read)) (PreH9 : (read < n)) (PreH10 : (0 <= scan)) (PreH11 : (scan <= unique_n)) (PreH12 : (0 <= unique_n)) (PreH13 : (unique_n <= read)) (PreH14 : (0 <= pivot_cur)) (PreH15 : (pivot_cur < n)) (PreH16 : (points_in_bound pts_cur )) (PreH17 : (point_dedup_scan_inv pts_l pts_cur read unique_n pivot_cur )) (PreH18 : (point_dedup_inner_scan_inv pts_cur unique_n read scan duplicate )),
  (PointArray.full pts n pts_cur )
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pivot_idx" ) )) # Ptr  |-> pivot_idx)
  **  ((( &( "read" ) )) # Int  |-> read)
  **  ((( &( "unique_n" ) )) # Int  |-> unique_n)
  **  ((pivot_idx) # Int  |-> pivot_cur)
|--
  “ ((read + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (read + 1 )) ”
.

Definition dedup_points_and_find_leftmost_safety_wit_33 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (pivot_idx: Z) (pts_cur: (@list Point)) (pivot_cur: Z) (read: Z) (scan: Z) (unique_n: Z) (duplicate: Z)  `(Inhabited Point) (PreH1 : ((point_y ((Znth scan pts_cur inhabitant))) = (point_y ((Znth read pts_cur inhabitant))))) (PreH2 : ((point_x ((Znth scan pts_cur inhabitant))) = (point_x ((Znth read pts_cur inhabitant))))) (PreH3 : (scan < unique_n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (((@Zlength Point) (pts_l)) = n)) (PreH7 : (((@Zlength Point) (pts_cur)) = n)) (PreH8 : (0 <= read)) (PreH9 : (read < n)) (PreH10 : (0 <= scan)) (PreH11 : (scan <= unique_n)) (PreH12 : (0 <= unique_n)) (PreH13 : (unique_n <= read)) (PreH14 : (0 <= pivot_cur)) (PreH15 : (pivot_cur < n)) (PreH16 : (points_in_bound pts_cur )) (PreH17 : (point_dedup_scan_inv pts_l pts_cur read unique_n pivot_cur )) (PreH18 : (point_dedup_inner_scan_inv pts_cur unique_n read scan duplicate )),
  (PointArray.full pts n pts_cur )
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pivot_idx" ) )) # Ptr  |-> pivot_idx)
  **  ((( &( "read" ) )) # Int  |-> read)
  **  ((( &( "unique_n" ) )) # Int  |-> unique_n)
  **  ((pivot_idx) # Int  |-> pivot_cur)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition dedup_points_and_find_leftmost_entail_wit_1 :=
(
forall (pts_l: (@list Point)) (pivot0: Z) (pts: Z) (n: Z) (pivot_idx: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 50000)) (PreH3 : (((@Zlength Point) (pts_l)) = n)) (PreH4 : (0 <= pivot0)) (PreH5 : (pivot0 < n)) (PreH6 : (points_in_bound pts_l )),
  (PointArray.full pts n pts_l )
  **  ((pivot_idx) # Int  |-> pivot0)
|--
  EX (pts_cur: (@list Point))  (pivot_cur: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (((@Zlength Point) (pts_l)) = n) ”
  &&  “ (((@Zlength Point) (pts_cur)) = n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= pivot_cur) ”
  &&  “ (pivot_cur < n) ”
  &&  “ (points_in_bound pts_cur ) ”
  &&  “ (point_dedup_scan_inv pts_l pts_cur 0 0 pivot_cur ) ”
  &&  (PointArray.full pts n pts_cur )
  **  ((pivot_idx) # Int  |-> pivot_cur)
) \/
(
forall (pts_l: (@list Point)) (pivot0: Z) (n: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 50000)) (PreH3 : (((@Zlength Point) (pts_l)) = n)) (PreH4 : (0 <= pivot0)) (PreH5 : (pivot0 < n)) (PreH6 : (points_in_bound pts_l )),
  TT && emp 
|--
  “ (point_dedup_scan_inv pts_l pts_l 0 0 pivot0 ) ”
  &&  emp
).

Definition dedup_points_and_find_leftmost_entail_wit_1_split_goal_1 :=
forall (pts_l: (@list Point)) (pivot0: Z) (n: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 50000)) (PreH3 : (((@Zlength Point) (pts_l)) = n)) (PreH4 : (0 <= pivot0)) (PreH5 : (pivot0 < n)) (PreH6 : (points_in_bound pts_l )),
  (point_dedup_scan_inv pts_l pts_l 0 0 pivot0 )
.

Definition dedup_points_and_find_leftmost_entail_wit_2 :=
(
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (pivot_idx: Z) (pts_cur: (@list Point)) (pivot_cur: Z) (read: Z) (unique_n: Z)  (PreH1 : (read < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (((@Zlength Point) (pts_l)) = n)) (PreH5 : (((@Zlength Point) (pts_cur)) = n)) (PreH6 : (0 <= read)) (PreH7 : (read <= n)) (PreH8 : (0 <= unique_n)) (PreH9 : (unique_n <= read)) (PreH10 : (0 <= pivot_cur)) (PreH11 : (pivot_cur < n)) (PreH12 : (points_in_bound pts_cur )) (PreH13 : (point_dedup_scan_inv pts_l pts_cur read unique_n pivot_cur )),
  (PointArray.full pts n pts_cur )
  **  ((pivot_idx) # Int  |-> pivot_cur)
|--
  EX (pts_cur_2: (@list Point))  (pivot_cur_2: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (((@Zlength Point) (pts_l)) = n) ”
  &&  “ (((@Zlength Point) (pts_cur_2)) = n) ”
  &&  “ (0 <= read) ”
  &&  “ (read < n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= unique_n) ”
  &&  “ (0 <= unique_n) ”
  &&  “ (unique_n <= read) ”
  &&  “ (0 <= pivot_cur_2) ”
  &&  “ (pivot_cur_2 < n) ”
  &&  “ (points_in_bound pts_cur_2 ) ”
  &&  “ (point_dedup_scan_inv pts_l pts_cur_2 read unique_n pivot_cur_2 ) ”
  &&  “ (point_dedup_inner_scan_inv pts_cur_2 unique_n read 0 0 ) ”
  &&  (PointArray.full pts n pts_cur_2 )
  **  ((pivot_idx) # Int  |-> pivot_cur_2)
) \/
(
forall (pts_l: (@list Point)) (n: Z) (pts_cur: (@list Point)) (pivot_cur: Z) (read: Z) (unique_n: Z)  (PreH1 : (read < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (((@Zlength Point) (pts_l)) = n)) (PreH5 : (((@Zlength Point) (pts_cur)) = n)) (PreH6 : (0 <= read)) (PreH7 : (read <= n)) (PreH8 : (0 <= unique_n)) (PreH9 : (unique_n <= read)) (PreH10 : (0 <= pivot_cur)) (PreH11 : (pivot_cur < n)) (PreH12 : (points_in_bound pts_cur )) (PreH13 : (point_dedup_scan_inv pts_l pts_cur read unique_n pivot_cur )),
  TT && emp 
|--
  “ (point_dedup_inner_scan_inv pts_cur unique_n read 0 0 ) ”
  &&  emp
).

Definition dedup_points_and_find_leftmost_entail_wit_2_split_goal_1 :=
forall (pts_l: (@list Point)) (n: Z) (pts_cur: (@list Point)) (pivot_cur: Z) (read: Z) (unique_n: Z)  (PreH1 : (read < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (((@Zlength Point) (pts_l)) = n)) (PreH5 : (((@Zlength Point) (pts_cur)) = n)) (PreH6 : (0 <= read)) (PreH7 : (read <= n)) (PreH8 : (0 <= unique_n)) (PreH9 : (unique_n <= read)) (PreH10 : (0 <= pivot_cur)) (PreH11 : (pivot_cur < n)) (PreH12 : (points_in_bound pts_cur )) (PreH13 : (point_dedup_scan_inv pts_l pts_cur read unique_n pivot_cur )),
  (point_dedup_inner_scan_inv pts_cur unique_n read 0 0 )
.

Definition dedup_points_and_find_leftmost_entail_wit_3_1 :=
(
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (pivot_idx: Z) (pts_cur: (@list Point)) (pivot_cur: Z) (read: Z) (scan: Z) (unique_n: Z) (duplicate: Z)  `(Inhabited Point) (PreH1 : ((point_x ((Znth scan pts_cur inhabitant))) <> (point_x ((Znth read pts_cur inhabitant))))) (PreH2 : (scan < unique_n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (((@Zlength Point) (pts_l)) = n)) (PreH6 : (((@Zlength Point) (pts_cur)) = n)) (PreH7 : (0 <= read)) (PreH8 : (read < n)) (PreH9 : (0 <= scan)) (PreH10 : (scan <= unique_n)) (PreH11 : (0 <= unique_n)) (PreH12 : (unique_n <= read)) (PreH13 : (0 <= pivot_cur)) (PreH14 : (pivot_cur < n)) (PreH15 : (points_in_bound pts_cur )) (PreH16 : (point_dedup_scan_inv pts_l pts_cur read unique_n pivot_cur )) (PreH17 : (point_dedup_inner_scan_inv pts_cur unique_n read scan duplicate )),
  (PointArray.full pts n pts_cur )
  **  ((pivot_idx) # Int  |-> pivot_cur)
|--
  EX (pts_cur_2: (@list Point))  (pivot_cur_2: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (((@Zlength Point) (pts_l)) = n) ”
  &&  “ (((@Zlength Point) (pts_cur_2)) = n) ”
  &&  “ (0 <= read) ”
  &&  “ (read < n) ”
  &&  “ (0 <= (scan + 1 )) ”
  &&  “ ((scan + 1 ) <= unique_n) ”
  &&  “ (0 <= unique_n) ”
  &&  “ (unique_n <= read) ”
  &&  “ (0 <= pivot_cur_2) ”
  &&  “ (pivot_cur_2 < n) ”
  &&  “ (points_in_bound pts_cur_2 ) ”
  &&  “ (point_dedup_scan_inv pts_l pts_cur_2 read unique_n pivot_cur_2 ) ”
  &&  “ (point_dedup_inner_scan_inv pts_cur_2 unique_n read (scan + 1 ) duplicate ) ”
  &&  (PointArray.full pts n pts_cur_2 )
  **  ((pivot_idx) # Int  |-> pivot_cur_2)
) \/
(
forall (pts_l: (@list Point)) (n: Z) (pts_cur: (@list Point)) (pivot_cur: Z) (read: Z) (scan: Z) (unique_n: Z) (duplicate: Z)  `(Inhabited Point) (PreH1 : ((point_x ((Znth scan pts_cur inhabitant))) <> (point_x ((Znth read pts_cur inhabitant))))) (PreH2 : (scan < unique_n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (((@Zlength Point) (pts_l)) = n)) (PreH6 : (((@Zlength Point) (pts_cur)) = n)) (PreH7 : (0 <= read)) (PreH8 : (read < n)) (PreH9 : (0 <= scan)) (PreH10 : (scan <= unique_n)) (PreH11 : (0 <= unique_n)) (PreH12 : (unique_n <= read)) (PreH13 : (0 <= pivot_cur)) (PreH14 : (pivot_cur < n)) (PreH15 : (points_in_bound pts_cur )) (PreH16 : (point_dedup_scan_inv pts_l pts_cur read unique_n pivot_cur )) (PreH17 : (point_dedup_inner_scan_inv pts_cur unique_n read scan duplicate )),
  TT && emp 
|--
  “ (point_dedup_inner_scan_inv pts_cur unique_n read (scan + 1 ) duplicate ) ”
  &&  emp
).

Definition dedup_points_and_find_leftmost_entail_wit_3_1_split_goal_1 :=
forall (pts_l: (@list Point)) (n: Z) (pts_cur: (@list Point)) (pivot_cur: Z) (read: Z) (scan: Z) (unique_n: Z) (duplicate: Z)  `(Inhabited Point) (PreH1 : ((point_x ((Znth scan pts_cur inhabitant))) <> (point_x ((Znth read pts_cur inhabitant))))) (PreH2 : (scan < unique_n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (((@Zlength Point) (pts_l)) = n)) (PreH6 : (((@Zlength Point) (pts_cur)) = n)) (PreH7 : (0 <= read)) (PreH8 : (read < n)) (PreH9 : (0 <= scan)) (PreH10 : (scan <= unique_n)) (PreH11 : (0 <= unique_n)) (PreH12 : (unique_n <= read)) (PreH13 : (0 <= pivot_cur)) (PreH14 : (pivot_cur < n)) (PreH15 : (points_in_bound pts_cur )) (PreH16 : (point_dedup_scan_inv pts_l pts_cur read unique_n pivot_cur )) (PreH17 : (point_dedup_inner_scan_inv pts_cur unique_n read scan duplicate )),
  (point_dedup_inner_scan_inv pts_cur unique_n read (scan + 1 ) duplicate )
.

Definition dedup_points_and_find_leftmost_entail_wit_3_2 :=
(
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (pivot_idx: Z) (pts_cur: (@list Point)) (pivot_cur: Z) (read: Z) (scan: Z) (unique_n: Z) (duplicate: Z)  `(Inhabited Point) (PreH1 : ((point_y ((Znth scan pts_cur inhabitant))) <> (point_y ((Znth read pts_cur inhabitant))))) (PreH2 : ((point_x ((Znth scan pts_cur inhabitant))) = (point_x ((Znth read pts_cur inhabitant))))) (PreH3 : (scan < unique_n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (((@Zlength Point) (pts_l)) = n)) (PreH7 : (((@Zlength Point) (pts_cur)) = n)) (PreH8 : (0 <= read)) (PreH9 : (read < n)) (PreH10 : (0 <= scan)) (PreH11 : (scan <= unique_n)) (PreH12 : (0 <= unique_n)) (PreH13 : (unique_n <= read)) (PreH14 : (0 <= pivot_cur)) (PreH15 : (pivot_cur < n)) (PreH16 : (points_in_bound pts_cur )) (PreH17 : (point_dedup_scan_inv pts_l pts_cur read unique_n pivot_cur )) (PreH18 : (point_dedup_inner_scan_inv pts_cur unique_n read scan duplicate )),
  (PointArray.full pts n pts_cur )
  **  ((pivot_idx) # Int  |-> pivot_cur)
|--
  EX (pts_cur_2: (@list Point))  (pivot_cur_2: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (((@Zlength Point) (pts_l)) = n) ”
  &&  “ (((@Zlength Point) (pts_cur_2)) = n) ”
  &&  “ (0 <= read) ”
  &&  “ (read < n) ”
  &&  “ (0 <= (scan + 1 )) ”
  &&  “ ((scan + 1 ) <= unique_n) ”
  &&  “ (0 <= unique_n) ”
  &&  “ (unique_n <= read) ”
  &&  “ (0 <= pivot_cur_2) ”
  &&  “ (pivot_cur_2 < n) ”
  &&  “ (points_in_bound pts_cur_2 ) ”
  &&  “ (point_dedup_scan_inv pts_l pts_cur_2 read unique_n pivot_cur_2 ) ”
  &&  “ (point_dedup_inner_scan_inv pts_cur_2 unique_n read (scan + 1 ) duplicate ) ”
  &&  (PointArray.full pts n pts_cur_2 )
  **  ((pivot_idx) # Int  |-> pivot_cur_2)
) \/
(
forall (pts_l: (@list Point)) (n: Z) (pts_cur: (@list Point)) (pivot_cur: Z) (read: Z) (scan: Z) (unique_n: Z) (duplicate: Z)  `(Inhabited Point) (PreH1 : ((point_y ((Znth scan pts_cur inhabitant))) <> (point_y ((Znth read pts_cur inhabitant))))) (PreH2 : ((point_x ((Znth scan pts_cur inhabitant))) = (point_x ((Znth read pts_cur inhabitant))))) (PreH3 : (scan < unique_n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (((@Zlength Point) (pts_l)) = n)) (PreH7 : (((@Zlength Point) (pts_cur)) = n)) (PreH8 : (0 <= read)) (PreH9 : (read < n)) (PreH10 : (0 <= scan)) (PreH11 : (scan <= unique_n)) (PreH12 : (0 <= unique_n)) (PreH13 : (unique_n <= read)) (PreH14 : (0 <= pivot_cur)) (PreH15 : (pivot_cur < n)) (PreH16 : (points_in_bound pts_cur )) (PreH17 : (point_dedup_scan_inv pts_l pts_cur read unique_n pivot_cur )) (PreH18 : (point_dedup_inner_scan_inv pts_cur unique_n read scan duplicate )),
  TT && emp 
|--
  “ (point_dedup_inner_scan_inv pts_cur unique_n read (scan + 1 ) duplicate ) ”
  &&  emp
).

Definition dedup_points_and_find_leftmost_entail_wit_3_2_split_goal_1 :=
forall (pts_l: (@list Point)) (n: Z) (pts_cur: (@list Point)) (pivot_cur: Z) (read: Z) (scan: Z) (unique_n: Z) (duplicate: Z)  `(Inhabited Point) (PreH1 : ((point_y ((Znth scan pts_cur inhabitant))) <> (point_y ((Znth read pts_cur inhabitant))))) (PreH2 : ((point_x ((Znth scan pts_cur inhabitant))) = (point_x ((Znth read pts_cur inhabitant))))) (PreH3 : (scan < unique_n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (((@Zlength Point) (pts_l)) = n)) (PreH7 : (((@Zlength Point) (pts_cur)) = n)) (PreH8 : (0 <= read)) (PreH9 : (read < n)) (PreH10 : (0 <= scan)) (PreH11 : (scan <= unique_n)) (PreH12 : (0 <= unique_n)) (PreH13 : (unique_n <= read)) (PreH14 : (0 <= pivot_cur)) (PreH15 : (pivot_cur < n)) (PreH16 : (points_in_bound pts_cur )) (PreH17 : (point_dedup_scan_inv pts_l pts_cur read unique_n pivot_cur )) (PreH18 : (point_dedup_inner_scan_inv pts_cur unique_n read scan duplicate )),
  (point_dedup_inner_scan_inv pts_cur unique_n read (scan + 1 ) duplicate )
.

Definition dedup_points_and_find_leftmost_entail_wit_4_1 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (pivot_idx: Z) (pts_cur: (@list Point)) (pivot_cur: Z) (read: Z) (scan: Z) (unique_n: Z) (duplicate: Z)  (PreH1 : (((@Zlength Point) (pts_cur)) = n)) (PreH2 : (read <> unique_n)) (PreH3 : (scan >= unique_n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (((@Zlength Point) (pts_l)) = n)) (PreH7 : (((@Zlength Point) (pts_cur)) = n)) (PreH8 : (0 <= read)) (PreH9 : (read < n)) (PreH10 : (0 <= scan)) (PreH11 : (scan <= unique_n)) (PreH12 : (0 <= unique_n)) (PreH13 : (unique_n <= read)) (PreH14 : (0 <= pivot_cur)) (PreH15 : (pivot_cur < n)) (PreH16 : (points_in_bound pts_cur )) (PreH17 : (point_dedup_scan_inv pts_l pts_cur read unique_n pivot_cur )) (PreH18 : (point_dedup_inner_scan_inv pts_cur unique_n read scan duplicate )) (PreH19 : (duplicate = 0)),
  (PointArray.full pts n (point_swap (pts_cur) (unique_n) (read)) )
  **  ((pivot_idx) # Int  |-> pivot_cur)
|--
  (EX (pts_cur_2: (@list Point))  (pivot_cur_2: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (((@Zlength Point) (pts_l)) = n) ”
  &&  “ (((@Zlength Point) (pts_cur_2)) = n) ”
  &&  “ (0 <= read) ”
  &&  “ (read < n) ”
  &&  “ (0 <= unique_n) ”
  &&  “ (unique_n <= read) ”
  &&  “ (0 <= pivot_cur_2) ”
  &&  “ (pivot_cur_2 < n) ”
  &&  “ (points_in_bound pts_cur_2 ) ”
  &&  “ (point_permutation pts_l pts_cur_2 ) ”
  &&  “ (point_no_dup_prefix pts_cur_2 (unique_n + 1 ) ) ”
  &&  “ (point_prefix_represents_range pts_cur_2 (unique_n + 1 ) (unique_n + 1 ) (read + 1 ) ) ”
  &&  “ (unique_n = 0) ”
  &&  (PointArray.full pts n pts_cur_2 )
  **  ((pivot_idx) # Int  |-> pivot_cur_2))
  ||
  (EX (pts_cur_2: (@list Point))  (pivot_cur_2: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (((@Zlength Point) (pts_l)) = n) ”
  &&  “ (((@Zlength Point) (pts_cur_2)) = n) ”
  &&  “ (0 <= read) ”
  &&  “ (read < n) ”
  &&  “ (0 <= unique_n) ”
  &&  “ (unique_n <= read) ”
  &&  “ (0 <= pivot_cur_2) ”
  &&  “ (pivot_cur_2 < n) ”
  &&  “ (points_in_bound pts_cur_2 ) ”
  &&  “ (point_permutation pts_l pts_cur_2 ) ”
  &&  “ (point_no_dup_prefix pts_cur_2 (unique_n + 1 ) ) ”
  &&  “ (point_prefix_represents_range pts_cur_2 (unique_n + 1 ) (unique_n + 1 ) (read + 1 ) ) ”
  &&  “ (point_leftmost_prefix pts_cur_2 pivot_cur_2 unique_n ) ”
  &&  (PointArray.full pts n pts_cur_2 )
  **  ((pivot_idx) # Int  |-> pivot_cur_2))
.

Definition dedup_points_and_find_leftmost_entail_wit_4_2 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (pivot_idx: Z) (pts_cur: (@list Point)) (pivot_cur: Z) (read: Z) (scan: Z) (unique_n: Z) (duplicate: Z)  (PreH1 : (read = unique_n)) (PreH2 : (scan >= unique_n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (((@Zlength Point) (pts_l)) = n)) (PreH6 : (((@Zlength Point) (pts_cur)) = n)) (PreH7 : (0 <= read)) (PreH8 : (read < n)) (PreH9 : (0 <= scan)) (PreH10 : (scan <= unique_n)) (PreH11 : (0 <= unique_n)) (PreH12 : (unique_n <= read)) (PreH13 : (0 <= pivot_cur)) (PreH14 : (pivot_cur < n)) (PreH15 : (points_in_bound pts_cur )) (PreH16 : (point_dedup_scan_inv pts_l pts_cur read unique_n pivot_cur )) (PreH17 : (point_dedup_inner_scan_inv pts_cur unique_n read scan duplicate )) (PreH18 : (duplicate = 0)),
  (PointArray.full pts n pts_cur )
  **  ((pivot_idx) # Int  |-> pivot_cur)
|--
  (EX (pts_cur_2: (@list Point))  (pivot_cur_2: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (((@Zlength Point) (pts_l)) = n) ”
  &&  “ (((@Zlength Point) (pts_cur_2)) = n) ”
  &&  “ (0 <= read) ”
  &&  “ (read < n) ”
  &&  “ (0 <= unique_n) ”
  &&  “ (unique_n <= read) ”
  &&  “ (0 <= pivot_cur_2) ”
  &&  “ (pivot_cur_2 < n) ”
  &&  “ (points_in_bound pts_cur_2 ) ”
  &&  “ (point_permutation pts_l pts_cur_2 ) ”
  &&  “ (point_no_dup_prefix pts_cur_2 (unique_n + 1 ) ) ”
  &&  “ (point_prefix_represents_range pts_cur_2 (unique_n + 1 ) (unique_n + 1 ) (read + 1 ) ) ”
  &&  “ (unique_n = 0) ”
  &&  (PointArray.full pts n pts_cur_2 )
  **  ((pivot_idx) # Int  |-> pivot_cur_2))
  ||
  (EX (pts_cur_2: (@list Point))  (pivot_cur_2: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (((@Zlength Point) (pts_l)) = n) ”
  &&  “ (((@Zlength Point) (pts_cur_2)) = n) ”
  &&  “ (0 <= read) ”
  &&  “ (read < n) ”
  &&  “ (0 <= unique_n) ”
  &&  “ (unique_n <= read) ”
  &&  “ (0 <= pivot_cur_2) ”
  &&  “ (pivot_cur_2 < n) ”
  &&  “ (points_in_bound pts_cur_2 ) ”
  &&  “ (point_permutation pts_l pts_cur_2 ) ”
  &&  “ (point_no_dup_prefix pts_cur_2 (unique_n + 1 ) ) ”
  &&  “ (point_prefix_represents_range pts_cur_2 (unique_n + 1 ) (unique_n + 1 ) (read + 1 ) ) ”
  &&  “ (point_leftmost_prefix pts_cur_2 pivot_cur_2 unique_n ) ”
  &&  (PointArray.full pts n pts_cur_2 )
  **  ((pivot_idx) # Int  |-> pivot_cur_2))
.

Definition dedup_points_and_find_leftmost_entail_wit_5_1 :=
(
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (pivot_idx: Z) (pts_cur: (@list Point)) (pivot_cur: Z) (read: Z) (unique_n: Z)  (PreH1 : (unique_n = 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (((@Zlength Point) (pts_l)) = n)) (PreH5 : (((@Zlength Point) (pts_cur)) = n)) (PreH6 : (0 <= read)) (PreH7 : (read < n)) (PreH8 : (0 <= unique_n)) (PreH9 : (unique_n <= read)) (PreH10 : (0 <= pivot_cur)) (PreH11 : (pivot_cur < n)) (PreH12 : (points_in_bound pts_cur )) (PreH13 : (point_permutation pts_l pts_cur )) (PreH14 : (point_no_dup_prefix pts_cur (unique_n + 1 ) )) (PreH15 : (point_prefix_represents_range pts_cur (unique_n + 1 ) (unique_n + 1 ) (read + 1 ) )) (PreH16 : (point_leftmost_prefix pts_cur pivot_cur unique_n )),
  (PointArray.full pts n pts_cur )
  **  ((pivot_idx) # Int  |-> unique_n)
|--
  EX (pts_cur_2: (@list Point))  (pivot_cur_2: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (((@Zlength Point) (pts_l)) = n) ”
  &&  “ (((@Zlength Point) (pts_cur_2)) = n) ”
  &&  “ (0 <= (read + 1 )) ”
  &&  “ ((read + 1 ) <= n) ”
  &&  “ (0 <= (unique_n + 1 )) ”
  &&  “ ((unique_n + 1 ) <= (read + 1 )) ”
  &&  “ (0 <= pivot_cur_2) ”
  &&  “ (pivot_cur_2 < n) ”
  &&  “ (points_in_bound pts_cur_2 ) ”
  &&  “ (point_dedup_scan_inv pts_l pts_cur_2 (read + 1 ) (unique_n + 1 ) pivot_cur_2 ) ”
  &&  (PointArray.full pts n pts_cur_2 )
  **  ((pivot_idx) # Int  |-> pivot_cur_2)
) \/
(
forall (pts_l: (@list Point)) (n: Z) (pts_cur: (@list Point)) (pivot_cur: Z) (read: Z) (unique_n: Z)  (PreH1 : (unique_n = 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (((@Zlength Point) (pts_l)) = n)) (PreH5 : (((@Zlength Point) (pts_cur)) = n)) (PreH6 : (0 <= read)) (PreH7 : (read < n)) (PreH8 : (0 <= unique_n)) (PreH9 : (unique_n <= read)) (PreH10 : (0 <= pivot_cur)) (PreH11 : (pivot_cur < n)) (PreH12 : (points_in_bound pts_cur )) (PreH13 : (point_permutation pts_l pts_cur )) (PreH14 : (point_no_dup_prefix pts_cur (unique_n + 1 ) )) (PreH15 : (point_prefix_represents_range pts_cur (unique_n + 1 ) (unique_n + 1 ) (read + 1 ) )) (PreH16 : (point_leftmost_prefix pts_cur pivot_cur unique_n )),
  TT && emp 
|--
  “ (point_dedup_scan_inv pts_l pts_cur (read + 1 ) (0 + 1 ) 0 ) ”
  &&  emp
).

Definition dedup_points_and_find_leftmost_entail_wit_5_1_split_goal_1 :=
forall (pts_l: (@list Point)) (n: Z) (pts_cur: (@list Point)) (pivot_cur: Z) (read: Z) (unique_n: Z)  (PreH1 : (unique_n = 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (((@Zlength Point) (pts_l)) = n)) (PreH5 : (((@Zlength Point) (pts_cur)) = n)) (PreH6 : (0 <= read)) (PreH7 : (read < n)) (PreH8 : (0 <= unique_n)) (PreH9 : (unique_n <= read)) (PreH10 : (0 <= pivot_cur)) (PreH11 : (pivot_cur < n)) (PreH12 : (points_in_bound pts_cur )) (PreH13 : (point_permutation pts_l pts_cur )) (PreH14 : (point_no_dup_prefix pts_cur (unique_n + 1 ) )) (PreH15 : (point_prefix_represents_range pts_cur (unique_n + 1 ) (unique_n + 1 ) (read + 1 ) )) (PreH16 : (point_leftmost_prefix pts_cur pivot_cur unique_n )),
  (point_dedup_scan_inv pts_l pts_cur (read + 1 ) (0 + 1 ) 0 )
.

Definition dedup_points_and_find_leftmost_entail_wit_5_2 :=
(
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (pivot_idx: Z) (pts_cur: (@list Point)) (pivot_cur: Z) (read: Z) (unique_n: Z)  (PreH1 : (unique_n = 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (((@Zlength Point) (pts_l)) = n)) (PreH5 : (((@Zlength Point) (pts_cur)) = n)) (PreH6 : (0 <= read)) (PreH7 : (read < n)) (PreH8 : (0 <= unique_n)) (PreH9 : (unique_n <= read)) (PreH10 : (0 <= pivot_cur)) (PreH11 : (pivot_cur < n)) (PreH12 : (points_in_bound pts_cur )) (PreH13 : (point_permutation pts_l pts_cur )) (PreH14 : (point_no_dup_prefix pts_cur (unique_n + 1 ) )) (PreH15 : (point_prefix_represents_range pts_cur (unique_n + 1 ) (unique_n + 1 ) (read + 1 ) )) (PreH16 : (unique_n = 0)),
  (PointArray.full pts n pts_cur )
  **  ((pivot_idx) # Int  |-> unique_n)
|--
  EX (pts_cur_2: (@list Point))  (pivot_cur_2: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (((@Zlength Point) (pts_l)) = n) ”
  &&  “ (((@Zlength Point) (pts_cur_2)) = n) ”
  &&  “ (0 <= (read + 1 )) ”
  &&  “ ((read + 1 ) <= n) ”
  &&  “ (0 <= (unique_n + 1 )) ”
  &&  “ ((unique_n + 1 ) <= (read + 1 )) ”
  &&  “ (0 <= pivot_cur_2) ”
  &&  “ (pivot_cur_2 < n) ”
  &&  “ (points_in_bound pts_cur_2 ) ”
  &&  “ (point_dedup_scan_inv pts_l pts_cur_2 (read + 1 ) (unique_n + 1 ) pivot_cur_2 ) ”
  &&  (PointArray.full pts n pts_cur_2 )
  **  ((pivot_idx) # Int  |-> pivot_cur_2)
) \/
(
forall (pts_l: (@list Point)) (n: Z) (pts_cur: (@list Point)) (pivot_cur: Z) (read: Z) (unique_n: Z)  (PreH1 : (unique_n = 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (((@Zlength Point) (pts_l)) = n)) (PreH5 : (((@Zlength Point) (pts_cur)) = n)) (PreH6 : (0 <= read)) (PreH7 : (read < n)) (PreH8 : (0 <= unique_n)) (PreH9 : (unique_n <= read)) (PreH10 : (0 <= pivot_cur)) (PreH11 : (pivot_cur < n)) (PreH12 : (points_in_bound pts_cur )) (PreH13 : (point_permutation pts_l pts_cur )) (PreH14 : (point_no_dup_prefix pts_cur (unique_n + 1 ) )) (PreH15 : (point_prefix_represents_range pts_cur (unique_n + 1 ) (unique_n + 1 ) (read + 1 ) )) (PreH16 : (unique_n = 0)),
  TT && emp 
|--
  “ (point_dedup_scan_inv pts_l pts_cur (read + 1 ) (0 + 1 ) 0 ) ”
  &&  emp
).

Definition dedup_points_and_find_leftmost_entail_wit_5_2_split_goal_1 :=
forall (pts_l: (@list Point)) (n: Z) (pts_cur: (@list Point)) (pivot_cur: Z) (read: Z) (unique_n: Z)  (PreH1 : (unique_n = 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (((@Zlength Point) (pts_l)) = n)) (PreH5 : (((@Zlength Point) (pts_cur)) = n)) (PreH6 : (0 <= read)) (PreH7 : (read < n)) (PreH8 : (0 <= unique_n)) (PreH9 : (unique_n <= read)) (PreH10 : (0 <= pivot_cur)) (PreH11 : (pivot_cur < n)) (PreH12 : (points_in_bound pts_cur )) (PreH13 : (point_permutation pts_l pts_cur )) (PreH14 : (point_no_dup_prefix pts_cur (unique_n + 1 ) )) (PreH15 : (point_prefix_represents_range pts_cur (unique_n + 1 ) (unique_n + 1 ) (read + 1 ) )) (PreH16 : (unique_n = 0)),
  (point_dedup_scan_inv pts_l pts_cur (read + 1 ) (0 + 1 ) 0 )
.

Definition dedup_points_and_find_leftmost_entail_wit_5_3 :=
(
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (pivot_idx: Z) (pts_cur: (@list Point)) (pivot_cur: Z) (read: Z) (unique_n: Z) (retval: Z)  `(Inhabited Point) (PreH1 : (retval < 0)) (PreH2 : (retval = (point_cmp_leftdown ((point_mk ((point_x ((Znth unique_n pts_cur inhabitant)))) ((point_y ((Znth unique_n pts_cur inhabitant)))))) ((point_mk ((point_x ((Znth pivot_cur pts_cur inhabitant)))) ((point_y ((Znth pivot_cur pts_cur inhabitant))))))))) (PreH3 : (unique_n <> 0)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (((@Zlength Point) (pts_l)) = n)) (PreH7 : (((@Zlength Point) (pts_cur)) = n)) (PreH8 : (0 <= read)) (PreH9 : (read < n)) (PreH10 : (0 <= unique_n)) (PreH11 : (unique_n <= read)) (PreH12 : (0 <= pivot_cur)) (PreH13 : (pivot_cur < n)) (PreH14 : (points_in_bound pts_cur )) (PreH15 : (point_permutation pts_l pts_cur )) (PreH16 : (point_no_dup_prefix pts_cur (unique_n + 1 ) )) (PreH17 : (point_prefix_represents_range pts_cur (unique_n + 1 ) (unique_n + 1 ) (read + 1 ) )) (PreH18 : (point_leftmost_prefix pts_cur pivot_cur unique_n )),
  (PointArray.full pts n pts_cur )
  **  ((pivot_idx) # Int  |-> unique_n)
|--
  EX (pts_cur_2: (@list Point))  (pivot_cur_2: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (((@Zlength Point) (pts_l)) = n) ”
  &&  “ (((@Zlength Point) (pts_cur_2)) = n) ”
  &&  “ (0 <= (read + 1 )) ”
  &&  “ ((read + 1 ) <= n) ”
  &&  “ (0 <= (unique_n + 1 )) ”
  &&  “ ((unique_n + 1 ) <= (read + 1 )) ”
  &&  “ (0 <= pivot_cur_2) ”
  &&  “ (pivot_cur_2 < n) ”
  &&  “ (points_in_bound pts_cur_2 ) ”
  &&  “ (point_dedup_scan_inv pts_l pts_cur_2 (read + 1 ) (unique_n + 1 ) pivot_cur_2 ) ”
  &&  (PointArray.full pts n pts_cur_2 )
  **  ((pivot_idx) # Int  |-> pivot_cur_2)
) \/
(
forall (pts_l: (@list Point)) (n: Z) (pts_cur: (@list Point)) (pivot_cur: Z) (read: Z) (unique_n: Z) (retval: Z)  `(Inhabited Point) (PreH1 : (retval < 0)) (PreH2 : (retval = (point_cmp_leftdown ((point_mk ((point_x ((Znth unique_n pts_cur inhabitant)))) ((point_y ((Znth unique_n pts_cur inhabitant)))))) ((point_mk ((point_x ((Znth pivot_cur pts_cur inhabitant)))) ((point_y ((Znth pivot_cur pts_cur inhabitant))))))))) (PreH3 : (unique_n <> 0)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (((@Zlength Point) (pts_l)) = n)) (PreH7 : (((@Zlength Point) (pts_cur)) = n)) (PreH8 : (0 <= read)) (PreH9 : (read < n)) (PreH10 : (0 <= unique_n)) (PreH11 : (unique_n <= read)) (PreH12 : (0 <= pivot_cur)) (PreH13 : (pivot_cur < n)) (PreH14 : (points_in_bound pts_cur )) (PreH15 : (point_permutation pts_l pts_cur )) (PreH16 : (point_no_dup_prefix pts_cur (unique_n + 1 ) )) (PreH17 : (point_prefix_represents_range pts_cur (unique_n + 1 ) (unique_n + 1 ) (read + 1 ) )) (PreH18 : (point_leftmost_prefix pts_cur pivot_cur unique_n )),
  TT && emp 
|--
  “ (point_dedup_scan_inv pts_l pts_cur (read + 1 ) (unique_n + 1 ) unique_n ) ”
  &&  emp
).

Definition dedup_points_and_find_leftmost_entail_wit_5_3_split_goal_1 :=
forall (pts_l: (@list Point)) (n: Z) (pts_cur: (@list Point)) (pivot_cur: Z) (read: Z) (unique_n: Z) (retval: Z)  `(Inhabited Point) (PreH1 : (retval < 0)) (PreH2 : (retval = (point_cmp_leftdown ((point_mk ((point_x ((Znth unique_n pts_cur inhabitant)))) ((point_y ((Znth unique_n pts_cur inhabitant)))))) ((point_mk ((point_x ((Znth pivot_cur pts_cur inhabitant)))) ((point_y ((Znth pivot_cur pts_cur inhabitant))))))))) (PreH3 : (unique_n <> 0)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (((@Zlength Point) (pts_l)) = n)) (PreH7 : (((@Zlength Point) (pts_cur)) = n)) (PreH8 : (0 <= read)) (PreH9 : (read < n)) (PreH10 : (0 <= unique_n)) (PreH11 : (unique_n <= read)) (PreH12 : (0 <= pivot_cur)) (PreH13 : (pivot_cur < n)) (PreH14 : (points_in_bound pts_cur )) (PreH15 : (point_permutation pts_l pts_cur )) (PreH16 : (point_no_dup_prefix pts_cur (unique_n + 1 ) )) (PreH17 : (point_prefix_represents_range pts_cur (unique_n + 1 ) (unique_n + 1 ) (read + 1 ) )) (PreH18 : (point_leftmost_prefix pts_cur pivot_cur unique_n )),
  (point_dedup_scan_inv pts_l pts_cur (read + 1 ) (unique_n + 1 ) unique_n )
.

Definition dedup_points_and_find_leftmost_entail_wit_5_4 :=
(
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (pivot_idx: Z) (pts_cur: (@list Point)) (pivot_cur: Z) (read: Z) (unique_n: Z) (retval: Z)  `(Inhabited Point) (PreH1 : (retval >= 0)) (PreH2 : (retval = (point_cmp_leftdown ((point_mk ((point_x ((Znth unique_n pts_cur inhabitant)))) ((point_y ((Znth unique_n pts_cur inhabitant)))))) ((point_mk ((point_x ((Znth pivot_cur pts_cur inhabitant)))) ((point_y ((Znth pivot_cur pts_cur inhabitant))))))))) (PreH3 : (unique_n <> 0)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (((@Zlength Point) (pts_l)) = n)) (PreH7 : (((@Zlength Point) (pts_cur)) = n)) (PreH8 : (0 <= read)) (PreH9 : (read < n)) (PreH10 : (0 <= unique_n)) (PreH11 : (unique_n <= read)) (PreH12 : (0 <= pivot_cur)) (PreH13 : (pivot_cur < n)) (PreH14 : (points_in_bound pts_cur )) (PreH15 : (point_permutation pts_l pts_cur )) (PreH16 : (point_no_dup_prefix pts_cur (unique_n + 1 ) )) (PreH17 : (point_prefix_represents_range pts_cur (unique_n + 1 ) (unique_n + 1 ) (read + 1 ) )) (PreH18 : (point_leftmost_prefix pts_cur pivot_cur unique_n )),
  (PointArray.full pts n pts_cur )
  **  ((pivot_idx) # Int  |-> pivot_cur)
|--
  EX (pts_cur_2: (@list Point))  (pivot_cur_2: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (((@Zlength Point) (pts_l)) = n) ”
  &&  “ (((@Zlength Point) (pts_cur_2)) = n) ”
  &&  “ (0 <= (read + 1 )) ”
  &&  “ ((read + 1 ) <= n) ”
  &&  “ (0 <= (unique_n + 1 )) ”
  &&  “ ((unique_n + 1 ) <= (read + 1 )) ”
  &&  “ (0 <= pivot_cur_2) ”
  &&  “ (pivot_cur_2 < n) ”
  &&  “ (points_in_bound pts_cur_2 ) ”
  &&  “ (point_dedup_scan_inv pts_l pts_cur_2 (read + 1 ) (unique_n + 1 ) pivot_cur_2 ) ”
  &&  (PointArray.full pts n pts_cur_2 )
  **  ((pivot_idx) # Int  |-> pivot_cur_2)
) \/
(
forall (pts_l: (@list Point)) (n: Z) (pts_cur: (@list Point)) (pivot_cur: Z) (read: Z) (unique_n: Z) (retval: Z)  `(Inhabited Point) (PreH1 : (retval >= 0)) (PreH2 : (retval = (point_cmp_leftdown ((point_mk ((point_x ((Znth unique_n pts_cur inhabitant)))) ((point_y ((Znth unique_n pts_cur inhabitant)))))) ((point_mk ((point_x ((Znth pivot_cur pts_cur inhabitant)))) ((point_y ((Znth pivot_cur pts_cur inhabitant))))))))) (PreH3 : (unique_n <> 0)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (((@Zlength Point) (pts_l)) = n)) (PreH7 : (((@Zlength Point) (pts_cur)) = n)) (PreH8 : (0 <= read)) (PreH9 : (read < n)) (PreH10 : (0 <= unique_n)) (PreH11 : (unique_n <= read)) (PreH12 : (0 <= pivot_cur)) (PreH13 : (pivot_cur < n)) (PreH14 : (points_in_bound pts_cur )) (PreH15 : (point_permutation pts_l pts_cur )) (PreH16 : (point_no_dup_prefix pts_cur (unique_n + 1 ) )) (PreH17 : (point_prefix_represents_range pts_cur (unique_n + 1 ) (unique_n + 1 ) (read + 1 ) )) (PreH18 : (point_leftmost_prefix pts_cur pivot_cur unique_n )),
  TT && emp 
|--
  “ (point_dedup_scan_inv pts_l pts_cur (read + 1 ) (unique_n + 1 ) pivot_cur ) ”
  &&  emp
).

Definition dedup_points_and_find_leftmost_entail_wit_5_4_split_goal_1 :=
forall (pts_l: (@list Point)) (n: Z) (pts_cur: (@list Point)) (pivot_cur: Z) (read: Z) (unique_n: Z) (retval: Z)  `(Inhabited Point) (PreH1 : (retval >= 0)) (PreH2 : (retval = (point_cmp_leftdown ((point_mk ((point_x ((Znth unique_n pts_cur inhabitant)))) ((point_y ((Znth unique_n pts_cur inhabitant)))))) ((point_mk ((point_x ((Znth pivot_cur pts_cur inhabitant)))) ((point_y ((Znth pivot_cur pts_cur inhabitant))))))))) (PreH3 : (unique_n <> 0)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (((@Zlength Point) (pts_l)) = n)) (PreH7 : (((@Zlength Point) (pts_cur)) = n)) (PreH8 : (0 <= read)) (PreH9 : (read < n)) (PreH10 : (0 <= unique_n)) (PreH11 : (unique_n <= read)) (PreH12 : (0 <= pivot_cur)) (PreH13 : (pivot_cur < n)) (PreH14 : (points_in_bound pts_cur )) (PreH15 : (point_permutation pts_l pts_cur )) (PreH16 : (point_no_dup_prefix pts_cur (unique_n + 1 ) )) (PreH17 : (point_prefix_represents_range pts_cur (unique_n + 1 ) (unique_n + 1 ) (read + 1 ) )) (PreH18 : (point_leftmost_prefix pts_cur pivot_cur unique_n )),
  (point_dedup_scan_inv pts_l pts_cur (read + 1 ) (unique_n + 1 ) pivot_cur )
.

Definition dedup_points_and_find_leftmost_entail_wit_5_5 :=
(
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (pivot_idx: Z) (pts_cur: (@list Point)) (pivot_cur: Z) (read: Z) (scan: Z) (unique_n: Z) (duplicate: Z)  (PreH1 : (scan >= unique_n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (((@Zlength Point) (pts_l)) = n)) (PreH5 : (((@Zlength Point) (pts_cur)) = n)) (PreH6 : (0 <= read)) (PreH7 : (read < n)) (PreH8 : (0 <= scan)) (PreH9 : (scan <= unique_n)) (PreH10 : (0 <= unique_n)) (PreH11 : (unique_n <= read)) (PreH12 : (0 <= pivot_cur)) (PreH13 : (pivot_cur < n)) (PreH14 : (points_in_bound pts_cur )) (PreH15 : (point_dedup_scan_inv pts_l pts_cur read unique_n pivot_cur )) (PreH16 : (point_dedup_inner_scan_inv pts_cur unique_n read scan duplicate )) (PreH17 : (duplicate <> 0)),
  (PointArray.full pts n pts_cur )
  **  ((pivot_idx) # Int  |-> pivot_cur)
|--
  EX (pts_cur_2: (@list Point))  (pivot_cur_2: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (((@Zlength Point) (pts_l)) = n) ”
  &&  “ (((@Zlength Point) (pts_cur_2)) = n) ”
  &&  “ (0 <= (read + 1 )) ”
  &&  “ ((read + 1 ) <= n) ”
  &&  “ (0 <= unique_n) ”
  &&  “ (unique_n <= (read + 1 )) ”
  &&  “ (0 <= pivot_cur_2) ”
  &&  “ (pivot_cur_2 < n) ”
  &&  “ (points_in_bound pts_cur_2 ) ”
  &&  “ (point_dedup_scan_inv pts_l pts_cur_2 (read + 1 ) unique_n pivot_cur_2 ) ”
  &&  (PointArray.full pts n pts_cur_2 )
  **  ((pivot_idx) # Int  |-> pivot_cur_2)
) \/
(
forall (pts_l: (@list Point)) (n: Z) (pts_cur: (@list Point)) (pivot_cur: Z) (read: Z) (scan: Z) (unique_n: Z) (duplicate: Z)  (PreH1 : (scan >= unique_n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (((@Zlength Point) (pts_l)) = n)) (PreH5 : (((@Zlength Point) (pts_cur)) = n)) (PreH6 : (0 <= read)) (PreH7 : (read < n)) (PreH8 : (0 <= scan)) (PreH9 : (scan <= unique_n)) (PreH10 : (0 <= unique_n)) (PreH11 : (unique_n <= read)) (PreH12 : (0 <= pivot_cur)) (PreH13 : (pivot_cur < n)) (PreH14 : (points_in_bound pts_cur )) (PreH15 : (point_dedup_scan_inv pts_l pts_cur read unique_n pivot_cur )) (PreH16 : (point_dedup_inner_scan_inv pts_cur unique_n read scan duplicate )) (PreH17 : (duplicate <> 0)),
  TT && emp 
|--
  “ (point_dedup_scan_inv pts_l pts_cur (read + 1 ) unique_n pivot_cur ) ”
  &&  emp
).

Definition dedup_points_and_find_leftmost_entail_wit_5_5_split_goal_1 :=
forall (pts_l: (@list Point)) (n: Z) (pts_cur: (@list Point)) (pivot_cur: Z) (read: Z) (scan: Z) (unique_n: Z) (duplicate: Z)  (PreH1 : (scan >= unique_n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (((@Zlength Point) (pts_l)) = n)) (PreH5 : (((@Zlength Point) (pts_cur)) = n)) (PreH6 : (0 <= read)) (PreH7 : (read < n)) (PreH8 : (0 <= scan)) (PreH9 : (scan <= unique_n)) (PreH10 : (0 <= unique_n)) (PreH11 : (unique_n <= read)) (PreH12 : (0 <= pivot_cur)) (PreH13 : (pivot_cur < n)) (PreH14 : (points_in_bound pts_cur )) (PreH15 : (point_dedup_scan_inv pts_l pts_cur read unique_n pivot_cur )) (PreH16 : (point_dedup_inner_scan_inv pts_cur unique_n read scan duplicate )) (PreH17 : (duplicate <> 0)),
  (point_dedup_scan_inv pts_l pts_cur (read + 1 ) unique_n pivot_cur )
.

Definition dedup_points_and_find_leftmost_entail_wit_5_6 :=
(
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (pivot_idx: Z) (pts_cur: (@list Point)) (pivot_cur: Z) (read: Z) (scan: Z) (unique_n: Z) (duplicate: Z)  `(Inhabited Point) (PreH1 : ((point_y ((Znth scan pts_cur inhabitant))) = (point_y ((Znth read pts_cur inhabitant))))) (PreH2 : ((point_x ((Znth scan pts_cur inhabitant))) = (point_x ((Znth read pts_cur inhabitant))))) (PreH3 : (scan < unique_n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (((@Zlength Point) (pts_l)) = n)) (PreH7 : (((@Zlength Point) (pts_cur)) = n)) (PreH8 : (0 <= read)) (PreH9 : (read < n)) (PreH10 : (0 <= scan)) (PreH11 : (scan <= unique_n)) (PreH12 : (0 <= unique_n)) (PreH13 : (unique_n <= read)) (PreH14 : (0 <= pivot_cur)) (PreH15 : (pivot_cur < n)) (PreH16 : (points_in_bound pts_cur )) (PreH17 : (point_dedup_scan_inv pts_l pts_cur read unique_n pivot_cur )) (PreH18 : (point_dedup_inner_scan_inv pts_cur unique_n read scan duplicate )),
  (PointArray.full pts n pts_cur )
  **  ((pivot_idx) # Int  |-> pivot_cur)
|--
  EX (pts_cur_2: (@list Point))  (pivot_cur_2: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (((@Zlength Point) (pts_l)) = n) ”
  &&  “ (((@Zlength Point) (pts_cur_2)) = n) ”
  &&  “ (0 <= (read + 1 )) ”
  &&  “ ((read + 1 ) <= n) ”
  &&  “ (0 <= unique_n) ”
  &&  “ (unique_n <= (read + 1 )) ”
  &&  “ (0 <= pivot_cur_2) ”
  &&  “ (pivot_cur_2 < n) ”
  &&  “ (points_in_bound pts_cur_2 ) ”
  &&  “ (point_dedup_scan_inv pts_l pts_cur_2 (read + 1 ) unique_n pivot_cur_2 ) ”
  &&  (PointArray.full pts n pts_cur_2 )
  **  ((pivot_idx) # Int  |-> pivot_cur_2)
) \/
(
forall (pts_l: (@list Point)) (n: Z) (pts_cur: (@list Point)) (pivot_cur: Z) (read: Z) (scan: Z) (unique_n: Z) (duplicate: Z)  `(Inhabited Point) (PreH1 : ((point_y ((Znth scan pts_cur inhabitant))) = (point_y ((Znth read pts_cur inhabitant))))) (PreH2 : ((point_x ((Znth scan pts_cur inhabitant))) = (point_x ((Znth read pts_cur inhabitant))))) (PreH3 : (scan < unique_n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (((@Zlength Point) (pts_l)) = n)) (PreH7 : (((@Zlength Point) (pts_cur)) = n)) (PreH8 : (0 <= read)) (PreH9 : (read < n)) (PreH10 : (0 <= scan)) (PreH11 : (scan <= unique_n)) (PreH12 : (0 <= unique_n)) (PreH13 : (unique_n <= read)) (PreH14 : (0 <= pivot_cur)) (PreH15 : (pivot_cur < n)) (PreH16 : (points_in_bound pts_cur )) (PreH17 : (point_dedup_scan_inv pts_l pts_cur read unique_n pivot_cur )) (PreH18 : (point_dedup_inner_scan_inv pts_cur unique_n read scan duplicate )),
  TT && emp 
|--
  “ (point_dedup_scan_inv pts_l pts_cur (read + 1 ) unique_n pivot_cur ) ”
  &&  emp
).

Definition dedup_points_and_find_leftmost_entail_wit_5_6_split_goal_1 :=
forall (pts_l: (@list Point)) (n: Z) (pts_cur: (@list Point)) (pivot_cur: Z) (read: Z) (scan: Z) (unique_n: Z) (duplicate: Z)  `(Inhabited Point) (PreH1 : ((point_y ((Znth scan pts_cur inhabitant))) = (point_y ((Znth read pts_cur inhabitant))))) (PreH2 : ((point_x ((Znth scan pts_cur inhabitant))) = (point_x ((Znth read pts_cur inhabitant))))) (PreH3 : (scan < unique_n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (((@Zlength Point) (pts_l)) = n)) (PreH7 : (((@Zlength Point) (pts_cur)) = n)) (PreH8 : (0 <= read)) (PreH9 : (read < n)) (PreH10 : (0 <= scan)) (PreH11 : (scan <= unique_n)) (PreH12 : (0 <= unique_n)) (PreH13 : (unique_n <= read)) (PreH14 : (0 <= pivot_cur)) (PreH15 : (pivot_cur < n)) (PreH16 : (points_in_bound pts_cur )) (PreH17 : (point_dedup_scan_inv pts_l pts_cur read unique_n pivot_cur )) (PreH18 : (point_dedup_inner_scan_inv pts_cur unique_n read scan duplicate )),
  (point_dedup_scan_inv pts_l pts_cur (read + 1 ) unique_n pivot_cur )
.

Definition dedup_points_and_find_leftmost_return_wit_1 :=
(
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (pivot_idx: Z) (pts_cur: (@list Point)) (pivot_cur: Z) (read: Z) (unique_n: Z)  (PreH1 : (read >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (((@Zlength Point) (pts_l)) = n)) (PreH5 : (((@Zlength Point) (pts_cur)) = n)) (PreH6 : (0 <= read)) (PreH7 : (read <= n)) (PreH8 : (0 <= unique_n)) (PreH9 : (unique_n <= read)) (PreH10 : (0 <= pivot_cur)) (PreH11 : (pivot_cur < n)) (PreH12 : (points_in_bound pts_cur )) (PreH13 : (point_dedup_scan_inv pts_l pts_cur read unique_n pivot_cur )),
  (PointArray.full pts n pts_cur )
  **  ((pivot_idx) # Int  |-> pivot_cur)
|--
  EX (pts_out: (@list Point))  (pivot_out: Z) ,
  “ (1 <= unique_n) ”
  &&  “ (unique_n <= n) ”
  &&  “ (((@Zlength Point) (pts_out)) = n) ”
  &&  “ (0 <= pivot_out) ”
  &&  “ (pivot_out < unique_n) ”
  &&  “ (points_in_bound pts_out ) ”
  &&  “ (point_dedup_result pts_l pts_out unique_n pivot_out ) ”
  &&  (PointArray.full pts n pts_out )
  **  ((pivot_idx) # Int  |-> pivot_out)
) \/
(
forall (pts_l: (@list Point)) (n: Z) (pts_cur: (@list Point)) (pivot_cur: Z) (read: Z) (unique_n: Z)  (PreH1 : (read >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (((@Zlength Point) (pts_l)) = n)) (PreH5 : (((@Zlength Point) (pts_cur)) = n)) (PreH6 : (0 <= read)) (PreH7 : (read <= n)) (PreH8 : (0 <= unique_n)) (PreH9 : (unique_n <= read)) (PreH10 : (0 <= pivot_cur)) (PreH11 : (pivot_cur < n)) (PreH12 : (points_in_bound pts_cur )) (PreH13 : (point_dedup_scan_inv pts_l pts_cur read unique_n pivot_cur )),
  TT && emp 
|--
  “ (point_dedup_result pts_l pts_cur unique_n pivot_cur ) ”
  &&  “ (pivot_cur < unique_n) ”
  &&  “ (1 <= unique_n) ”
  &&  emp
).

Definition dedup_points_and_find_leftmost_return_wit_1_split_goal_1 :=
forall (pts_l: (@list Point)) (n: Z) (pts_cur: (@list Point)) (pivot_cur: Z) (read: Z) (unique_n: Z)  (PreH1 : (read >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (((@Zlength Point) (pts_l)) = n)) (PreH5 : (((@Zlength Point) (pts_cur)) = n)) (PreH6 : (0 <= read)) (PreH7 : (read <= n)) (PreH8 : (0 <= unique_n)) (PreH9 : (unique_n <= read)) (PreH10 : (0 <= pivot_cur)) (PreH11 : (pivot_cur < n)) (PreH12 : (points_in_bound pts_cur )) (PreH13 : (point_dedup_scan_inv pts_l pts_cur read unique_n pivot_cur )),
  (point_dedup_result pts_l pts_cur unique_n pivot_cur )
.

Definition dedup_points_and_find_leftmost_return_wit_1_split_goal_2 :=
forall (pts_l: (@list Point)) (n: Z) (pts_cur: (@list Point)) (pivot_cur: Z) (read: Z) (unique_n: Z)  (PreH1 : (read >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (((@Zlength Point) (pts_l)) = n)) (PreH5 : (((@Zlength Point) (pts_cur)) = n)) (PreH6 : (0 <= read)) (PreH7 : (read <= n)) (PreH8 : (0 <= unique_n)) (PreH9 : (unique_n <= read)) (PreH10 : (0 <= pivot_cur)) (PreH11 : (pivot_cur < n)) (PreH12 : (points_in_bound pts_cur )) (PreH13 : (point_dedup_scan_inv pts_l pts_cur read unique_n pivot_cur )),
  (pivot_cur < unique_n)
.

Definition dedup_points_and_find_leftmost_return_wit_1_split_goal_3 :=
forall (pts_l: (@list Point)) (n: Z) (pts_cur: (@list Point)) (pivot_cur: Z) (read: Z) (unique_n: Z)  (PreH1 : (read >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (((@Zlength Point) (pts_l)) = n)) (PreH5 : (((@Zlength Point) (pts_cur)) = n)) (PreH6 : (0 <= read)) (PreH7 : (read <= n)) (PreH8 : (0 <= unique_n)) (PreH9 : (unique_n <= read)) (PreH10 : (0 <= pivot_cur)) (PreH11 : (pivot_cur < n)) (PreH12 : (points_in_bound pts_cur )) (PreH13 : (point_dedup_scan_inv pts_l pts_cur read unique_n pivot_cur )),
  (1 <= unique_n)
.

Definition dedup_points_and_find_leftmost_partial_solve_wit_1 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (pivot_idx: Z) (pts_cur: (@list Point)) (pivot_cur: Z) (read: Z) (scan: Z) (unique_n: Z) (duplicate: Z)  `(Inhabited Point) (PreH1 : (scan < unique_n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (((@Zlength Point) (pts_l)) = n)) (PreH5 : (((@Zlength Point) (pts_cur)) = n)) (PreH6 : (0 <= read)) (PreH7 : (read < n)) (PreH8 : (0 <= scan)) (PreH9 : (scan <= unique_n)) (PreH10 : (0 <= unique_n)) (PreH11 : (unique_n <= read)) (PreH12 : (0 <= pivot_cur)) (PreH13 : (pivot_cur < n)) (PreH14 : (points_in_bound pts_cur )) (PreH15 : (point_dedup_scan_inv pts_l pts_cur read unique_n pivot_cur )) (PreH16 : (point_dedup_inner_scan_inv pts_cur unique_n read scan duplicate )),
  (PointArray.full pts n pts_cur )
  **  ((pivot_idx) # Int  |-> pivot_cur)
|--
  “ (scan < unique_n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (((@Zlength Point) (pts_l)) = n) ”
  &&  “ (((@Zlength Point) (pts_cur)) = n) ”
  &&  “ (0 <= read) ”
  &&  “ (read < n) ”
  &&  “ (0 <= scan) ”
  &&  “ (scan <= unique_n) ”
  &&  “ (0 <= unique_n) ”
  &&  “ (unique_n <= read) ”
  &&  “ (0 <= pivot_cur) ”
  &&  “ (pivot_cur < n) ”
  &&  “ (points_in_bound pts_cur ) ”
  &&  “ (point_dedup_scan_inv pts_l pts_cur read unique_n pivot_cur ) ”
  &&  “ (point_dedup_inner_scan_inv pts_cur unique_n read scan duplicate ) ”
  &&  ((&(((pts + (scan * sizeof( "Point" ))))  # "Point" ->ₛ "x")) # Int  |-> (point_x ((Znth scan pts_cur inhabitant))))
  **  (PointArray.missing_i pts scan 0 n pts_cur )
  **  ((&(((pts + (scan * sizeof( "Point" ))))  # "Point" ->ₛ "y")) # Int  |-> (point_y ((Znth scan pts_cur inhabitant))))
  **  ((pivot_idx) # Int  |-> pivot_cur)
.

Definition dedup_points_and_find_leftmost_partial_solve_wit_2 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (pivot_idx: Z) (pts_cur: (@list Point)) (pivot_cur: Z) (read: Z) (scan: Z) (unique_n: Z) (duplicate: Z)  `(Inhabited Point) (PreH1 : (scan < unique_n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (((@Zlength Point) (pts_l)) = n)) (PreH5 : (((@Zlength Point) (pts_cur)) = n)) (PreH6 : (0 <= read)) (PreH7 : (read < n)) (PreH8 : (0 <= scan)) (PreH9 : (scan <= unique_n)) (PreH10 : (0 <= unique_n)) (PreH11 : (unique_n <= read)) (PreH12 : (0 <= pivot_cur)) (PreH13 : (pivot_cur < n)) (PreH14 : (points_in_bound pts_cur )) (PreH15 : (point_dedup_scan_inv pts_l pts_cur read unique_n pivot_cur )) (PreH16 : (point_dedup_inner_scan_inv pts_cur unique_n read scan duplicate )),
  (PointArray.full pts n pts_cur )
  **  ((pivot_idx) # Int  |-> pivot_cur)
|--
  “ (scan < unique_n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (((@Zlength Point) (pts_l)) = n) ”
  &&  “ (((@Zlength Point) (pts_cur)) = n) ”
  &&  “ (0 <= read) ”
  &&  “ (read < n) ”
  &&  “ (0 <= scan) ”
  &&  “ (scan <= unique_n) ”
  &&  “ (0 <= unique_n) ”
  &&  “ (unique_n <= read) ”
  &&  “ (0 <= pivot_cur) ”
  &&  “ (pivot_cur < n) ”
  &&  “ (points_in_bound pts_cur ) ”
  &&  “ (point_dedup_scan_inv pts_l pts_cur read unique_n pivot_cur ) ”
  &&  “ (point_dedup_inner_scan_inv pts_cur unique_n read scan duplicate ) ”
  &&  ((&(((pts + (read * sizeof( "Point" ))))  # "Point" ->ₛ "x")) # Int  |-> (point_x ((Znth read pts_cur inhabitant))))
  **  (PointArray.missing_i pts read 0 n pts_cur )
  **  ((&(((pts + (read * sizeof( "Point" ))))  # "Point" ->ₛ "y")) # Int  |-> (point_y ((Znth read pts_cur inhabitant))))
  **  ((pivot_idx) # Int  |-> pivot_cur)
.

Definition dedup_points_and_find_leftmost_partial_solve_wit_3 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (pivot_idx: Z) (pts_cur: (@list Point)) (pivot_cur: Z) (read: Z) (scan: Z) (unique_n: Z) (duplicate: Z)  `(Inhabited Point) (PreH1 : ((point_x ((Znth scan pts_cur inhabitant))) = (point_x ((Znth read pts_cur inhabitant))))) (PreH2 : (scan < unique_n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (((@Zlength Point) (pts_l)) = n)) (PreH6 : (((@Zlength Point) (pts_cur)) = n)) (PreH7 : (0 <= read)) (PreH8 : (read < n)) (PreH9 : (0 <= scan)) (PreH10 : (scan <= unique_n)) (PreH11 : (0 <= unique_n)) (PreH12 : (unique_n <= read)) (PreH13 : (0 <= pivot_cur)) (PreH14 : (pivot_cur < n)) (PreH15 : (points_in_bound pts_cur )) (PreH16 : (point_dedup_scan_inv pts_l pts_cur read unique_n pivot_cur )) (PreH17 : (point_dedup_inner_scan_inv pts_cur unique_n read scan duplicate )),
  (PointArray.full pts n pts_cur )
  **  ((pivot_idx) # Int  |-> pivot_cur)
|--
  “ ((point_x ((Znth scan pts_cur inhabitant))) = (point_x ((Znth read pts_cur inhabitant)))) ”
  &&  “ (scan < unique_n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (((@Zlength Point) (pts_l)) = n) ”
  &&  “ (((@Zlength Point) (pts_cur)) = n) ”
  &&  “ (0 <= read) ”
  &&  “ (read < n) ”
  &&  “ (0 <= scan) ”
  &&  “ (scan <= unique_n) ”
  &&  “ (0 <= unique_n) ”
  &&  “ (unique_n <= read) ”
  &&  “ (0 <= pivot_cur) ”
  &&  “ (pivot_cur < n) ”
  &&  “ (points_in_bound pts_cur ) ”
  &&  “ (point_dedup_scan_inv pts_l pts_cur read unique_n pivot_cur ) ”
  &&  “ (point_dedup_inner_scan_inv pts_cur unique_n read scan duplicate ) ”
  &&  ((&(((pts + (scan * sizeof( "Point" ))))  # "Point" ->ₛ "y")) # Int  |-> (point_y ((Znth scan pts_cur inhabitant))))
  **  (PointArray.missing_i pts scan 0 n pts_cur )
  **  ((&(((pts + (scan * sizeof( "Point" ))))  # "Point" ->ₛ "x")) # Int  |-> (point_x ((Znth scan pts_cur inhabitant))))
  **  ((pivot_idx) # Int  |-> pivot_cur)
.

Definition dedup_points_and_find_leftmost_partial_solve_wit_4 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (pivot_idx: Z) (pts_cur: (@list Point)) (pivot_cur: Z) (read: Z) (scan: Z) (unique_n: Z) (duplicate: Z)  `(Inhabited Point) (PreH1 : ((point_x ((Znth scan pts_cur inhabitant))) = (point_x ((Znth read pts_cur inhabitant))))) (PreH2 : (scan < unique_n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (((@Zlength Point) (pts_l)) = n)) (PreH6 : (((@Zlength Point) (pts_cur)) = n)) (PreH7 : (0 <= read)) (PreH8 : (read < n)) (PreH9 : (0 <= scan)) (PreH10 : (scan <= unique_n)) (PreH11 : (0 <= unique_n)) (PreH12 : (unique_n <= read)) (PreH13 : (0 <= pivot_cur)) (PreH14 : (pivot_cur < n)) (PreH15 : (points_in_bound pts_cur )) (PreH16 : (point_dedup_scan_inv pts_l pts_cur read unique_n pivot_cur )) (PreH17 : (point_dedup_inner_scan_inv pts_cur unique_n read scan duplicate )),
  (PointArray.full pts n pts_cur )
  **  ((pivot_idx) # Int  |-> pivot_cur)
|--
  “ ((point_x ((Znth scan pts_cur inhabitant))) = (point_x ((Znth read pts_cur inhabitant)))) ”
  &&  “ (scan < unique_n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (((@Zlength Point) (pts_l)) = n) ”
  &&  “ (((@Zlength Point) (pts_cur)) = n) ”
  &&  “ (0 <= read) ”
  &&  “ (read < n) ”
  &&  “ (0 <= scan) ”
  &&  “ (scan <= unique_n) ”
  &&  “ (0 <= unique_n) ”
  &&  “ (unique_n <= read) ”
  &&  “ (0 <= pivot_cur) ”
  &&  “ (pivot_cur < n) ”
  &&  “ (points_in_bound pts_cur ) ”
  &&  “ (point_dedup_scan_inv pts_l pts_cur read unique_n pivot_cur ) ”
  &&  “ (point_dedup_inner_scan_inv pts_cur unique_n read scan duplicate ) ”
  &&  ((&(((pts + (read * sizeof( "Point" ))))  # "Point" ->ₛ "y")) # Int  |-> (point_y ((Znth read pts_cur inhabitant))))
  **  (PointArray.missing_i pts read 0 n pts_cur )
  **  ((&(((pts + (read * sizeof( "Point" ))))  # "Point" ->ₛ "x")) # Int  |-> (point_x ((Znth read pts_cur inhabitant))))
  **  ((pivot_idx) # Int  |-> pivot_cur)
.

Definition dedup_points_and_find_leftmost_partial_solve_wit_5 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (pivot_idx: Z) (pts_cur: (@list Point)) (pivot_cur: Z) (read: Z) (scan: Z) (unique_n: Z) (duplicate: Z)  (PreH1 : (read <> unique_n)) (PreH2 : (scan >= unique_n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (((@Zlength Point) (pts_l)) = n)) (PreH6 : (((@Zlength Point) (pts_cur)) = n)) (PreH7 : (0 <= read)) (PreH8 : (read < n)) (PreH9 : (0 <= scan)) (PreH10 : (scan <= unique_n)) (PreH11 : (0 <= unique_n)) (PreH12 : (unique_n <= read)) (PreH13 : (0 <= pivot_cur)) (PreH14 : (pivot_cur < n)) (PreH15 : (points_in_bound pts_cur )) (PreH16 : (point_dedup_scan_inv pts_l pts_cur read unique_n pivot_cur )) (PreH17 : (point_dedup_inner_scan_inv pts_cur unique_n read scan duplicate )) (PreH18 : (duplicate = 0)),
  (PointArray.full pts n pts_cur )
  **  ((pivot_idx) # Int  |-> pivot_cur)
|--
  “ (0 <= unique_n) ”
  &&  “ (unique_n < n) ”
  &&  “ (0 <= read) ”
  &&  “ (read < n) ”
  &&  “ (unique_n <> read) ”
  &&  “ (((@Zlength Point) (pts_cur)) = n) ”
  &&  “ (read <> unique_n) ”
  &&  “ (scan >= unique_n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (((@Zlength Point) (pts_l)) = n) ”
  &&  “ (((@Zlength Point) (pts_cur)) = n) ”
  &&  “ (0 <= read) ”
  &&  “ (read < n) ”
  &&  “ (0 <= scan) ”
  &&  “ (scan <= unique_n) ”
  &&  “ (0 <= unique_n) ”
  &&  “ (unique_n <= read) ”
  &&  “ (0 <= pivot_cur) ”
  &&  “ (pivot_cur < n) ”
  &&  “ (points_in_bound pts_cur ) ”
  &&  “ (point_dedup_scan_inv pts_l pts_cur read unique_n pivot_cur ) ”
  &&  “ (point_dedup_inner_scan_inv pts_cur unique_n read scan duplicate ) ”
  &&  “ (duplicate = 0) ”
  &&  (PointArray.full pts n pts_cur )
  **  ((pivot_idx) # Int  |-> pivot_cur)
.

Definition dedup_points_and_find_leftmost_partial_solve_wit_6 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (pivot_idx: Z) (pts_cur: (@list Point)) (pivot_cur: Z) (read: Z) (unique_n: Z)  `(Inhabited Point) (PreH1 : (unique_n <> 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (((@Zlength Point) (pts_l)) = n)) (PreH5 : (((@Zlength Point) (pts_cur)) = n)) (PreH6 : (0 <= read)) (PreH7 : (read < n)) (PreH8 : (0 <= unique_n)) (PreH9 : (unique_n <= read)) (PreH10 : (0 <= pivot_cur)) (PreH11 : (pivot_cur < n)) (PreH12 : (points_in_bound pts_cur )) (PreH13 : (point_permutation pts_l pts_cur )) (PreH14 : (point_no_dup_prefix pts_cur (unique_n + 1 ) )) (PreH15 : (point_prefix_represents_range pts_cur (unique_n + 1 ) (unique_n + 1 ) (read + 1 ) )) (PreH16 : (point_leftmost_prefix pts_cur pivot_cur unique_n )),
  (PointArray.full pts n pts_cur )
  **  ((pivot_idx) # Int  |-> pivot_cur)
|--
  “ (unique_n <> 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (((@Zlength Point) (pts_l)) = n) ”
  &&  “ (((@Zlength Point) (pts_cur)) = n) ”
  &&  “ (0 <= read) ”
  &&  “ (read < n) ”
  &&  “ (0 <= unique_n) ”
  &&  “ (unique_n <= read) ”
  &&  “ (0 <= pivot_cur) ”
  &&  “ (pivot_cur < n) ”
  &&  “ (points_in_bound pts_cur ) ”
  &&  “ (point_permutation pts_l pts_cur ) ”
  &&  “ (point_no_dup_prefix pts_cur (unique_n + 1 ) ) ”
  &&  “ (point_prefix_represents_range pts_cur (unique_n + 1 ) (unique_n + 1 ) (read + 1 ) ) ”
  &&  “ (point_leftmost_prefix pts_cur pivot_cur unique_n ) ”
  &&  ((&(((pts + (unique_n * sizeof( "Point" ))))  # "Point" ->ₛ "x")) # Int  |-> (point_x ((Znth unique_n pts_cur inhabitant))))
  **  (PointArray.missing_i pts unique_n 0 n pts_cur )
  **  ((&(((pts + (unique_n * sizeof( "Point" ))))  # "Point" ->ₛ "y")) # Int  |-> (point_y ((Znth unique_n pts_cur inhabitant))))
  **  ((pivot_idx) # Int  |-> pivot_cur)
.

Definition dedup_points_and_find_leftmost_partial_solve_wit_7 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (pivot_idx: Z) (pts_cur: (@list Point)) (pivot_cur: Z) (read: Z) (unique_n: Z)  `(Inhabited Point) (PreH1 : (unique_n <> 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (((@Zlength Point) (pts_l)) = n)) (PreH5 : (((@Zlength Point) (pts_cur)) = n)) (PreH6 : (0 <= read)) (PreH7 : (read < n)) (PreH8 : (0 <= unique_n)) (PreH9 : (unique_n <= read)) (PreH10 : (0 <= pivot_cur)) (PreH11 : (pivot_cur < n)) (PreH12 : (points_in_bound pts_cur )) (PreH13 : (point_permutation pts_l pts_cur )) (PreH14 : (point_no_dup_prefix pts_cur (unique_n + 1 ) )) (PreH15 : (point_prefix_represents_range pts_cur (unique_n + 1 ) (unique_n + 1 ) (read + 1 ) )) (PreH16 : (point_leftmost_prefix pts_cur pivot_cur unique_n )),
  (PointArray.full pts n pts_cur )
  **  ((pivot_idx) # Int  |-> pivot_cur)
|--
  “ (unique_n <> 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (((@Zlength Point) (pts_l)) = n) ”
  &&  “ (((@Zlength Point) (pts_cur)) = n) ”
  &&  “ (0 <= read) ”
  &&  “ (read < n) ”
  &&  “ (0 <= unique_n) ”
  &&  “ (unique_n <= read) ”
  &&  “ (0 <= pivot_cur) ”
  &&  “ (pivot_cur < n) ”
  &&  “ (points_in_bound pts_cur ) ”
  &&  “ (point_permutation pts_l pts_cur ) ”
  &&  “ (point_no_dup_prefix pts_cur (unique_n + 1 ) ) ”
  &&  “ (point_prefix_represents_range pts_cur (unique_n + 1 ) (unique_n + 1 ) (read + 1 ) ) ”
  &&  “ (point_leftmost_prefix pts_cur pivot_cur unique_n ) ”
  &&  ((&(((pts + (unique_n * sizeof( "Point" ))))  # "Point" ->ₛ "y")) # Int  |-> (point_y ((Znth unique_n pts_cur inhabitant))))
  **  (PointArray.missing_i pts unique_n 0 n pts_cur )
  **  ((&(((pts + (unique_n * sizeof( "Point" ))))  # "Point" ->ₛ "x")) # Int  |-> (point_x ((Znth unique_n pts_cur inhabitant))))
  **  ((pivot_idx) # Int  |-> pivot_cur)
.

Definition dedup_points_and_find_leftmost_partial_solve_wit_8 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (pivot_idx: Z) (pts_cur: (@list Point)) (pivot_cur: Z) (read: Z) (unique_n: Z)  `(Inhabited Point) (PreH1 : (unique_n <> 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (((@Zlength Point) (pts_l)) = n)) (PreH5 : (((@Zlength Point) (pts_cur)) = n)) (PreH6 : (0 <= read)) (PreH7 : (read < n)) (PreH8 : (0 <= unique_n)) (PreH9 : (unique_n <= read)) (PreH10 : (0 <= pivot_cur)) (PreH11 : (pivot_cur < n)) (PreH12 : (points_in_bound pts_cur )) (PreH13 : (point_permutation pts_l pts_cur )) (PreH14 : (point_no_dup_prefix pts_cur (unique_n + 1 ) )) (PreH15 : (point_prefix_represents_range pts_cur (unique_n + 1 ) (unique_n + 1 ) (read + 1 ) )) (PreH16 : (point_leftmost_prefix pts_cur pivot_cur unique_n )),
  (PointArray.full pts n pts_cur )
  **  ((pivot_idx) # Int  |-> pivot_cur)
|--
  “ (unique_n <> 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (((@Zlength Point) (pts_l)) = n) ”
  &&  “ (((@Zlength Point) (pts_cur)) = n) ”
  &&  “ (0 <= read) ”
  &&  “ (read < n) ”
  &&  “ (0 <= unique_n) ”
  &&  “ (unique_n <= read) ”
  &&  “ (0 <= pivot_cur) ”
  &&  “ (pivot_cur < n) ”
  &&  “ (points_in_bound pts_cur ) ”
  &&  “ (point_permutation pts_l pts_cur ) ”
  &&  “ (point_no_dup_prefix pts_cur (unique_n + 1 ) ) ”
  &&  “ (point_prefix_represents_range pts_cur (unique_n + 1 ) (unique_n + 1 ) (read + 1 ) ) ”
  &&  “ (point_leftmost_prefix pts_cur pivot_cur unique_n ) ”
  &&  ((&(((pts + (pivot_cur * sizeof( "Point" ))))  # "Point" ->ₛ "x")) # Int  |-> (point_x ((Znth pivot_cur pts_cur inhabitant))))
  **  (PointArray.missing_i pts pivot_cur 0 n pts_cur )
  **  ((&(((pts + (pivot_cur * sizeof( "Point" ))))  # "Point" ->ₛ "y")) # Int  |-> (point_y ((Znth pivot_cur pts_cur inhabitant))))
  **  ((pivot_idx) # Int  |-> pivot_cur)
.

Definition dedup_points_and_find_leftmost_partial_solve_wit_9 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (pivot_idx: Z) (pts_cur: (@list Point)) (pivot_cur: Z) (read: Z) (unique_n: Z)  `(Inhabited Point) (PreH1 : (unique_n <> 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (((@Zlength Point) (pts_l)) = n)) (PreH5 : (((@Zlength Point) (pts_cur)) = n)) (PreH6 : (0 <= read)) (PreH7 : (read < n)) (PreH8 : (0 <= unique_n)) (PreH9 : (unique_n <= read)) (PreH10 : (0 <= pivot_cur)) (PreH11 : (pivot_cur < n)) (PreH12 : (points_in_bound pts_cur )) (PreH13 : (point_permutation pts_l pts_cur )) (PreH14 : (point_no_dup_prefix pts_cur (unique_n + 1 ) )) (PreH15 : (point_prefix_represents_range pts_cur (unique_n + 1 ) (unique_n + 1 ) (read + 1 ) )) (PreH16 : (point_leftmost_prefix pts_cur pivot_cur unique_n )),
  (PointArray.full pts n pts_cur )
  **  ((pivot_idx) # Int  |-> pivot_cur)
|--
  “ (unique_n <> 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (((@Zlength Point) (pts_l)) = n) ”
  &&  “ (((@Zlength Point) (pts_cur)) = n) ”
  &&  “ (0 <= read) ”
  &&  “ (read < n) ”
  &&  “ (0 <= unique_n) ”
  &&  “ (unique_n <= read) ”
  &&  “ (0 <= pivot_cur) ”
  &&  “ (pivot_cur < n) ”
  &&  “ (points_in_bound pts_cur ) ”
  &&  “ (point_permutation pts_l pts_cur ) ”
  &&  “ (point_no_dup_prefix pts_cur (unique_n + 1 ) ) ”
  &&  “ (point_prefix_represents_range pts_cur (unique_n + 1 ) (unique_n + 1 ) (read + 1 ) ) ”
  &&  “ (point_leftmost_prefix pts_cur pivot_cur unique_n ) ”
  &&  ((&(((pts + (pivot_cur * sizeof( "Point" ))))  # "Point" ->ₛ "y")) # Int  |-> (point_y ((Znth pivot_cur pts_cur inhabitant))))
  **  (PointArray.missing_i pts pivot_cur 0 n pts_cur )
  **  ((&(((pts + (pivot_cur * sizeof( "Point" ))))  # "Point" ->ₛ "x")) # Int  |-> (point_x ((Znth pivot_cur pts_cur inhabitant))))
  **  ((pivot_idx) # Int  |-> pivot_cur)
.

Definition dedup_points_and_find_leftmost_partial_solve_wit_10 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (pivot_idx: Z) (pts_cur: (@list Point)) (pivot_cur: Z) (read: Z) (unique_n: Z)  (PreH1 : (unique_n <> 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (((@Zlength Point) (pts_l)) = n)) (PreH5 : (((@Zlength Point) (pts_cur)) = n)) (PreH6 : (0 <= read)) (PreH7 : (read < n)) (PreH8 : (0 <= unique_n)) (PreH9 : (unique_n <= read)) (PreH10 : (0 <= pivot_cur)) (PreH11 : (pivot_cur < n)) (PreH12 : (points_in_bound pts_cur )) (PreH13 : (point_permutation pts_l pts_cur )) (PreH14 : (point_no_dup_prefix pts_cur (unique_n + 1 ) )) (PreH15 : (point_prefix_represents_range pts_cur (unique_n + 1 ) (unique_n + 1 ) (read + 1 ) )) (PreH16 : (point_leftmost_prefix pts_cur pivot_cur unique_n )),
  (PointArray.full pts n pts_cur )
  **  ((pivot_idx) # Int  |-> pivot_cur)
|--
  “ (unique_n <> 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (((@Zlength Point) (pts_l)) = n) ”
  &&  “ (((@Zlength Point) (pts_cur)) = n) ”
  &&  “ (0 <= read) ”
  &&  “ (read < n) ”
  &&  “ (0 <= unique_n) ”
  &&  “ (unique_n <= read) ”
  &&  “ (0 <= pivot_cur) ”
  &&  “ (pivot_cur < n) ”
  &&  “ (points_in_bound pts_cur ) ”
  &&  “ (point_permutation pts_l pts_cur ) ”
  &&  “ (point_no_dup_prefix pts_cur (unique_n + 1 ) ) ”
  &&  “ (point_prefix_represents_range pts_cur (unique_n + 1 ) (unique_n + 1 ) (read + 1 ) ) ”
  &&  “ (point_leftmost_prefix pts_cur pivot_cur unique_n ) ”
  &&  (PointArray.full pts n pts_cur )
  **  ((pivot_idx) # Int  |-> pivot_cur)
.

(*----- Function graham_scan_dedup -----*)

Definition graham_scan_dedup_safety_wit_1 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (hull: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 50000)) (PreH3 : (((@Zlength Point) (pts_l)) = n)) (PreH4 : (points_in_bound pts_l )) (PreH5 : (points_not_all_same pts_l )),
  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  (PointArray.full pts n pts_l )
  **  (PointArray.undef_full hull n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition graham_scan_dedup_safety_wit_2 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (hull: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 50000)) (PreH3 : (((@Zlength Point) (pts_l)) = n)) (PreH4 : (points_in_bound pts_l )) (PreH5 : (points_not_all_same pts_l )),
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

Definition graham_scan_dedup_safety_wit_3 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (hull: Z) (pts_dedup: (@list Point)) (pivot_out: Z) (unique_n: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 50000)) (PreH3 : (((@Zlength Point) (pts_l)) = n)) (PreH4 : (points_in_bound pts_l )) (PreH5 : (points_not_all_same pts_l )) (PreH6 : (((@Zlength Point) (pts_dedup)) = n)) (PreH7 : (points_in_bound pts_dedup )) (PreH8 : (point_dedup_result pts_l pts_dedup unique_n pivot_out )) (PreH9 : (0 <= pivot_out)) (PreH10 : (pivot_out < unique_n)) (PreH11 : (unique_n <= n)) (PreH12 : (2 <= unique_n)),
  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pivot_idx" ) )) # Int  |-> pivot_out)
  **  ((( &( "unique_n" ) )) # Int  |-> unique_n)
  **  (PointArray.full pts n pts_dedup )
  **  (PointArray.undef_full hull n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition graham_scan_dedup_safety_wit_4 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (hull: Z) (pts_dedup: (@list Point)) (pivot_out: Z) (unique_n: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 50000)) (PreH3 : (((@Zlength Point) (pts_l)) = n)) (PreH4 : (points_in_bound pts_l )) (PreH5 : (points_not_all_same pts_l )) (PreH6 : (((@Zlength Point) (pts_dedup)) = n)) (PreH7 : (points_in_bound pts_dedup )) (PreH8 : (point_dedup_result pts_l pts_dedup unique_n pivot_out )) (PreH9 : (0 <= pivot_out)) (PreH10 : (pivot_out < unique_n)) (PreH11 : (unique_n <= n)) (PreH12 : (2 <= unique_n)),
  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pivot_idx" ) )) # Int  |-> pivot_out)
  **  ((( &( "unique_n" ) )) # Int  |-> unique_n)
  **  (PointArray.full pts n pts_dedup )
  **  (PointArray.undef_full hull n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition graham_scan_dedup_safety_wit_5 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (hull: Z) (pts_dedup: (@list Point)) (pivot_out: Z) (unique_n: Z)  (PreH1 : (pivot_out <> 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (((@Zlength Point) (pts_l)) = n)) (PreH5 : (points_in_bound pts_l )) (PreH6 : (points_not_all_same pts_l )) (PreH7 : (((@Zlength Point) (pts_dedup)) = n)) (PreH8 : (points_in_bound pts_dedup )) (PreH9 : (point_dedup_result pts_l pts_dedup unique_n pivot_out )) (PreH10 : (0 <= pivot_out)) (PreH11 : (pivot_out < unique_n)) (PreH12 : (unique_n <= n)) (PreH13 : (2 <= unique_n)),
  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pivot_idx" ) )) # Int  |-> pivot_out)
  **  ((( &( "unique_n" ) )) # Int  |-> unique_n)
  **  (PointArray.full pts n pts_dedup )
  **  (PointArray.undef_full hull n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition graham_scan_dedup_safety_wit_6 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (hull: Z) (pts_dedup: (@list Point)) (pivot_out: Z) (unique_n: Z)  (PreH1 : (((@Zlength Point) (pts_dedup)) = n)) (PreH2 : (pivot_out <> 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (((@Zlength Point) (pts_l)) = n)) (PreH6 : (points_in_bound pts_l )) (PreH7 : (points_not_all_same pts_l )) (PreH8 : (((@Zlength Point) (pts_dedup)) = n)) (PreH9 : (points_in_bound pts_dedup )) (PreH10 : (point_dedup_result pts_l pts_dedup unique_n pivot_out )) (PreH11 : (0 <= pivot_out)) (PreH12 : (pivot_out < unique_n)) (PreH13 : (unique_n <= n)) (PreH14 : (2 <= unique_n)),
  ((( &( "gx" ) )) # Int  |->_)
  **  (PointArray.full pts n (point_swap (pts_dedup) (0) (pivot_out)) )
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pivot_idx" ) )) # Int  |-> pivot_out)
  **  ((( &( "unique_n" ) )) # Int  |-> unique_n)
  **  (PointArray.undef_full hull n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition graham_scan_dedup_safety_wit_7 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (hull: Z) (pts_dedup: (@list Point)) (pivot_out: Z) (unique_n: Z)  (PreH1 : (pivot_out = 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (((@Zlength Point) (pts_l)) = n)) (PreH5 : (points_in_bound pts_l )) (PreH6 : (points_not_all_same pts_l )) (PreH7 : (((@Zlength Point) (pts_dedup)) = n)) (PreH8 : (points_in_bound pts_dedup )) (PreH9 : (point_dedup_result pts_l pts_dedup unique_n pivot_out )) (PreH10 : (0 <= pivot_out)) (PreH11 : (pivot_out < unique_n)) (PreH12 : (unique_n <= n)) (PreH13 : (2 <= unique_n)),
  ((( &( "gx" ) )) # Int  |->_)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pivot_idx" ) )) # Int  |-> pivot_out)
  **  ((( &( "unique_n" ) )) # Int  |-> unique_n)
  **  (PointArray.full pts n pts_dedup )
  **  (PointArray.undef_full hull n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition graham_scan_dedup_safety_wit_8 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (hull: Z) (pts_dedup: (@list Point)) (pivot_out: Z) (unique_n: Z)  `(Inhabited Point) (PreH1 : (((@Zlength Point) (pts_dedup)) = n)) (PreH2 : (pivot_out <> 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (((@Zlength Point) (pts_l)) = n)) (PreH6 : (points_in_bound pts_l )) (PreH7 : (points_not_all_same pts_l )) (PreH8 : (((@Zlength Point) (pts_dedup)) = n)) (PreH9 : (points_in_bound pts_dedup )) (PreH10 : (point_dedup_result pts_l pts_dedup unique_n pivot_out )) (PreH11 : (0 <= pivot_out)) (PreH12 : (pivot_out < unique_n)) (PreH13 : (unique_n <= n)) (PreH14 : (2 <= unique_n)),
  ((( &( "gy" ) )) # Int  |->_)
  **  (PointArray.full pts n (point_swap (pts_dedup) (0) (pivot_out)) )
  **  ((( &( "gx" ) )) # Int  |-> (point_x ((Znth 0 (point_swap (pts_dedup) (0) (pivot_out)) inhabitant))))
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pivot_idx" ) )) # Int  |-> pivot_out)
  **  ((( &( "unique_n" ) )) # Int  |-> unique_n)
  **  (PointArray.undef_full hull n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition graham_scan_dedup_safety_wit_9 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (hull: Z) (pts_dedup: (@list Point)) (pivot_out: Z) (unique_n: Z)  `(Inhabited Point) (PreH1 : (pivot_out = 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (((@Zlength Point) (pts_l)) = n)) (PreH5 : (points_in_bound pts_l )) (PreH6 : (points_not_all_same pts_l )) (PreH7 : (((@Zlength Point) (pts_dedup)) = n)) (PreH8 : (points_in_bound pts_dedup )) (PreH9 : (point_dedup_result pts_l pts_dedup unique_n pivot_out )) (PreH10 : (0 <= pivot_out)) (PreH11 : (pivot_out < unique_n)) (PreH12 : (unique_n <= n)) (PreH13 : (2 <= unique_n)),
  ((( &( "gy" ) )) # Int  |->_)
  **  (PointArray.full pts n pts_dedup )
  **  ((( &( "gx" ) )) # Int  |-> (point_x ((Znth 0 pts_dedup inhabitant))))
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pivot_idx" ) )) # Int  |-> pivot_out)
  **  ((( &( "unique_n" ) )) # Int  |-> unique_n)
  **  (PointArray.undef_full hull n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition graham_scan_dedup_safety_wit_10 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (hull: Z) (pts_dedup: (@list Point)) (pts_pivot: (@list Point)) (unique_prefix: (@list Point)) (suffix: (@list Point)) (pivot0: Point) (unique_n: Z) (gy: Z) (gx: Z) (pivot_idx: Z)  `(Inhabited Point) (PreH1 : (2 <= unique_n)) (PreH2 : (unique_n <= n)) (PreH3 : (n <= 50000)) (PreH4 : (1 <= (unique_n - 1 ))) (PreH5 : ((unique_n - 1 ) < INT_MAX)) (PreH6 : (((unique_n - 1 ) + 1 ) <= n)) (PreH7 : (pivot0 = (point_mk (gx) (gy)))) (PreH8 : (pts_pivot = (point_swap (pts_dedup) (0) (pivot_idx)))) (PreH9 : (((@Zlength Point) (pts_dedup)) = n)) (PreH10 : (((@Zlength Point) (pts_pivot)) = n)) (PreH11 : (((@Zlength Point) (unique_prefix)) = unique_n)) (PreH12 : (unique_prefix = ((@sublist Point) (0) (unique_n) (pts_pivot)))) (PreH13 : (suffix = ((@sublist Point) (unique_n) (n) (pts_pivot)))) (PreH14 : (points_in_bound pts_dedup )) (PreH15 : (points_in_bound pts_pivot )) (PreH16 : (points_in_bound unique_prefix )) (PreH17 : (point_in_bound pivot0 )) (PreH18 : (point_dedup_result pts_l pts_dedup unique_n pivot_idx )) (PreH19 : (point_no_dup_prefix pts_pivot unique_n )) (PreH20 : (leftmost pivot0 unique_prefix )) (PreH21 : (point_polar_cmp_safe_range pivot0 unique_prefix 1 (unique_n - 1 ) )) (PreH22 : (((Znth 0 pts_pivot inhabitant).(x) ) = gx)) (PreH23 : (((Znth 0 pts_pivot inhabitant).(y) ) = gy)),
  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "unique_n" ) )) # Int  |-> unique_n)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "pivot_idx" ) )) # Int  |-> pivot_idx)
  **  (PointArray.full pts unique_n unique_prefix )
  **  (PointArray.seg pts unique_n n suffix )
  **  (PointArray.undef_full hull n )
|--
  “ ((unique_n - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (unique_n - 1 )) ”
.

Definition graham_scan_dedup_safety_wit_11 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (hull: Z) (pts_dedup: (@list Point)) (pts_pivot: (@list Point)) (unique_prefix: (@list Point)) (suffix: (@list Point)) (pivot0: Point) (unique_n: Z) (gy: Z) (gx: Z) (pivot_idx: Z)  `(Inhabited Point) (PreH1 : (2 <= unique_n)) (PreH2 : (unique_n <= n)) (PreH3 : (n <= 50000)) (PreH4 : (1 <= (unique_n - 1 ))) (PreH5 : ((unique_n - 1 ) < INT_MAX)) (PreH6 : (((unique_n - 1 ) + 1 ) <= n)) (PreH7 : (pivot0 = (point_mk (gx) (gy)))) (PreH8 : (pts_pivot = (point_swap (pts_dedup) (0) (pivot_idx)))) (PreH9 : (((@Zlength Point) (pts_dedup)) = n)) (PreH10 : (((@Zlength Point) (pts_pivot)) = n)) (PreH11 : (((@Zlength Point) (unique_prefix)) = unique_n)) (PreH12 : (unique_prefix = ((@sublist Point) (0) (unique_n) (pts_pivot)))) (PreH13 : (suffix = ((@sublist Point) (unique_n) (n) (pts_pivot)))) (PreH14 : (points_in_bound pts_dedup )) (PreH15 : (points_in_bound pts_pivot )) (PreH16 : (points_in_bound unique_prefix )) (PreH17 : (point_in_bound pivot0 )) (PreH18 : (point_dedup_result pts_l pts_dedup unique_n pivot_idx )) (PreH19 : (point_no_dup_prefix pts_pivot unique_n )) (PreH20 : (leftmost pivot0 unique_prefix )) (PreH21 : (point_polar_cmp_safe_range pivot0 unique_prefix 1 (unique_n - 1 ) )) (PreH22 : (((Znth 0 pts_pivot inhabitant).(x) ) = gx)) (PreH23 : (((Znth 0 pts_pivot inhabitant).(y) ) = gy)),
  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "unique_n" ) )) # Int  |-> unique_n)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "pivot_idx" ) )) # Int  |-> pivot_idx)
  **  (PointArray.full pts unique_n unique_prefix )
  **  (PointArray.seg pts unique_n n suffix )
  **  (PointArray.undef_full hull n )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition graham_scan_dedup_safety_wit_12 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (hull: Z) (pts_dedup: (@list Point)) (pts_pivot: (@list Point)) (unique_prefix: (@list Point)) (suffix: (@list Point)) (pivot0: Point) (unique_n: Z) (gy: Z) (gx: Z) (pivot_idx: Z)  `(Inhabited Point) (PreH1 : (2 <= unique_n)) (PreH2 : (unique_n <= n)) (PreH3 : (n <= 50000)) (PreH4 : (1 <= (unique_n - 1 ))) (PreH5 : ((unique_n - 1 ) < INT_MAX)) (PreH6 : (((unique_n - 1 ) + 1 ) <= n)) (PreH7 : (pivot0 = (point_mk (gx) (gy)))) (PreH8 : (pts_pivot = (point_swap (pts_dedup) (0) (pivot_idx)))) (PreH9 : (((@Zlength Point) (pts_dedup)) = n)) (PreH10 : (((@Zlength Point) (pts_pivot)) = n)) (PreH11 : (((@Zlength Point) (unique_prefix)) = unique_n)) (PreH12 : (unique_prefix = ((@sublist Point) (0) (unique_n) (pts_pivot)))) (PreH13 : (suffix = ((@sublist Point) (unique_n) (n) (pts_pivot)))) (PreH14 : (points_in_bound pts_dedup )) (PreH15 : (points_in_bound pts_pivot )) (PreH16 : (points_in_bound unique_prefix )) (PreH17 : (point_in_bound pivot0 )) (PreH18 : (point_dedup_result pts_l pts_dedup unique_n pivot_idx )) (PreH19 : (point_no_dup_prefix pts_pivot unique_n )) (PreH20 : (leftmost pivot0 unique_prefix )) (PreH21 : (point_polar_cmp_safe_range pivot0 unique_prefix 1 (unique_n - 1 ) )) (PreH22 : (((Znth 0 pts_pivot inhabitant).(x) ) = gx)) (PreH23 : (((Znth 0 pts_pivot inhabitant).(y) ) = gy)),
  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "unique_n" ) )) # Int  |-> unique_n)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "pivot_idx" ) )) # Int  |-> pivot_idx)
  **  (PointArray.full pts unique_n unique_prefix )
  **  (PointArray.seg pts unique_n n suffix )
  **  (PointArray.undef_full hull n )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition graham_scan_dedup_safety_wit_13 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (hull: Z) (pts_dedup: (@list Point)) (pts_pivot: (@list Point)) (unique_prefix: (@list Point)) (suffix: (@list Point)) (pivot0: Point) (unique_n: Z) (gy: Z) (gx: Z) (pivot_idx: Z) (pts_out: (@list Point))  `(Inhabited Point) (PreH1 : (((@Zlength Point) (pts_out)) = unique_n)) (PreH2 : (points_in_bound pts_out )) (PreH3 : (leftmost (point_mk (gx) (gy)) pts_out )) (PreH4 : (point_permutation unique_prefix pts_out )) (PreH5 : (point_same_outside_range unique_prefix pts_out 1 (unique_n - 1 ) )) (PreH6 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_out 1 (unique_n - 1 ) )) (PreH7 : (point_sorted_range (point_mk (gx) (gy)) pts_out 1 (unique_n - 1 ) )) (PreH8 : (2 <= unique_n)) (PreH9 : (unique_n <= n)) (PreH10 : (n <= 50000)) (PreH11 : (1 <= (unique_n - 1 ))) (PreH12 : ((unique_n - 1 ) < INT_MAX)) (PreH13 : (((unique_n - 1 ) + 1 ) <= n)) (PreH14 : (pivot0 = (point_mk (gx) (gy)))) (PreH15 : (pts_pivot = (point_swap (pts_dedup) (0) (pivot_idx)))) (PreH16 : (((@Zlength Point) (pts_dedup)) = n)) (PreH17 : (((@Zlength Point) (pts_pivot)) = n)) (PreH18 : (((@Zlength Point) (unique_prefix)) = unique_n)) (PreH19 : (unique_prefix = ((@sublist Point) (0) (unique_n) (pts_pivot)))) (PreH20 : (suffix = ((@sublist Point) (unique_n) (n) (pts_pivot)))) (PreH21 : (points_in_bound pts_dedup )) (PreH22 : (points_in_bound pts_pivot )) (PreH23 : (points_in_bound unique_prefix )) (PreH24 : (point_in_bound pivot0 )) (PreH25 : (point_dedup_result pts_l pts_dedup unique_n pivot_idx )) (PreH26 : (point_no_dup_prefix pts_pivot unique_n )) (PreH27 : (leftmost pivot0 unique_prefix )) (PreH28 : (point_polar_cmp_safe_range pivot0 unique_prefix 1 (unique_n - 1 ) )) (PreH29 : (((Znth 0 pts_pivot inhabitant).(x) ) = gx)) (PreH30 : (((Znth 0 pts_pivot inhabitant).(y) ) = gy)),
  ((( &( "tail" ) )) # Ptr  |->_)
  **  (PointArray.full pts unique_n pts_out )
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "unique_n" ) )) # Int  |-> unique_n)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "pivot_idx" ) )) # Int  |-> pivot_idx)
  **  (PointArray.seg pts unique_n n suffix )
  **  (PointArray.undef_full hull n )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition graham_scan_dedup_safety_wit_14 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (hull: Z) (pts_dedup: (@list Point)) (pts_pivot: (@list Point)) (pts_sorted: (@list Point)) (unique_prefix: (@list Point)) (tail_sorted: (@list Point)) (suffix: (@list Point)) (pivot0: Point) (tail: Z) (unique_n: Z) (gy: Z) (gx: Z) (pivot_idx: Z)  `(Inhabited Point) (PreH1 : (tail = (pts + (1 * sizeof( "Point" ))))) (PreH2 : (2 <= unique_n)) (PreH3 : (unique_n <= n)) (PreH4 : (n <= 50000)) (PreH5 : (pivot0 = (point_mk (gx) (gy)))) (PreH6 : (pts_pivot = (point_swap (pts_dedup) (0) (pivot_idx)))) (PreH7 : (((@Zlength Point) (pts_dedup)) = n)) (PreH8 : (((@Zlength Point) (pts_sorted)) = unique_n)) (PreH9 : (((@Zlength Point) (unique_prefix)) = unique_n)) (PreH10 : (((@Zlength Point) (tail_sorted)) = (unique_n - 1 ))) (PreH11 : (unique_prefix = ((@sublist Point) (0) (unique_n) (pts_pivot)))) (PreH12 : (tail_sorted = ((@sublist Point) (1) (unique_n) (pts_sorted)))) (PreH13 : (suffix = ((@sublist Point) (unique_n) (n) (pts_pivot)))) (PreH14 : ((unique_n - 1 ) = ((@Zlength Point) (tail_sorted)))) (PreH15 : (points_in_bound pts_sorted )) (PreH16 : (points_in_bound tail_sorted )) (PreH17 : (point_in_bound pivot0 )) (PreH18 : (point_dedup_result pts_l pts_dedup unique_n pivot_idx )) (PreH19 : (leftmost pivot0 pts_sorted )) (PreH20 : (point_permutation unique_prefix pts_sorted )) (PreH21 : (point_sorted_range (point_mk (gx) (gy)) pts_sorted 1 (unique_n - 1 ) )) (PreH22 : (point_polar_sorted pivot0 tail_sorted )) (PreH23 : (leftmost pivot0 ((@rev Point) (tail_sorted)) )) (PreH24 : (((Znth 0 pts_sorted inhabitant).(x) ) = gx)) (PreH25 : (((Znth 0 pts_sorted inhabitant).(y) ) = gy)),
  ((( &( "ret" ) )) # Int  |->_)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "tail" ) )) # Ptr  |-> tail)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "unique_n" ) )) # Int  |-> unique_n)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "pivot_idx" ) )) # Int  |-> pivot_idx)
  **  (store_point pts pivot0 )
  **  (PointArray.full tail (unique_n - 1 ) tail_sorted )
  **  (PointArray.seg pts unique_n n suffix )
  **  (PointArray.undef_seg hull 0 ((unique_n - 1 ) + 1 ) )
  **  (PointArray.undef_seg hull ((unique_n - 1 ) + 1 ) n )
|--
  “ ((unique_n - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (unique_n - 1 )) ”
.

Definition graham_scan_dedup_safety_wit_15 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (hull: Z) (pts_dedup: (@list Point)) (pts_pivot: (@list Point)) (pts_sorted: (@list Point)) (unique_prefix: (@list Point)) (tail_sorted: (@list Point)) (suffix: (@list Point)) (pivot0: Point) (tail: Z) (unique_n: Z) (gy: Z) (gx: Z) (pivot_idx: Z)  `(Inhabited Point) (PreH1 : (tail = (pts + (1 * sizeof( "Point" ))))) (PreH2 : (2 <= unique_n)) (PreH3 : (unique_n <= n)) (PreH4 : (n <= 50000)) (PreH5 : (pivot0 = (point_mk (gx) (gy)))) (PreH6 : (pts_pivot = (point_swap (pts_dedup) (0) (pivot_idx)))) (PreH7 : (((@Zlength Point) (pts_dedup)) = n)) (PreH8 : (((@Zlength Point) (pts_sorted)) = unique_n)) (PreH9 : (((@Zlength Point) (unique_prefix)) = unique_n)) (PreH10 : (((@Zlength Point) (tail_sorted)) = (unique_n - 1 ))) (PreH11 : (unique_prefix = ((@sublist Point) (0) (unique_n) (pts_pivot)))) (PreH12 : (tail_sorted = ((@sublist Point) (1) (unique_n) (pts_sorted)))) (PreH13 : (suffix = ((@sublist Point) (unique_n) (n) (pts_pivot)))) (PreH14 : ((unique_n - 1 ) = ((@Zlength Point) (tail_sorted)))) (PreH15 : (points_in_bound pts_sorted )) (PreH16 : (points_in_bound tail_sorted )) (PreH17 : (point_in_bound pivot0 )) (PreH18 : (point_dedup_result pts_l pts_dedup unique_n pivot_idx )) (PreH19 : (leftmost pivot0 pts_sorted )) (PreH20 : (point_permutation unique_prefix pts_sorted )) (PreH21 : (point_sorted_range (point_mk (gx) (gy)) pts_sorted 1 (unique_n - 1 ) )) (PreH22 : (point_polar_sorted pivot0 tail_sorted )) (PreH23 : (leftmost pivot0 ((@rev Point) (tail_sorted)) )) (PreH24 : (((Znth 0 pts_sorted inhabitant).(x) ) = gx)) (PreH25 : (((Znth 0 pts_sorted inhabitant).(y) ) = gy)),
  ((( &( "ret" ) )) # Int  |->_)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "tail" ) )) # Ptr  |-> tail)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "unique_n" ) )) # Int  |-> unique_n)
  **  ((( &( "gy" ) )) # Int  |-> gy)
  **  ((( &( "gx" ) )) # Int  |-> gx)
  **  ((( &( "pivot_idx" ) )) # Int  |-> pivot_idx)
  **  (store_point pts pivot0 )
  **  (PointArray.full tail (unique_n - 1 ) tail_sorted )
  **  (PointArray.seg pts unique_n n suffix )
  **  (PointArray.undef_seg hull 0 ((unique_n - 1 ) + 1 ) )
  **  (PointArray.undef_seg hull ((unique_n - 1 ) + 1 ) n )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition graham_scan_dedup_entail_wit_1 :=
(
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (hull: Z) (retval: Z) (pts_out: (@list Point)) (pivot_out: Z)  (PreH1 : (1 <= retval)) (PreH2 : (retval <= n)) (PreH3 : (((@Zlength Point) (pts_out)) = n)) (PreH4 : (0 <= pivot_out)) (PreH5 : (pivot_out < retval)) (PreH6 : (points_in_bound pts_out )) (PreH7 : (point_dedup_result pts_l pts_out retval pivot_out )) (PreH8 : (2 <= n)) (PreH9 : (n <= 50000)) (PreH10 : (((@Zlength Point) (pts_l)) = n)) (PreH11 : (points_in_bound pts_l )) (PreH12 : (points_not_all_same pts_l )),
  (PointArray.full pts n pts_out )
  **  (PointArray.undef_full hull n )
|--
  EX (pts_dedup: (@list Point)) ,
  “ (2 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (((@Zlength Point) (pts_l)) = n) ”
  &&  “ (points_in_bound pts_l ) ”
  &&  “ (points_not_all_same pts_l ) ”
  &&  “ (((@Zlength Point) (pts_dedup)) = n) ”
  &&  “ (points_in_bound pts_dedup ) ”
  &&  “ (point_dedup_result pts_l pts_dedup retval pivot_out ) ”
  &&  “ (0 <= pivot_out) ”
  &&  “ (pivot_out < retval) ”
  &&  “ (retval <= n) ”
  &&  “ (2 <= retval) ”
  &&  (PointArray.full pts n pts_dedup )
  **  (PointArray.undef_full hull n )
) \/
(
forall (pts_l: (@list Point)) (n: Z) (retval: Z) (pts_out: (@list Point)) (pivot_out: Z)  (PreH1 : (1 <= retval)) (PreH2 : (retval <= n)) (PreH3 : (((@Zlength Point) (pts_out)) = n)) (PreH4 : (0 <= pivot_out)) (PreH5 : (pivot_out < retval)) (PreH6 : (points_in_bound pts_out )) (PreH7 : (point_dedup_result pts_l pts_out retval pivot_out )) (PreH8 : (2 <= n)) (PreH9 : (n <= 50000)) (PreH10 : (((@Zlength Point) (pts_l)) = n)) (PreH11 : (points_in_bound pts_l )) (PreH12 : (points_not_all_same pts_l )),
  TT && emp 
|--
  “ (2 <= retval) ”
  &&  emp
).

Definition graham_scan_dedup_entail_wit_1_split_goal_1 :=
forall (pts_l: (@list Point)) (n: Z) (retval: Z) (pts_out: (@list Point)) (pivot_out: Z)  (PreH1 : (1 <= retval)) (PreH2 : (retval <= n)) (PreH3 : (((@Zlength Point) (pts_out)) = n)) (PreH4 : (0 <= pivot_out)) (PreH5 : (pivot_out < retval)) (PreH6 : (points_in_bound pts_out )) (PreH7 : (point_dedup_result pts_l pts_out retval pivot_out )) (PreH8 : (2 <= n)) (PreH9 : (n <= 50000)) (PreH10 : (((@Zlength Point) (pts_l)) = n)) (PreH11 : (points_in_bound pts_l )) (PreH12 : (points_not_all_same pts_l )),
  (2 <= retval)
.

Definition graham_scan_dedup_entail_wit_2_1 :=
(
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (hull: Z) (pts_dedup: (@list Point)) (pivot_out: Z) (unique_n: Z)  `(Inhabited Point) (PreH1 : (((@Zlength Point) (pts_dedup)) = n)) (PreH2 : (pivot_out <> 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (((@Zlength Point) (pts_l)) = n)) (PreH6 : (points_in_bound pts_l )) (PreH7 : (points_not_all_same pts_l )) (PreH8 : (((@Zlength Point) (pts_dedup)) = n)) (PreH9 : (points_in_bound pts_dedup )) (PreH10 : (point_dedup_result pts_l pts_dedup unique_n pivot_out )) (PreH11 : (0 <= pivot_out)) (PreH12 : (pivot_out < unique_n)) (PreH13 : (unique_n <= n)) (PreH14 : (2 <= unique_n)),
  (PointArray.full pts n (point_swap (pts_dedup) (0) (pivot_out)) )
  **  (PointArray.undef_full hull n )
|--
  EX (pts_dedup_2: (@list Point))  (pts_pivot: (@list Point))  (unique_prefix: (@list Point))  (suffix: (@list Point))  (pivot0: Point) ,
  “ (2 <= unique_n) ”
  &&  “ (unique_n <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (1 <= (unique_n - 1 )) ”
  &&  “ ((unique_n - 1 ) < INT_MAX) ”
  &&  “ (((unique_n - 1 ) + 1 ) <= n) ”
  &&  “ (pivot0 = (point_mk ((point_x ((Znth 0 (point_swap (pts_dedup) (0) (pivot_out)) inhabitant)))) ((point_y ((Znth 0 (point_swap (pts_dedup) (0) (pivot_out)) inhabitant)))))) ”
  &&  “ (pts_pivot = (point_swap (pts_dedup_2) (0) (pivot_out))) ”
  &&  “ (((@Zlength Point) (pts_dedup_2)) = n) ”
  &&  “ (((@Zlength Point) (pts_pivot)) = n) ”
  &&  “ (((@Zlength Point) (unique_prefix)) = unique_n) ”
  &&  “ (unique_prefix = ((@sublist Point) (0) (unique_n) (pts_pivot))) ”
  &&  “ (suffix = ((@sublist Point) (unique_n) (n) (pts_pivot))) ”
  &&  “ (points_in_bound pts_dedup_2 ) ”
  &&  “ (points_in_bound pts_pivot ) ”
  &&  “ (points_in_bound unique_prefix ) ”
  &&  “ (point_in_bound pivot0 ) ”
  &&  “ (point_dedup_result pts_l pts_dedup_2 unique_n pivot_out ) ”
  &&  “ (point_no_dup_prefix pts_pivot unique_n ) ”
  &&  “ (leftmost pivot0 unique_prefix ) ”
  &&  “ (point_polar_cmp_safe_range pivot0 unique_prefix 1 (unique_n - 1 ) ) ”
  &&  “ (((Znth 0 pts_pivot inhabitant).(x) ) = (point_x ((Znth 0 (point_swap (pts_dedup) (0) (pivot_out)) inhabitant)))) ”
  &&  “ (((Znth 0 pts_pivot inhabitant).(y) ) = (point_y ((Znth 0 (point_swap (pts_dedup) (0) (pivot_out)) inhabitant)))) ”
  &&  (PointArray.full pts unique_n unique_prefix )
  **  (PointArray.seg pts unique_n n suffix )
  **  (PointArray.undef_full hull n )
) \/
(
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (pts_dedup: (@list Point)) (pivot_out: Z) (unique_n: Z)  `(Inhabited Point) (PreH1 : (((@Zlength Point) (pts_dedup)) = n)) (PreH2 : (pivot_out <> 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (((@Zlength Point) (pts_l)) = n)) (PreH6 : (points_in_bound pts_l )) (PreH7 : (points_not_all_same pts_l )) (PreH8 : (((@Zlength Point) (pts_dedup)) = n)) (PreH9 : (points_in_bound pts_dedup )) (PreH10 : (point_dedup_result pts_l pts_dedup unique_n pivot_out )) (PreH11 : (0 <= pivot_out)) (PreH12 : (pivot_out < unique_n)) (PreH13 : (unique_n <= n)) (PreH14 : (2 <= unique_n)),
  (PointArray.full pts n (point_swap (pts_dedup) (0) (pivot_out)) )
|--
  EX (pts_dedup_2: (@list Point)) ,
  “ (2 <= unique_n) ”
  &&  “ (unique_n <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (1 <= (unique_n - 1 )) ”
  &&  “ ((unique_n - 1 ) < INT_MAX) ”
  &&  “ (((unique_n - 1 ) + 1 ) <= n) ”
  &&  “ (((@Zlength Point) (pts_dedup_2)) = n) ”
  &&  “ (((@Zlength Point) ((point_swap (pts_dedup_2) (0) (pivot_out)))) = n) ”
  &&  “ (((@Zlength Point) (((@sublist Point) (0) (unique_n) ((point_swap (pts_dedup_2) (0) (pivot_out)))))) = unique_n) ”
  &&  “ (points_in_bound pts_dedup_2 ) ”
  &&  “ (points_in_bound (point_swap (pts_dedup_2) (0) (pivot_out)) ) ”
  &&  “ (points_in_bound ((@sublist Point) (0) (unique_n) ((point_swap (pts_dedup_2) (0) (pivot_out)))) ) ”
  &&  “ (point_in_bound (point_mk ((point_x ((Znth 0 (point_swap (pts_dedup) (0) (pivot_out)) inhabitant)))) ((point_y ((Znth 0 (point_swap (pts_dedup) (0) (pivot_out)) inhabitant))))) ) ”
  &&  “ (point_dedup_result pts_l pts_dedup_2 unique_n pivot_out ) ”
  &&  “ (point_no_dup_prefix (point_swap (pts_dedup_2) (0) (pivot_out)) unique_n ) ”
  &&  “ (leftmost (point_mk ((point_x ((Znth 0 (point_swap (pts_dedup) (0) (pivot_out)) inhabitant)))) ((point_y ((Znth 0 (point_swap (pts_dedup) (0) (pivot_out)) inhabitant))))) ((@sublist Point) (0) (unique_n) ((point_swap (pts_dedup_2) (0) (pivot_out)))) ) ”
  &&  “ (point_polar_cmp_safe_range (point_mk ((point_x ((Znth 0 (point_swap (pts_dedup) (0) (pivot_out)) inhabitant)))) ((point_y ((Znth 0 (point_swap (pts_dedup) (0) (pivot_out)) inhabitant))))) ((@sublist Point) (0) (unique_n) ((point_swap (pts_dedup_2) (0) (pivot_out)))) 1 (unique_n - 1 ) ) ”
  &&  “ (((Znth 0 (point_swap (pts_dedup_2) (0) (pivot_out)) inhabitant).(x) ) = (point_x ((Znth 0 (point_swap (pts_dedup) (0) (pivot_out)) inhabitant)))) ”
  &&  “ (((Znth 0 (point_swap (pts_dedup_2) (0) (pivot_out)) inhabitant).(y) ) = (point_y ((Znth 0 (point_swap (pts_dedup) (0) (pivot_out)) inhabitant)))) ”
  &&  (PointArray.full pts unique_n ((@sublist Point) (0) (unique_n) ((point_swap (pts_dedup_2) (0) (pivot_out)))) )
  **  (PointArray.seg pts unique_n n ((@sublist Point) (unique_n) (n) ((point_swap (pts_dedup_2) (0) (pivot_out)))) )
).

Definition graham_scan_dedup_entail_wit_2_2 :=
(
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (hull: Z) (pts_dedup: (@list Point)) (pivot_out: Z) (unique_n: Z)  `(Inhabited Point) (PreH1 : (pivot_out = 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (((@Zlength Point) (pts_l)) = n)) (PreH5 : (points_in_bound pts_l )) (PreH6 : (points_not_all_same pts_l )) (PreH7 : (((@Zlength Point) (pts_dedup)) = n)) (PreH8 : (points_in_bound pts_dedup )) (PreH9 : (point_dedup_result pts_l pts_dedup unique_n pivot_out )) (PreH10 : (0 <= pivot_out)) (PreH11 : (pivot_out < unique_n)) (PreH12 : (unique_n <= n)) (PreH13 : (2 <= unique_n)),
  (PointArray.full pts n pts_dedup )
  **  (PointArray.undef_full hull n )
|--
  EX (pts_dedup_2: (@list Point))  (pts_pivot: (@list Point))  (unique_prefix: (@list Point))  (suffix: (@list Point))  (pivot0: Point) ,
  “ (2 <= unique_n) ”
  &&  “ (unique_n <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (1 <= (unique_n - 1 )) ”
  &&  “ ((unique_n - 1 ) < INT_MAX) ”
  &&  “ (((unique_n - 1 ) + 1 ) <= n) ”
  &&  “ (pivot0 = (point_mk ((point_x ((Znth 0 pts_dedup inhabitant)))) ((point_y ((Znth 0 pts_dedup inhabitant)))))) ”
  &&  “ (pts_pivot = (point_swap (pts_dedup_2) (0) (pivot_out))) ”
  &&  “ (((@Zlength Point) (pts_dedup_2)) = n) ”
  &&  “ (((@Zlength Point) (pts_pivot)) = n) ”
  &&  “ (((@Zlength Point) (unique_prefix)) = unique_n) ”
  &&  “ (unique_prefix = ((@sublist Point) (0) (unique_n) (pts_pivot))) ”
  &&  “ (suffix = ((@sublist Point) (unique_n) (n) (pts_pivot))) ”
  &&  “ (points_in_bound pts_dedup_2 ) ”
  &&  “ (points_in_bound pts_pivot ) ”
  &&  “ (points_in_bound unique_prefix ) ”
  &&  “ (point_in_bound pivot0 ) ”
  &&  “ (point_dedup_result pts_l pts_dedup_2 unique_n pivot_out ) ”
  &&  “ (point_no_dup_prefix pts_pivot unique_n ) ”
  &&  “ (leftmost pivot0 unique_prefix ) ”
  &&  “ (point_polar_cmp_safe_range pivot0 unique_prefix 1 (unique_n - 1 ) ) ”
  &&  “ (((Znth 0 pts_pivot inhabitant).(x) ) = (point_x ((Znth 0 pts_dedup inhabitant)))) ”
  &&  “ (((Znth 0 pts_pivot inhabitant).(y) ) = (point_y ((Znth 0 pts_dedup inhabitant)))) ”
  &&  (PointArray.full pts unique_n unique_prefix )
  **  (PointArray.seg pts unique_n n suffix )
  **  (PointArray.undef_full hull n )
) \/
(
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (pts_dedup: (@list Point)) (pivot_out: Z) (unique_n: Z)  `(Inhabited Point) (PreH1 : (pivot_out = 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (((@Zlength Point) (pts_l)) = n)) (PreH5 : (points_in_bound pts_l )) (PreH6 : (points_not_all_same pts_l )) (PreH7 : (((@Zlength Point) (pts_dedup)) = n)) (PreH8 : (points_in_bound pts_dedup )) (PreH9 : (point_dedup_result pts_l pts_dedup unique_n pivot_out )) (PreH10 : (0 <= pivot_out)) (PreH11 : (pivot_out < unique_n)) (PreH12 : (unique_n <= n)) (PreH13 : (2 <= unique_n)),
  (PointArray.full pts n pts_dedup )
|--
  EX (pts_dedup_2: (@list Point)) ,
  “ (2 <= unique_n) ”
  &&  “ (unique_n <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (1 <= (unique_n - 1 )) ”
  &&  “ ((unique_n - 1 ) < INT_MAX) ”
  &&  “ (((unique_n - 1 ) + 1 ) <= n) ”
  &&  “ (((@Zlength Point) (pts_dedup_2)) = n) ”
  &&  “ (((@Zlength Point) ((point_swap (pts_dedup_2) (0) (pivot_out)))) = n) ”
  &&  “ (((@Zlength Point) (((@sublist Point) (0) (unique_n) ((point_swap (pts_dedup_2) (0) (pivot_out)))))) = unique_n) ”
  &&  “ (points_in_bound pts_dedup_2 ) ”
  &&  “ (points_in_bound (point_swap (pts_dedup_2) (0) (pivot_out)) ) ”
  &&  “ (points_in_bound ((@sublist Point) (0) (unique_n) ((point_swap (pts_dedup_2) (0) (pivot_out)))) ) ”
  &&  “ (point_in_bound (point_mk ((point_x ((Znth 0 pts_dedup inhabitant)))) ((point_y ((Znth 0 pts_dedup inhabitant))))) ) ”
  &&  “ (point_dedup_result pts_l pts_dedup_2 unique_n pivot_out ) ”
  &&  “ (point_no_dup_prefix (point_swap (pts_dedup_2) (0) (pivot_out)) unique_n ) ”
  &&  “ (leftmost (point_mk ((point_x ((Znth 0 pts_dedup inhabitant)))) ((point_y ((Znth 0 pts_dedup inhabitant))))) ((@sublist Point) (0) (unique_n) ((point_swap (pts_dedup_2) (0) (pivot_out)))) ) ”
  &&  “ (point_polar_cmp_safe_range (point_mk ((point_x ((Znth 0 pts_dedup inhabitant)))) ((point_y ((Znth 0 pts_dedup inhabitant))))) ((@sublist Point) (0) (unique_n) ((point_swap (pts_dedup_2) (0) (pivot_out)))) 1 (unique_n - 1 ) ) ”
  &&  “ (((Znth 0 (point_swap (pts_dedup_2) (0) (pivot_out)) inhabitant).(x) ) = (point_x ((Znth 0 pts_dedup inhabitant)))) ”
  &&  “ (((Znth 0 (point_swap (pts_dedup_2) (0) (pivot_out)) inhabitant).(y) ) = (point_y ((Znth 0 pts_dedup inhabitant)))) ”
  &&  (PointArray.full pts unique_n ((@sublist Point) (0) (unique_n) ((point_swap (pts_dedup_2) (0) (pivot_out)))) )
  **  (PointArray.seg pts unique_n n ((@sublist Point) (unique_n) (n) ((point_swap (pts_dedup_2) (0) (pivot_out)))) )
).

Definition graham_scan_dedup_entail_wit_3 :=
(
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (hull: Z) (pts_dedup: (@list Point)) (pts_pivot: (@list Point)) (unique_prefix: (@list Point)) (suffix: (@list Point)) (pivot0: Point) (unique_n: Z) (gy: Z) (gx: Z) (pivot_idx: Z) (pts_out: (@list Point))  `(Inhabited Point) (PreH1 : (((@Zlength Point) (pts_out)) = unique_n)) (PreH2 : (points_in_bound pts_out )) (PreH3 : (leftmost (point_mk (gx) (gy)) pts_out )) (PreH4 : (point_permutation unique_prefix pts_out )) (PreH5 : (point_same_outside_range unique_prefix pts_out 1 (unique_n - 1 ) )) (PreH6 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_out 1 (unique_n - 1 ) )) (PreH7 : (point_sorted_range (point_mk (gx) (gy)) pts_out 1 (unique_n - 1 ) )) (PreH8 : (2 <= unique_n)) (PreH9 : (unique_n <= n)) (PreH10 : (n <= 50000)) (PreH11 : (1 <= (unique_n - 1 ))) (PreH12 : ((unique_n - 1 ) < INT_MAX)) (PreH13 : (((unique_n - 1 ) + 1 ) <= n)) (PreH14 : (pivot0 = (point_mk (gx) (gy)))) (PreH15 : (pts_pivot = (point_swap (pts_dedup) (0) (pivot_idx)))) (PreH16 : (((@Zlength Point) (pts_dedup)) = n)) (PreH17 : (((@Zlength Point) (pts_pivot)) = n)) (PreH18 : (((@Zlength Point) (unique_prefix)) = unique_n)) (PreH19 : (unique_prefix = ((@sublist Point) (0) (unique_n) (pts_pivot)))) (PreH20 : (suffix = ((@sublist Point) (unique_n) (n) (pts_pivot)))) (PreH21 : (points_in_bound pts_dedup )) (PreH22 : (points_in_bound pts_pivot )) (PreH23 : (points_in_bound unique_prefix )) (PreH24 : (point_in_bound pivot0 )) (PreH25 : (point_dedup_result pts_l pts_dedup unique_n pivot_idx )) (PreH26 : (point_no_dup_prefix pts_pivot unique_n )) (PreH27 : (leftmost pivot0 unique_prefix )) (PreH28 : (point_polar_cmp_safe_range pivot0 unique_prefix 1 (unique_n - 1 ) )) (PreH29 : (((Znth 0 pts_pivot inhabitant).(x) ) = gx)) (PreH30 : (((Znth 0 pts_pivot inhabitant).(y) ) = gy)),
  (PointArray.full pts unique_n pts_out )
  **  (PointArray.seg pts unique_n n suffix )
  **  (PointArray.undef_full hull n )
|--
  EX (pts_dedup_2: (@list Point))  (pts_pivot_2: (@list Point))  (pts_sorted: (@list Point))  (unique_prefix_2: (@list Point))  (tail_sorted: (@list Point))  (suffix_2: (@list Point))  (pivot0_2: Point) ,
  “ ((pts + (1 * sizeof( "Point" ))) = (pts + (1 * sizeof( "Point" )))) ”
  &&  “ (2 <= unique_n) ”
  &&  “ (unique_n <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (pivot0_2 = (point_mk (gx) (gy))) ”
  &&  “ (pts_pivot_2 = (point_swap (pts_dedup_2) (0) (pivot_idx))) ”
  &&  “ (((@Zlength Point) (pts_dedup_2)) = n) ”
  &&  “ (((@Zlength Point) (pts_sorted)) = unique_n) ”
  &&  “ (((@Zlength Point) (unique_prefix_2)) = unique_n) ”
  &&  “ (((@Zlength Point) (tail_sorted)) = (unique_n - 1 )) ”
  &&  “ (unique_prefix_2 = ((@sublist Point) (0) (unique_n) (pts_pivot_2))) ”
  &&  “ (tail_sorted = ((@sublist Point) (1) (unique_n) (pts_sorted))) ”
  &&  “ (suffix_2 = ((@sublist Point) (unique_n) (n) (pts_pivot_2))) ”
  &&  “ ((unique_n - 1 ) = ((@Zlength Point) (tail_sorted))) ”
  &&  “ (points_in_bound pts_sorted ) ”
  &&  “ (points_in_bound tail_sorted ) ”
  &&  “ (point_in_bound pivot0_2 ) ”
  &&  “ (point_dedup_result pts_l pts_dedup_2 unique_n pivot_idx ) ”
  &&  “ (leftmost pivot0_2 pts_sorted ) ”
  &&  “ (point_permutation unique_prefix_2 pts_sorted ) ”
  &&  “ (point_sorted_range (point_mk (gx) (gy)) pts_sorted 1 (unique_n - 1 ) ) ”
  &&  “ (point_polar_sorted pivot0_2 tail_sorted ) ”
  &&  “ (leftmost pivot0_2 ((@rev Point) (tail_sorted)) ) ”
  &&  “ (((Znth 0 pts_sorted inhabitant).(x) ) = gx) ”
  &&  “ (((Znth 0 pts_sorted inhabitant).(y) ) = gy) ”
  &&  (store_point pts pivot0_2 )
  **  (PointArray.full (pts + (1 * sizeof( "Point" ))) (unique_n - 1 ) tail_sorted )
  **  (PointArray.seg pts unique_n n suffix_2 )
  **  (PointArray.undef_seg hull 0 ((unique_n - 1 ) + 1 ) )
  **  (PointArray.undef_seg hull ((unique_n - 1 ) + 1 ) n )
) \/
(
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (hull: Z) (pts_dedup: (@list Point)) (pts_pivot: (@list Point)) (unique_prefix: (@list Point)) (suffix: (@list Point)) (pivot0: Point) (unique_n: Z) (gy: Z) (gx: Z) (pivot_idx: Z) (pts_out: (@list Point))  `(Inhabited Point) (PreH1 : (((@Zlength Point) (pts_out)) = unique_n)) (PreH2 : (points_in_bound pts_out )) (PreH3 : (leftmost (point_mk (gx) (gy)) pts_out )) (PreH4 : (point_permutation unique_prefix pts_out )) (PreH5 : (point_same_outside_range unique_prefix pts_out 1 (unique_n - 1 ) )) (PreH6 : (point_polar_cmp_safe_range (point_mk (gx) (gy)) pts_out 1 (unique_n - 1 ) )) (PreH7 : (point_sorted_range (point_mk (gx) (gy)) pts_out 1 (unique_n - 1 ) )) (PreH8 : (2 <= unique_n)) (PreH9 : (unique_n <= n)) (PreH10 : (n <= 50000)) (PreH11 : (1 <= (unique_n - 1 ))) (PreH12 : ((unique_n - 1 ) < INT_MAX)) (PreH13 : (((unique_n - 1 ) + 1 ) <= n)) (PreH14 : (pivot0 = (point_mk (gx) (gy)))) (PreH15 : (pts_pivot = (point_swap (pts_dedup) (0) (pivot_idx)))) (PreH16 : (((@Zlength Point) (pts_dedup)) = n)) (PreH17 : (((@Zlength Point) (pts_pivot)) = n)) (PreH18 : (((@Zlength Point) (unique_prefix)) = unique_n)) (PreH19 : (unique_prefix = ((@sublist Point) (0) (unique_n) (pts_pivot)))) (PreH20 : (suffix = ((@sublist Point) (unique_n) (n) (pts_pivot)))) (PreH21 : (points_in_bound pts_dedup )) (PreH22 : (points_in_bound pts_pivot )) (PreH23 : (points_in_bound unique_prefix )) (PreH24 : (point_in_bound pivot0 )) (PreH25 : (point_dedup_result pts_l pts_dedup unique_n pivot_idx )) (PreH26 : (point_no_dup_prefix pts_pivot unique_n )) (PreH27 : (leftmost pivot0 unique_prefix )) (PreH28 : (point_polar_cmp_safe_range pivot0 unique_prefix 1 (unique_n - 1 ) )) (PreH29 : (((Znth 0 pts_pivot inhabitant).(x) ) = gx)) (PreH30 : (((Znth 0 pts_pivot inhabitant).(y) ) = gy)),
  (PointArray.full pts unique_n pts_out )
  **  (PointArray.undef_full hull n )
|--
  EX (pts_dedup_2: (@list Point))  (pts_sorted: (@list Point)) ,
  “ (suffix = ((@sublist Point) (unique_n) (n) ((point_swap (pts_dedup_2) (0) (pivot_idx))))) ”
  &&  “ (2 <= unique_n) ”
  &&  “ (unique_n <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (((@Zlength Point) (pts_dedup_2)) = n) ”
  &&  “ (((@Zlength Point) (pts_sorted)) = unique_n) ”
  &&  “ (((@Zlength Point) (((@sublist Point) (0) (unique_n) ((point_swap (pts_dedup_2) (0) (pivot_idx)))))) = unique_n) ”
  &&  “ (((@Zlength Point) (((@sublist Point) (1) (unique_n) (pts_sorted)))) = (unique_n - 1 )) ”
  &&  “ ((unique_n - 1 ) = ((@Zlength Point) (((@sublist Point) (1) (unique_n) (pts_sorted))))) ”
  &&  “ (points_in_bound pts_sorted ) ”
  &&  “ (points_in_bound ((@sublist Point) (1) (unique_n) (pts_sorted)) ) ”
  &&  “ (point_in_bound (point_mk (gx) (gy)) ) ”
  &&  “ (point_dedup_result pts_l pts_dedup_2 unique_n pivot_idx ) ”
  &&  “ (leftmost (point_mk (gx) (gy)) pts_sorted ) ”
  &&  “ (point_permutation ((@sublist Point) (0) (unique_n) ((point_swap (pts_dedup_2) (0) (pivot_idx)))) pts_sorted ) ”
  &&  “ (point_sorted_range (point_mk (gx) (gy)) pts_sorted 1 (unique_n - 1 ) ) ”
  &&  “ (point_polar_sorted (point_mk (gx) (gy)) ((@sublist Point) (1) (unique_n) (pts_sorted)) ) ”
  &&  “ (leftmost (point_mk (gx) (gy)) ((@rev Point) (((@sublist Point) (1) (unique_n) (pts_sorted)))) ) ”
  &&  “ (((Znth 0 pts_sorted inhabitant).(x) ) = gx) ”
  &&  “ (((Znth 0 pts_sorted inhabitant).(y) ) = gy) ”
  &&  (store_point pts (point_mk (gx) (gy)) )
  **  (PointArray.full (pts + (1 * sizeof( "Point" ))) (unique_n - 1 ) ((@sublist Point) (1) (unique_n) (pts_sorted)) )
  **  (PointArray.undef_seg hull 0 ((unique_n - 1 ) + 1 ) )
  **  (PointArray.undef_seg hull ((unique_n - 1 ) + 1 ) n )
).

Definition graham_scan_dedup_entail_wit_4 :=
(
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (hull: Z) (pts_dedup: (@list Point)) (pts_pivot: (@list Point)) (pts_sorted: (@list Point)) (unique_prefix: (@list Point)) (tail_sorted: (@list Point)) (suffix: (@list Point)) (pivot0: Point) (tail: Z) (unique_n: Z) (gy: Z) (gx: Z) (pivot_idx: Z) (retval: Z) (hull_out: (@list Point))  `(Inhabited Point) (PreH1 : (retval = ((@Zlength Point) (hull_out)))) (PreH2 : (point_in_bound pivot0 )) (PreH3 : (points_in_bound tail_sorted )) (PreH4 : (is_convex_hull ((@cons Point) (pivot0) (tail_sorted)) hull_out )) (PreH5 : (tail = (pts + (1 * sizeof( "Point" ))))) (PreH6 : (2 <= unique_n)) (PreH7 : (unique_n <= n)) (PreH8 : (n <= 50000)) (PreH9 : (pivot0 = (point_mk (gx) (gy)))) (PreH10 : (pts_pivot = (point_swap (pts_dedup) (0) (pivot_idx)))) (PreH11 : (((@Zlength Point) (pts_dedup)) = n)) (PreH12 : (((@Zlength Point) (pts_sorted)) = unique_n)) (PreH13 : (((@Zlength Point) (unique_prefix)) = unique_n)) (PreH14 : (((@Zlength Point) (tail_sorted)) = (unique_n - 1 ))) (PreH15 : (unique_prefix = ((@sublist Point) (0) (unique_n) (pts_pivot)))) (PreH16 : (tail_sorted = ((@sublist Point) (1) (unique_n) (pts_sorted)))) (PreH17 : (suffix = ((@sublist Point) (unique_n) (n) (pts_pivot)))) (PreH18 : ((unique_n - 1 ) = ((@Zlength Point) (tail_sorted)))) (PreH19 : (points_in_bound pts_sorted )) (PreH20 : (points_in_bound tail_sorted )) (PreH21 : (point_in_bound pivot0 )) (PreH22 : (point_dedup_result pts_l pts_dedup unique_n pivot_idx )) (PreH23 : (leftmost pivot0 pts_sorted )) (PreH24 : (point_permutation unique_prefix pts_sorted )) (PreH25 : (point_sorted_range (point_mk (gx) (gy)) pts_sorted 1 (unique_n - 1 ) )) (PreH26 : (point_polar_sorted pivot0 tail_sorted )) (PreH27 : (leftmost pivot0 ((@rev Point) (tail_sorted)) )) (PreH28 : (((Znth 0 pts_sorted inhabitant).(x) ) = gx)) (PreH29 : (((Znth 0 pts_sorted inhabitant).(y) ) = gy)),
  (store_point pts pivot0 )
  **  (PointArray.full tail (unique_n - 1 ) tail_sorted )
  **  (PointArray.seg hull 0 retval hull_out )
  **  (PointArray.undef_seg hull retval ((unique_n - 1 ) + 1 ) )
  **  (PointArray.undef_seg hull ((unique_n - 1 ) + 1 ) n )
  **  (PointArray.seg pts unique_n n suffix )
|--
  EX (pts_out: (@list Point))  (hull_out_2: (@list Point)) ,
  “ (((@Zlength Point) (pts_out)) = n) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= n) ”
  &&  “ (((@Zlength Point) (hull_out_2)) = retval) ”
  &&  “ (points_in_bound pts_out ) ”
  &&  “ (is_convex_hull pts_l hull_out_2 ) ”
  &&  (PointArray.full pts n pts_out )
  **  (PointArray.seg hull 0 retval hull_out_2 )
  **  (PointArray.undef_seg hull retval n )
) \/
(
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (hull: Z) (pts_dedup: (@list Point)) (pts_pivot: (@list Point)) (pts_sorted: (@list Point)) (unique_prefix: (@list Point)) (tail_sorted: (@list Point)) (suffix: (@list Point)) (pivot0: Point) (tail: Z) (unique_n: Z) (gy: Z) (gx: Z) (pivot_idx: Z) (retval: Z) (hull_out: (@list Point))  `(Inhabited Point) (PreH1 : ((point_x (pivot0)) <= INT_MAX)) (PreH2 : ((point_y (pivot0)) <= INT_MAX)) (PreH3 : ((point_x (pivot0)) >= INT_MIN)) (PreH4 : ((point_y (pivot0)) >= INT_MIN)) (PreH5 : (retval = ((@Zlength Point) (hull_out)))) (PreH6 : (point_in_bound pivot0 )) (PreH7 : (points_in_bound tail_sorted )) (PreH8 : (is_convex_hull ((@cons Point) (pivot0) (tail_sorted)) hull_out )) (PreH9 : (tail = (pts + (1 * sizeof( "Point" ))))) (PreH10 : (2 <= unique_n)) (PreH11 : (unique_n <= n)) (PreH12 : (n <= 50000)) (PreH13 : (pivot0 = (point_mk (gx) (gy)))) (PreH14 : (pts_pivot = (point_swap (pts_dedup) (0) (pivot_idx)))) (PreH15 : (((@Zlength Point) (pts_dedup)) = n)) (PreH16 : (((@Zlength Point) (pts_sorted)) = unique_n)) (PreH17 : (((@Zlength Point) (unique_prefix)) = unique_n)) (PreH18 : (((@Zlength Point) (tail_sorted)) = (unique_n - 1 ))) (PreH19 : (unique_prefix = ((@sublist Point) (0) (unique_n) (pts_pivot)))) (PreH20 : (tail_sorted = ((@sublist Point) (1) (unique_n) (pts_sorted)))) (PreH21 : (suffix = ((@sublist Point) (unique_n) (n) (pts_pivot)))) (PreH22 : ((unique_n - 1 ) = ((@Zlength Point) (tail_sorted)))) (PreH23 : (points_in_bound pts_sorted )) (PreH24 : (points_in_bound tail_sorted )) (PreH25 : (point_in_bound pivot0 )) (PreH26 : (point_dedup_result pts_l pts_dedup unique_n pivot_idx )) (PreH27 : (leftmost pivot0 pts_sorted )) (PreH28 : (point_permutation unique_prefix pts_sorted )) (PreH29 : (point_sorted_range (point_mk (gx) (gy)) pts_sorted 1 (unique_n - 1 ) )) (PreH30 : (point_polar_sorted pivot0 tail_sorted )) (PreH31 : (leftmost pivot0 ((@rev Point) (tail_sorted)) )) (PreH32 : (((Znth 0 pts_sorted inhabitant).(x) ) = gx)) (PreH33 : (((Znth 0 pts_sorted inhabitant).(y) ) = gy)),
  ((&((pts)  # "Point" ->ₛ "y")) # Int  |-> (point_y (pivot0)))
  **  ((&((pts)  # "Point" ->ₛ "x")) # Int  |-> (point_x (pivot0)))
  **  (PointArray.full tail (unique_n - 1 ) tail_sorted )
  **  (PointArray.undef_seg hull retval ((unique_n - 1 ) + 1 ) )
  **  (PointArray.undef_seg hull ((unique_n - 1 ) + 1 ) n )
  **  (PointArray.seg pts unique_n n suffix )
|--
  EX (pts_out: (@list Point)) ,
  “ (((@Zlength Point) (pts_out)) = n) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= n) ”
  &&  “ (((@Zlength Point) (hull_out)) = retval) ”
  &&  “ (points_in_bound pts_out ) ”
  &&  “ (is_convex_hull pts_l hull_out ) ”
  &&  (PointArray.full pts n pts_out )
  **  (PointArray.undef_seg hull retval n )
).

Definition graham_scan_dedup_return_wit_1 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (hull: Z) (pts_out: (@list Point)) (hull_out: (@list Point)) (ret: Z)  (PreH1 : (((@Zlength Point) (pts_out)) = n)) (PreH2 : (0 <= ret)) (PreH3 : (ret <= n)) (PreH4 : (((@Zlength Point) (hull_out)) = ret)) (PreH5 : (points_in_bound pts_out )) (PreH6 : (is_convex_hull pts_l hull_out )),
  (PointArray.full pts n pts_out )
  **  (PointArray.seg hull 0 ret hull_out )
  **  (PointArray.undef_seg hull ret n )
|--
  EX (pts_out_2: (@list Point))  (hull_out_2: (@list Point)) ,
  “ (((@Zlength Point) (pts_out_2)) = n) ”
  &&  “ (0 <= ret) ”
  &&  “ (ret <= n) ”
  &&  “ (((@Zlength Point) (hull_out_2)) = ret) ”
  &&  “ (points_in_bound pts_out_2 ) ”
  &&  “ (is_convex_hull pts_l hull_out_2 ) ”
  &&  (PointArray.full pts n pts_out_2 )
  **  (PointArray.seg hull 0 ret hull_out_2 )
  **  (PointArray.undef_seg hull ret n )
.

Definition graham_scan_dedup_partial_solve_wit_1 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (hull: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 50000)) (PreH3 : (((@Zlength Point) (pts_l)) = n)) (PreH4 : (points_in_bound pts_l )) (PreH5 : (points_not_all_same pts_l )),
  (PointArray.full pts n pts_l )
  **  (PointArray.undef_full hull n )
|--
  “ (1 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (((@Zlength Point) (pts_l)) = n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 < n) ”
  &&  “ (points_in_bound pts_l ) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (((@Zlength Point) (pts_l)) = n) ”
  &&  “ (points_in_bound pts_l ) ”
  &&  “ (points_not_all_same pts_l ) ”
  &&  (PointArray.full pts n pts_l )
  **  (PointArray.undef_full hull n )
.

Definition graham_scan_dedup_partial_solve_wit_2 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (hull: Z) (pts_dedup: (@list Point)) (pivot_out: Z) (unique_n: Z)  (PreH1 : (pivot_out <> 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (((@Zlength Point) (pts_l)) = n)) (PreH5 : (points_in_bound pts_l )) (PreH6 : (points_not_all_same pts_l )) (PreH7 : (((@Zlength Point) (pts_dedup)) = n)) (PreH8 : (points_in_bound pts_dedup )) (PreH9 : (point_dedup_result pts_l pts_dedup unique_n pivot_out )) (PreH10 : (0 <= pivot_out)) (PreH11 : (pivot_out < unique_n)) (PreH12 : (unique_n <= n)) (PreH13 : (2 <= unique_n)),
  (PointArray.full pts n pts_dedup )
  **  (PointArray.undef_full hull n )
|--
  “ (0 <= 0) ”
  &&  “ (0 < n) ”
  &&  “ (0 <= pivot_out) ”
  &&  “ (pivot_out < n) ”
  &&  “ (0 <> pivot_out) ”
  &&  “ (((@Zlength Point) (pts_dedup)) = n) ”
  &&  “ (pivot_out <> 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (((@Zlength Point) (pts_l)) = n) ”
  &&  “ (points_in_bound pts_l ) ”
  &&  “ (points_not_all_same pts_l ) ”
  &&  “ (((@Zlength Point) (pts_dedup)) = n) ”
  &&  “ (points_in_bound pts_dedup ) ”
  &&  “ (point_dedup_result pts_l pts_dedup unique_n pivot_out ) ”
  &&  “ (0 <= pivot_out) ”
  &&  “ (pivot_out < unique_n) ”
  &&  “ (unique_n <= n) ”
  &&  “ (2 <= unique_n) ”
  &&  (PointArray.full pts n pts_dedup )
  **  (PointArray.undef_full hull n )
.

Definition graham_scan_dedup_partial_solve_wit_3 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (hull: Z) (pts_dedup: (@list Point)) (pivot_out: Z) (unique_n: Z)  `(Inhabited Point) (PreH1 : (((@Zlength Point) (pts_dedup)) = n)) (PreH2 : (pivot_out <> 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (((@Zlength Point) (pts_l)) = n)) (PreH6 : (points_in_bound pts_l )) (PreH7 : (points_not_all_same pts_l )) (PreH8 : (((@Zlength Point) (pts_dedup)) = n)) (PreH9 : (points_in_bound pts_dedup )) (PreH10 : (point_dedup_result pts_l pts_dedup unique_n pivot_out )) (PreH11 : (0 <= pivot_out)) (PreH12 : (pivot_out < unique_n)) (PreH13 : (unique_n <= n)) (PreH14 : (2 <= unique_n)),
  (PointArray.full pts n (point_swap (pts_dedup) (0) (pivot_out)) )
  **  (PointArray.undef_full hull n )
|--
  “ (((@Zlength Point) (pts_dedup)) = n) ”
  &&  “ (pivot_out <> 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (((@Zlength Point) (pts_l)) = n) ”
  &&  “ (points_in_bound pts_l ) ”
  &&  “ (points_not_all_same pts_l ) ”
  &&  “ (((@Zlength Point) (pts_dedup)) = n) ”
  &&  “ (points_in_bound pts_dedup ) ”
  &&  “ (point_dedup_result pts_l pts_dedup unique_n pivot_out ) ”
  &&  “ (0 <= pivot_out) ”
  &&  “ (pivot_out < unique_n) ”
  &&  “ (unique_n <= n) ”
  &&  “ (2 <= unique_n) ”
  &&  ((&(((pts + (0 * sizeof( "Point" ))))  # "Point" ->ₛ "x")) # Int  |-> (point_x ((Znth 0 (point_swap (pts_dedup) (0) (pivot_out)) inhabitant))))
  **  (PointArray.missing_i pts 0 0 n (point_swap (pts_dedup) (0) (pivot_out)) )
  **  ((&(((pts + (0 * sizeof( "Point" ))))  # "Point" ->ₛ "y")) # Int  |-> (point_y ((Znth 0 (point_swap (pts_dedup) (0) (pivot_out)) inhabitant))))
  **  (PointArray.undef_full hull n )
.

Definition graham_scan_dedup_partial_solve_wit_4 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (hull: Z) (pts_dedup: (@list Point)) (pivot_out: Z) (unique_n: Z)  `(Inhabited Point) (PreH1 : (pivot_out = 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (((@Zlength Point) (pts_l)) = n)) (PreH5 : (points_in_bound pts_l )) (PreH6 : (points_not_all_same pts_l )) (PreH7 : (((@Zlength Point) (pts_dedup)) = n)) (PreH8 : (points_in_bound pts_dedup )) (PreH9 : (point_dedup_result pts_l pts_dedup unique_n pivot_out )) (PreH10 : (0 <= pivot_out)) (PreH11 : (pivot_out < unique_n)) (PreH12 : (unique_n <= n)) (PreH13 : (2 <= unique_n)),
  (PointArray.full pts n pts_dedup )
  **  (PointArray.undef_full hull n )
|--
  “ (pivot_out = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (((@Zlength Point) (pts_l)) = n) ”
  &&  “ (points_in_bound pts_l ) ”
  &&  “ (points_not_all_same pts_l ) ”
  &&  “ (((@Zlength Point) (pts_dedup)) = n) ”
  &&  “ (points_in_bound pts_dedup ) ”
  &&  “ (point_dedup_result pts_l pts_dedup unique_n pivot_out ) ”
  &&  “ (0 <= pivot_out) ”
  &&  “ (pivot_out < unique_n) ”
  &&  “ (unique_n <= n) ”
  &&  “ (2 <= unique_n) ”
  &&  ((&(((pts + (0 * sizeof( "Point" ))))  # "Point" ->ₛ "x")) # Int  |-> (point_x ((Znth 0 pts_dedup inhabitant))))
  **  (PointArray.missing_i pts 0 0 n pts_dedup )
  **  ((&(((pts + (0 * sizeof( "Point" ))))  # "Point" ->ₛ "y")) # Int  |-> (point_y ((Znth 0 pts_dedup inhabitant))))
  **  (PointArray.undef_full hull n )
.

Definition graham_scan_dedup_partial_solve_wit_5 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (hull: Z) (pts_dedup: (@list Point)) (pivot_out: Z) (unique_n: Z)  `(Inhabited Point) (PreH1 : (((@Zlength Point) (pts_dedup)) = n)) (PreH2 : (pivot_out <> 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (((@Zlength Point) (pts_l)) = n)) (PreH6 : (points_in_bound pts_l )) (PreH7 : (points_not_all_same pts_l )) (PreH8 : (((@Zlength Point) (pts_dedup)) = n)) (PreH9 : (points_in_bound pts_dedup )) (PreH10 : (point_dedup_result pts_l pts_dedup unique_n pivot_out )) (PreH11 : (0 <= pivot_out)) (PreH12 : (pivot_out < unique_n)) (PreH13 : (unique_n <= n)) (PreH14 : (2 <= unique_n)),
  (PointArray.full pts n (point_swap (pts_dedup) (0) (pivot_out)) )
  **  (PointArray.undef_full hull n )
|--
  “ (((@Zlength Point) (pts_dedup)) = n) ”
  &&  “ (pivot_out <> 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (((@Zlength Point) (pts_l)) = n) ”
  &&  “ (points_in_bound pts_l ) ”
  &&  “ (points_not_all_same pts_l ) ”
  &&  “ (((@Zlength Point) (pts_dedup)) = n) ”
  &&  “ (points_in_bound pts_dedup ) ”
  &&  “ (point_dedup_result pts_l pts_dedup unique_n pivot_out ) ”
  &&  “ (0 <= pivot_out) ”
  &&  “ (pivot_out < unique_n) ”
  &&  “ (unique_n <= n) ”
  &&  “ (2 <= unique_n) ”
  &&  ((&(((pts + (0 * sizeof( "Point" ))))  # "Point" ->ₛ "y")) # Int  |-> (point_y ((Znth 0 (point_swap (pts_dedup) (0) (pivot_out)) inhabitant))))
  **  (PointArray.missing_i pts 0 0 n (point_swap (pts_dedup) (0) (pivot_out)) )
  **  ((&(((pts + (0 * sizeof( "Point" ))))  # "Point" ->ₛ "x")) # Int  |-> (point_x ((Znth 0 (point_swap (pts_dedup) (0) (pivot_out)) inhabitant))))
  **  (PointArray.undef_full hull n )
.

Definition graham_scan_dedup_partial_solve_wit_6 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (hull: Z) (pts_dedup: (@list Point)) (pivot_out: Z) (unique_n: Z)  `(Inhabited Point) (PreH1 : (pivot_out = 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (((@Zlength Point) (pts_l)) = n)) (PreH5 : (points_in_bound pts_l )) (PreH6 : (points_not_all_same pts_l )) (PreH7 : (((@Zlength Point) (pts_dedup)) = n)) (PreH8 : (points_in_bound pts_dedup )) (PreH9 : (point_dedup_result pts_l pts_dedup unique_n pivot_out )) (PreH10 : (0 <= pivot_out)) (PreH11 : (pivot_out < unique_n)) (PreH12 : (unique_n <= n)) (PreH13 : (2 <= unique_n)),
  (PointArray.full pts n pts_dedup )
  **  (PointArray.undef_full hull n )
|--
  “ (pivot_out = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (((@Zlength Point) (pts_l)) = n) ”
  &&  “ (points_in_bound pts_l ) ”
  &&  “ (points_not_all_same pts_l ) ”
  &&  “ (((@Zlength Point) (pts_dedup)) = n) ”
  &&  “ (points_in_bound pts_dedup ) ”
  &&  “ (point_dedup_result pts_l pts_dedup unique_n pivot_out ) ”
  &&  “ (0 <= pivot_out) ”
  &&  “ (pivot_out < unique_n) ”
  &&  “ (unique_n <= n) ”
  &&  “ (2 <= unique_n) ”
  &&  ((&(((pts + (0 * sizeof( "Point" ))))  # "Point" ->ₛ "y")) # Int  |-> (point_y ((Znth 0 pts_dedup inhabitant))))
  **  (PointArray.missing_i pts 0 0 n pts_dedup )
  **  ((&(((pts + (0 * sizeof( "Point" ))))  # "Point" ->ₛ "x")) # Int  |-> (point_x ((Znth 0 pts_dedup inhabitant))))
  **  (PointArray.undef_full hull n )
.

Definition graham_scan_dedup_partial_solve_wit_7 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (hull: Z) (pts_dedup: (@list Point)) (pts_pivot: (@list Point)) (unique_prefix: (@list Point)) (suffix: (@list Point)) (pivot0: Point) (unique_n: Z) (gy: Z) (gx: Z) (pivot_idx: Z)  `(Inhabited Point) (PreH1 : (2 <= unique_n)) (PreH2 : (unique_n <= n)) (PreH3 : (n <= 50000)) (PreH4 : (1 <= (unique_n - 1 ))) (PreH5 : ((unique_n - 1 ) < INT_MAX)) (PreH6 : (((unique_n - 1 ) + 1 ) <= n)) (PreH7 : (pivot0 = (point_mk (gx) (gy)))) (PreH8 : (pts_pivot = (point_swap (pts_dedup) (0) (pivot_idx)))) (PreH9 : (((@Zlength Point) (pts_dedup)) = n)) (PreH10 : (((@Zlength Point) (pts_pivot)) = n)) (PreH11 : (((@Zlength Point) (unique_prefix)) = unique_n)) (PreH12 : (unique_prefix = ((@sublist Point) (0) (unique_n) (pts_pivot)))) (PreH13 : (suffix = ((@sublist Point) (unique_n) (n) (pts_pivot)))) (PreH14 : (points_in_bound pts_dedup )) (PreH15 : (points_in_bound pts_pivot )) (PreH16 : (points_in_bound unique_prefix )) (PreH17 : (point_in_bound pivot0 )) (PreH18 : (point_dedup_result pts_l pts_dedup unique_n pivot_idx )) (PreH19 : (point_no_dup_prefix pts_pivot unique_n )) (PreH20 : (leftmost pivot0 unique_prefix )) (PreH21 : (point_polar_cmp_safe_range pivot0 unique_prefix 1 (unique_n - 1 ) )) (PreH22 : (((Znth 0 pts_pivot inhabitant).(x) ) = gx)) (PreH23 : (((Znth 0 pts_pivot inhabitant).(y) ) = gy)),
  (PointArray.full pts unique_n unique_prefix )
  **  (PointArray.seg pts unique_n n suffix )
  **  (PointArray.undef_full hull n )
|--
  “ (0 <= unique_n) ”
  &&  “ (unique_n <= 50000) ”
  &&  “ (0 <= 1) ”
  &&  “ ((-1) <= (unique_n - 1 )) ”
  &&  “ ((unique_n - 1 ) < unique_n) ”
  &&  “ (((@Zlength Point) (unique_prefix)) = unique_n) ”
  &&  “ (points_in_bound unique_prefix ) ”
  &&  “ (point_in_bound (point_mk (gx) (gy)) ) ”
  &&  “ (leftmost (point_mk (gx) (gy)) unique_prefix ) ”
  &&  “ (point_polar_cmp_safe_range (point_mk (gx) (gy)) unique_prefix 1 (unique_n - 1 ) ) ”
  &&  “ (2 <= unique_n) ”
  &&  “ (unique_n <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (1 <= (unique_n - 1 )) ”
  &&  “ ((unique_n - 1 ) < INT_MAX) ”
  &&  “ (((unique_n - 1 ) + 1 ) <= n) ”
  &&  “ (pivot0 = (point_mk (gx) (gy))) ”
  &&  “ (pts_pivot = (point_swap (pts_dedup) (0) (pivot_idx))) ”
  &&  “ (((@Zlength Point) (pts_dedup)) = n) ”
  &&  “ (((@Zlength Point) (pts_pivot)) = n) ”
  &&  “ (((@Zlength Point) (unique_prefix)) = unique_n) ”
  &&  “ (unique_prefix = ((@sublist Point) (0) (unique_n) (pts_pivot))) ”
  &&  “ (suffix = ((@sublist Point) (unique_n) (n) (pts_pivot))) ”
  &&  “ (points_in_bound pts_dedup ) ”
  &&  “ (points_in_bound pts_pivot ) ”
  &&  “ (points_in_bound unique_prefix ) ”
  &&  “ (point_in_bound pivot0 ) ”
  &&  “ (point_dedup_result pts_l pts_dedup unique_n pivot_idx ) ”
  &&  “ (point_no_dup_prefix pts_pivot unique_n ) ”
  &&  “ (leftmost pivot0 unique_prefix ) ”
  &&  “ (point_polar_cmp_safe_range pivot0 unique_prefix 1 (unique_n - 1 ) ) ”
  &&  “ (((Znth 0 pts_pivot inhabitant).(x) ) = gx) ”
  &&  “ (((Znth 0 pts_pivot inhabitant).(y) ) = gy) ”
  &&  (PointArray.full pts unique_n unique_prefix )
  **  (PointArray.seg pts unique_n n suffix )
  **  (PointArray.undef_full hull n )
.

Definition graham_scan_dedup_partial_solve_wit_8 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (hull: Z) (pts_dedup: (@list Point)) (pts_pivot: (@list Point)) (pts_sorted: (@list Point)) (unique_prefix: (@list Point)) (tail_sorted: (@list Point)) (suffix: (@list Point)) (pivot0: Point) (tail: Z) (unique_n: Z) (gy: Z) (gx: Z) (pivot_idx: Z)  `(Inhabited Point) (PreH1 : (tail = (pts + (1 * sizeof( "Point" ))))) (PreH2 : (2 <= unique_n)) (PreH3 : (unique_n <= n)) (PreH4 : (n <= 50000)) (PreH5 : (pivot0 = (point_mk (gx) (gy)))) (PreH6 : (pts_pivot = (point_swap (pts_dedup) (0) (pivot_idx)))) (PreH7 : (((@Zlength Point) (pts_dedup)) = n)) (PreH8 : (((@Zlength Point) (pts_sorted)) = unique_n)) (PreH9 : (((@Zlength Point) (unique_prefix)) = unique_n)) (PreH10 : (((@Zlength Point) (tail_sorted)) = (unique_n - 1 ))) (PreH11 : (unique_prefix = ((@sublist Point) (0) (unique_n) (pts_pivot)))) (PreH12 : (tail_sorted = ((@sublist Point) (1) (unique_n) (pts_sorted)))) (PreH13 : (suffix = ((@sublist Point) (unique_n) (n) (pts_pivot)))) (PreH14 : ((unique_n - 1 ) = ((@Zlength Point) (tail_sorted)))) (PreH15 : (points_in_bound pts_sorted )) (PreH16 : (points_in_bound tail_sorted )) (PreH17 : (point_in_bound pivot0 )) (PreH18 : (point_dedup_result pts_l pts_dedup unique_n pivot_idx )) (PreH19 : (leftmost pivot0 pts_sorted )) (PreH20 : (point_permutation unique_prefix pts_sorted )) (PreH21 : (point_sorted_range (point_mk (gx) (gy)) pts_sorted 1 (unique_n - 1 ) )) (PreH22 : (point_polar_sorted pivot0 tail_sorted )) (PreH23 : (leftmost pivot0 ((@rev Point) (tail_sorted)) )) (PreH24 : (((Znth 0 pts_sorted inhabitant).(x) ) = gx)) (PreH25 : (((Znth 0 pts_sorted inhabitant).(y) ) = gy)),
  (store_point pts pivot0 )
  **  (PointArray.full tail (unique_n - 1 ) tail_sorted )
  **  (PointArray.seg pts unique_n n suffix )
  **  (PointArray.undef_seg hull 0 ((unique_n - 1 ) + 1 ) )
  **  (PointArray.undef_seg hull ((unique_n - 1 ) + 1 ) n )
|--
  “ (1 <= (unique_n - 1 )) ”
  &&  “ ((unique_n - 1 ) < INT_MAX) ”
  &&  “ (((unique_n - 1 ) + 1 ) <= n) ”
  &&  “ ((unique_n - 1 ) = ((@Zlength Point) (tail_sorted))) ”
  &&  “ (point_polar_sorted pivot0 tail_sorted ) ”
  &&  “ (leftmost pivot0 ((@rev Point) (tail_sorted)) ) ”
  &&  “ (point_in_bound pivot0 ) ”
  &&  “ (points_in_bound tail_sorted ) ”
  &&  “ (tail = (pts + (1 * sizeof( "Point" )))) ”
  &&  “ (2 <= unique_n) ”
  &&  “ (unique_n <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (pivot0 = (point_mk (gx) (gy))) ”
  &&  “ (pts_pivot = (point_swap (pts_dedup) (0) (pivot_idx))) ”
  &&  “ (((@Zlength Point) (pts_dedup)) = n) ”
  &&  “ (((@Zlength Point) (pts_sorted)) = unique_n) ”
  &&  “ (((@Zlength Point) (unique_prefix)) = unique_n) ”
  &&  “ (((@Zlength Point) (tail_sorted)) = (unique_n - 1 )) ”
  &&  “ (unique_prefix = ((@sublist Point) (0) (unique_n) (pts_pivot))) ”
  &&  “ (tail_sorted = ((@sublist Point) (1) (unique_n) (pts_sorted))) ”
  &&  “ (suffix = ((@sublist Point) (unique_n) (n) (pts_pivot))) ”
  &&  “ ((unique_n - 1 ) = ((@Zlength Point) (tail_sorted))) ”
  &&  “ (points_in_bound pts_sorted ) ”
  &&  “ (points_in_bound tail_sorted ) ”
  &&  “ (point_in_bound pivot0 ) ”
  &&  “ (point_dedup_result pts_l pts_dedup unique_n pivot_idx ) ”
  &&  “ (leftmost pivot0 pts_sorted ) ”
  &&  “ (point_permutation unique_prefix pts_sorted ) ”
  &&  “ (point_sorted_range (point_mk (gx) (gy)) pts_sorted 1 (unique_n - 1 ) ) ”
  &&  “ (point_polar_sorted pivot0 tail_sorted ) ”
  &&  “ (leftmost pivot0 ((@rev Point) (tail_sorted)) ) ”
  &&  “ (((Znth 0 pts_sorted inhabitant).(x) ) = gx) ”
  &&  “ (((Znth 0 pts_sorted inhabitant).(y) ) = gy) ”
  &&  (store_point pts pivot0 )
  **  (PointArray.full tail (unique_n - 1 ) tail_sorted )
  **  (PointArray.undef_seg hull 0 ((unique_n - 1 ) + 1 ) )
  **  (PointArray.undef_seg hull ((unique_n - 1 ) + 1 ) n )
  **  (PointArray.seg pts unique_n n suffix )
.

(* Shallow FunAssertion specs for build_hull_from_sorted_tail_dedup. *)
Definition build_hull_from_sorted_tail_dedup_sig : FuncSig := ([ * struct "Point";  * struct "Point"; i32;  * struct "Point"], i32)%ctype.

Definition build_hull_from_sorted_tail_dedup_low_level_spec : naive_C_Rules.Spec build_hull_from_sorted_tail_dedup_sig :=
  fun F =>
ALL (pivot0: Point),
ALL (l: (@list Point)),
ALL (n_full: Z),
ALL (X: (unit -> ((@list Point) -> Prop))),
HoareFun ([ * struct "Point";  * struct "Point"; i32;  * struct "Point"], i32)%ctype
  (fun '((_ as pivot), ((_ as sorted_tail), ((_ as tail_n), (_ as hull)))) =>
  (“ (1 <= tail_n) ”
  &&  “ (tail_n < INT_MAX) ”
  &&  “ ((tail_n + 1 ) <= n_full) ”
  &&  “ (tail_n = ((@Zlength Point) (l))) ”
  &&  “ (point_polar_sorted pivot0 l ) ”
  &&  “ (leftmost pivot0 ((@rev Point) (l)) ) ”
  &&  “ (point_in_bound pivot0 ) ”
  &&  “ (points_in_bound l ) ”
  &&  “ ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (empty_point_stack)) (build_hull (pivot0) (l)) X ) ”
  &&  (store_point pivot pivot0 )
  **  (PointArray.full sorted_tail tail_n l )
  **  (PointArray.undef_seg hull 0 (tail_n + 1 ) )
  **  (PointArray.undef_seg hull (tail_n + 1 ) n_full )))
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
  **  (PointArray.undef_seg hull retval (tail_n + 1 ) )
  **  (PointArray.undef_seg hull (tail_n + 1 ) n_full )))
  F.

Definition build_hull_from_sorted_tail_dedup_high_level_spec : naive_C_Rules.Spec build_hull_from_sorted_tail_dedup_sig :=
  fun F =>
ALL (pivot0: Point),
ALL (l: (@list Point)),
ALL (n_full: Z),
HoareFun ([ * struct "Point";  * struct "Point"; i32;  * struct "Point"], i32)%ctype
  (fun '((_ as pivot), ((_ as sorted_tail), ((_ as tail_n), (_ as hull)))) =>
  (“ (1 <= tail_n) ”
  &&  “ (tail_n < INT_MAX) ”
  &&  “ ((tail_n + 1 ) <= n_full) ”
  &&  “ (tail_n = ((@Zlength Point) (l))) ”
  &&  “ (point_polar_sorted pivot0 l ) ”
  &&  “ (leftmost pivot0 ((@rev Point) (l)) ) ”
  &&  “ (point_in_bound pivot0 ) ”
  &&  “ (points_in_bound l ) ”
  &&  (store_point pivot pivot0 )
  **  (PointArray.full sorted_tail tail_n l )
  **  (PointArray.undef_seg hull 0 (tail_n + 1 ) )
  **  (PointArray.undef_seg hull (tail_n + 1 ) n_full )))
  (fun '((_ as pivot), ((_ as sorted_tail), ((_ as tail_n), (_ as hull)))) retval =>
  (EX (hull_out: (@list Point)) ,
  “ (retval = ((@Zlength Point) (hull_out))) ”
  &&  “ (point_in_bound pivot0 ) ”
  &&  “ (points_in_bound l ) ”
  &&  “ (is_convex_hull ((@cons Point) (pivot0) (l)) hull_out ) ”
  &&  (store_point pivot pivot0 )
  **  (PointArray.full sorted_tail tail_n l )
  **  (PointArray.seg hull 0 retval hull_out )
  **  (PointArray.undef_seg hull retval (tail_n + 1 ) )
  **  (PointArray.undef_seg hull (tail_n + 1 ) n_full )))
  F.

Definition build_hull_from_sorted_tail_dedup_low_level_spec_entail_high_level_spec :=
forall (pivot0: Point) (l: (@list Point)) (n_full: Z) (pivot: Z) (sorted_tail: Z) (tail_n: Z) (hull: Z) ,
  (“ (1 <= tail_n) ”
  &&  “ (tail_n < INT_MAX) ”
  &&  “ ((tail_n + 1 ) <= n_full) ”
  &&  “ (tail_n = ((@Zlength Point) (l))) ”
  &&  “ (point_polar_sorted pivot0 l ) ”
  &&  “ (leftmost pivot0 ((@rev Point) (l)) ) ”
  &&  “ (point_in_bound pivot0 ) ”
  &&  “ (points_in_bound l ) ”
  &&  (store_point pivot pivot0 )
  **  (PointArray.full sorted_tail tail_n l )
  **  (PointArray.undef_seg hull 0 (tail_n + 1 ) )
  **  (PointArray.undef_seg hull (tail_n + 1 ) n_full ))
|--
EX (pivot0_2: Point) (l_2: (@list Point)) (n_full_2: Z) (X: (unit -> ((@list Point) -> Prop))) ,
  (“ (1 <= tail_n) ”
  &&  “ (tail_n < INT_MAX) ”
  &&  “ ((tail_n + 1 ) <= n_full_2) ”
  &&  “ (tail_n = ((@Zlength Point) (l_2))) ”
  &&  “ (point_polar_sorted pivot0_2 l_2 ) ”
  &&  “ (leftmost pivot0_2 ((@rev Point) (l_2)) ) ”
  &&  “ (point_in_bound pivot0_2 ) ”
  &&  “ (points_in_bound l_2 ) ”
  &&  “ ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (empty_point_stack)) (build_hull (pivot0_2) (l_2)) X ) ”
  &&  (store_point pivot pivot0_2 )
  **  (PointArray.full sorted_tail tail_n l_2 )
  **  (PointArray.undef_seg hull 0 (tail_n + 1 ) )
  **  (PointArray.undef_seg hull (tail_n + 1 ) n_full_2 ))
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
  **  (PointArray.undef_seg hull retval (tail_n + 1 ) )
  **  (PointArray.undef_seg hull (tail_n + 1 ) n_full_2 ))
  -*
  (EX (hull_out: (@list Point)) ,
  “ (retval = ((@Zlength Point) (hull_out))) ”
  &&  “ (point_in_bound pivot0 ) ”
  &&  “ (points_in_bound l ) ”
  &&  “ (is_convex_hull ((@cons Point) (pivot0) (l)) hull_out ) ”
  &&  (store_point pivot pivot0 )
  **  (PointArray.full sorted_tail tail_n l )
  **  (PointArray.seg hull 0 retval hull_out )
  **  (PointArray.undef_seg hull retval (tail_n + 1 ) )
  **  (PointArray.undef_seg hull (tail_n + 1 ) n_full )))
.

Module Type VC_Correct.

Include point_array_Strategy_Correct.
Include safeexec_Strategy_Correct.

Axiom proof_of_leftdown_dedup_safety_wit_1 : leftdown_dedup_safety_wit_1.
Axiom proof_of_leftdown_dedup_safety_wit_2 : leftdown_dedup_safety_wit_2.
Axiom proof_of_leftdown_dedup_safety_wit_3 : leftdown_dedup_safety_wit_3.
Axiom proof_of_leftdown_dedup_safety_wit_4 : leftdown_dedup_safety_wit_4.
Axiom proof_of_leftdown_dedup_safety_wit_5 : leftdown_dedup_safety_wit_5.
Axiom proof_of_leftdown_dedup_safety_wit_6 : leftdown_dedup_safety_wit_6.
Axiom proof_of_leftdown_dedup_safety_wit_7 : leftdown_dedup_safety_wit_7.
Axiom proof_of_leftdown_dedup_entail_wit_1 : leftdown_dedup_entail_wit_1.
Axiom proof_of_leftdown_dedup_return_wit_1 : leftdown_dedup_return_wit_1.
Axiom proof_of_leftdown_dedup_return_wit_2 : leftdown_dedup_return_wit_2.
Axiom proof_of_leftdown_dedup_return_wit_3 : leftdown_dedup_return_wit_3.
Axiom proof_of_leftdown_dedup_return_wit_4 : leftdown_dedup_return_wit_4.
Axiom proof_of_leftdown_dedup_return_wit_5 : leftdown_dedup_return_wit_5.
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
Axiom proof_of_cmp_polar_partial_solve_wit_2_pure : cmp_polar_partial_solve_wit_2_pure.
Axiom proof_of_cmp_polar_partial_solve_wit_2 : cmp_polar_partial_solve_wit_2.
Axiom proof_of_build_hull_from_sorted_tail_dedup_safety_wit_1 : build_hull_from_sorted_tail_dedup_safety_wit_1.
Axiom proof_of_build_hull_from_sorted_tail_dedup_safety_wit_2 : build_hull_from_sorted_tail_dedup_safety_wit_2.
Axiom proof_of_build_hull_from_sorted_tail_dedup_safety_wit_3 : build_hull_from_sorted_tail_dedup_safety_wit_3.
Axiom proof_of_build_hull_from_sorted_tail_dedup_safety_wit_4 : build_hull_from_sorted_tail_dedup_safety_wit_4.
Axiom proof_of_build_hull_from_sorted_tail_dedup_safety_wit_5 : build_hull_from_sorted_tail_dedup_safety_wit_5.
Axiom proof_of_build_hull_from_sorted_tail_dedup_safety_wit_6 : build_hull_from_sorted_tail_dedup_safety_wit_6.
Axiom proof_of_build_hull_from_sorted_tail_dedup_safety_wit_7 : build_hull_from_sorted_tail_dedup_safety_wit_7.
Axiom proof_of_build_hull_from_sorted_tail_dedup_safety_wit_8 : build_hull_from_sorted_tail_dedup_safety_wit_8.
Axiom proof_of_build_hull_from_sorted_tail_dedup_safety_wit_9 : build_hull_from_sorted_tail_dedup_safety_wit_9.
Axiom proof_of_build_hull_from_sorted_tail_dedup_safety_wit_10 : build_hull_from_sorted_tail_dedup_safety_wit_10.
Axiom proof_of_build_hull_from_sorted_tail_dedup_safety_wit_11 : build_hull_from_sorted_tail_dedup_safety_wit_11.
Axiom proof_of_build_hull_from_sorted_tail_dedup_safety_wit_12 : build_hull_from_sorted_tail_dedup_safety_wit_12.
Axiom proof_of_build_hull_from_sorted_tail_dedup_safety_wit_13 : build_hull_from_sorted_tail_dedup_safety_wit_13.
Axiom proof_of_build_hull_from_sorted_tail_dedup_safety_wit_14 : build_hull_from_sorted_tail_dedup_safety_wit_14.
Axiom proof_of_build_hull_from_sorted_tail_dedup_safety_wit_15 : build_hull_from_sorted_tail_dedup_safety_wit_15.
Axiom proof_of_build_hull_from_sorted_tail_dedup_safety_wit_16 : build_hull_from_sorted_tail_dedup_safety_wit_16.
Axiom proof_of_build_hull_from_sorted_tail_dedup_safety_wit_17 : build_hull_from_sorted_tail_dedup_safety_wit_17.
Axiom proof_of_build_hull_from_sorted_tail_dedup_safety_wit_18 : build_hull_from_sorted_tail_dedup_safety_wit_18.
Axiom proof_of_build_hull_from_sorted_tail_dedup_safety_wit_19 : build_hull_from_sorted_tail_dedup_safety_wit_19.
Axiom proof_of_build_hull_from_sorted_tail_dedup_safety_wit_20 : build_hull_from_sorted_tail_dedup_safety_wit_20.
Axiom proof_of_build_hull_from_sorted_tail_dedup_safety_wit_21 : build_hull_from_sorted_tail_dedup_safety_wit_21.
Axiom proof_of_build_hull_from_sorted_tail_dedup_safety_wit_22 : build_hull_from_sorted_tail_dedup_safety_wit_22.
Axiom proof_of_build_hull_from_sorted_tail_dedup_entail_wit_1 : build_hull_from_sorted_tail_dedup_entail_wit_1.
Axiom proof_of_build_hull_from_sorted_tail_dedup_entail_wit_2 : build_hull_from_sorted_tail_dedup_entail_wit_2.
Axiom proof_of_build_hull_from_sorted_tail_dedup_entail_wit_3 : build_hull_from_sorted_tail_dedup_entail_wit_3.
Axiom proof_of_build_hull_from_sorted_tail_dedup_entail_wit_4_1 : build_hull_from_sorted_tail_dedup_entail_wit_4_1.
Axiom proof_of_build_hull_from_sorted_tail_dedup_entail_wit_4_2 : build_hull_from_sorted_tail_dedup_entail_wit_4_2.
Axiom proof_of_build_hull_from_sorted_tail_dedup_return_wit_1 : build_hull_from_sorted_tail_dedup_return_wit_1.
Axiom proof_of_build_hull_from_sorted_tail_dedup_partial_solve_wit_1 : build_hull_from_sorted_tail_dedup_partial_solve_wit_1.
Axiom proof_of_build_hull_from_sorted_tail_dedup_partial_solve_wit_2 : build_hull_from_sorted_tail_dedup_partial_solve_wit_2.
Axiom proof_of_build_hull_from_sorted_tail_dedup_partial_solve_wit_3 : build_hull_from_sorted_tail_dedup_partial_solve_wit_3.
Axiom proof_of_build_hull_from_sorted_tail_dedup_partial_solve_wit_4 : build_hull_from_sorted_tail_dedup_partial_solve_wit_4.
Axiom proof_of_build_hull_from_sorted_tail_dedup_partial_solve_wit_5 : build_hull_from_sorted_tail_dedup_partial_solve_wit_5.
Axiom proof_of_build_hull_from_sorted_tail_dedup_partial_solve_wit_6 : build_hull_from_sorted_tail_dedup_partial_solve_wit_6.
Axiom proof_of_build_hull_from_sorted_tail_dedup_partial_solve_wit_7 : build_hull_from_sorted_tail_dedup_partial_solve_wit_7.
Axiom proof_of_build_hull_from_sorted_tail_dedup_partial_solve_wit_8 : build_hull_from_sorted_tail_dedup_partial_solve_wit_8.
Axiom proof_of_build_hull_from_sorted_tail_dedup_partial_solve_wit_9_pure : build_hull_from_sorted_tail_dedup_partial_solve_wit_9_pure.
Axiom proof_of_build_hull_from_sorted_tail_dedup_partial_solve_wit_9 : build_hull_from_sorted_tail_dedup_partial_solve_wit_9.
Axiom proof_of_build_hull_from_sorted_tail_dedup_partial_solve_wit_10 : build_hull_from_sorted_tail_dedup_partial_solve_wit_10.
Axiom proof_of_build_hull_from_sorted_tail_dedup_partial_solve_wit_11 : build_hull_from_sorted_tail_dedup_partial_solve_wit_11.
Axiom proof_of_build_hull_from_sorted_tail_dedup_partial_solve_wit_12 : build_hull_from_sorted_tail_dedup_partial_solve_wit_12.
Axiom proof_of_build_hull_from_sorted_tail_dedup_partial_solve_wit_13 : build_hull_from_sorted_tail_dedup_partial_solve_wit_13.
Axiom proof_of_build_hull_from_sorted_tail_dedup_partial_solve_wit_14 : build_hull_from_sorted_tail_dedup_partial_solve_wit_14.
Axiom proof_of_build_hull_from_sorted_tail_dedup_partial_solve_wit_15 : build_hull_from_sorted_tail_dedup_partial_solve_wit_15.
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
Axiom proof_of_quicksort_polar_points_partial_solve_wit_2_pure : quicksort_polar_points_partial_solve_wit_2_pure.
Axiom proof_of_quicksort_polar_points_partial_solve_wit_2 : quicksort_polar_points_partial_solve_wit_2.
Axiom proof_of_quicksort_polar_points_partial_solve_wit_3_pure : quicksort_polar_points_partial_solve_wit_3_pure.
Axiom proof_of_quicksort_polar_points_partial_solve_wit_3 : quicksort_polar_points_partial_solve_wit_3.
Axiom proof_of_quicksort_polar_points_partial_solve_wit_4_pure : quicksort_polar_points_partial_solve_wit_4_pure.
Axiom proof_of_quicksort_polar_points_partial_solve_wit_4 : quicksort_polar_points_partial_solve_wit_4.
Axiom proof_of_dedup_points_and_find_leftmost_safety_wit_1 : dedup_points_and_find_leftmost_safety_wit_1.
Axiom proof_of_dedup_points_and_find_leftmost_safety_wit_2 : dedup_points_and_find_leftmost_safety_wit_2.
Axiom proof_of_dedup_points_and_find_leftmost_safety_wit_3 : dedup_points_and_find_leftmost_safety_wit_3.
Axiom proof_of_dedup_points_and_find_leftmost_safety_wit_4 : dedup_points_and_find_leftmost_safety_wit_4.
Axiom proof_of_dedup_points_and_find_leftmost_safety_wit_5 : dedup_points_and_find_leftmost_safety_wit_5.
Axiom proof_of_dedup_points_and_find_leftmost_safety_wit_6 : dedup_points_and_find_leftmost_safety_wit_6.
Axiom proof_of_dedup_points_and_find_leftmost_safety_wit_7 : dedup_points_and_find_leftmost_safety_wit_7.
Axiom proof_of_dedup_points_and_find_leftmost_safety_wit_8 : dedup_points_and_find_leftmost_safety_wit_8.
Axiom proof_of_dedup_points_and_find_leftmost_safety_wit_9 : dedup_points_and_find_leftmost_safety_wit_9.
Axiom proof_of_dedup_points_and_find_leftmost_safety_wit_10 : dedup_points_and_find_leftmost_safety_wit_10.
Axiom proof_of_dedup_points_and_find_leftmost_safety_wit_11 : dedup_points_and_find_leftmost_safety_wit_11.
Axiom proof_of_dedup_points_and_find_leftmost_safety_wit_12 : dedup_points_and_find_leftmost_safety_wit_12.
Axiom proof_of_dedup_points_and_find_leftmost_safety_wit_13 : dedup_points_and_find_leftmost_safety_wit_13.
Axiom proof_of_dedup_points_and_find_leftmost_safety_wit_14 : dedup_points_and_find_leftmost_safety_wit_14.
Axiom proof_of_dedup_points_and_find_leftmost_safety_wit_15 : dedup_points_and_find_leftmost_safety_wit_15.
Axiom proof_of_dedup_points_and_find_leftmost_safety_wit_16 : dedup_points_and_find_leftmost_safety_wit_16.
Axiom proof_of_dedup_points_and_find_leftmost_safety_wit_17 : dedup_points_and_find_leftmost_safety_wit_17.
Axiom proof_of_dedup_points_and_find_leftmost_safety_wit_18 : dedup_points_and_find_leftmost_safety_wit_18.
Axiom proof_of_dedup_points_and_find_leftmost_safety_wit_19 : dedup_points_and_find_leftmost_safety_wit_19.
Axiom proof_of_dedup_points_and_find_leftmost_safety_wit_20 : dedup_points_and_find_leftmost_safety_wit_20.
Axiom proof_of_dedup_points_and_find_leftmost_safety_wit_21 : dedup_points_and_find_leftmost_safety_wit_21.
Axiom proof_of_dedup_points_and_find_leftmost_safety_wit_22 : dedup_points_and_find_leftmost_safety_wit_22.
Axiom proof_of_dedup_points_and_find_leftmost_safety_wit_23 : dedup_points_and_find_leftmost_safety_wit_23.
Axiom proof_of_dedup_points_and_find_leftmost_safety_wit_24 : dedup_points_and_find_leftmost_safety_wit_24.
Axiom proof_of_dedup_points_and_find_leftmost_safety_wit_25 : dedup_points_and_find_leftmost_safety_wit_25.
Axiom proof_of_dedup_points_and_find_leftmost_safety_wit_26 : dedup_points_and_find_leftmost_safety_wit_26.
Axiom proof_of_dedup_points_and_find_leftmost_safety_wit_27 : dedup_points_and_find_leftmost_safety_wit_27.
Axiom proof_of_dedup_points_and_find_leftmost_safety_wit_28 : dedup_points_and_find_leftmost_safety_wit_28.
Axiom proof_of_dedup_points_and_find_leftmost_safety_wit_29 : dedup_points_and_find_leftmost_safety_wit_29.
Axiom proof_of_dedup_points_and_find_leftmost_safety_wit_30 : dedup_points_and_find_leftmost_safety_wit_30.
Axiom proof_of_dedup_points_and_find_leftmost_safety_wit_31 : dedup_points_and_find_leftmost_safety_wit_31.
Axiom proof_of_dedup_points_and_find_leftmost_safety_wit_32 : dedup_points_and_find_leftmost_safety_wit_32.
Axiom proof_of_dedup_points_and_find_leftmost_safety_wit_33 : dedup_points_and_find_leftmost_safety_wit_33.
Axiom proof_of_dedup_points_and_find_leftmost_entail_wit_1 : dedup_points_and_find_leftmost_entail_wit_1.
Axiom proof_of_dedup_points_and_find_leftmost_entail_wit_2 : dedup_points_and_find_leftmost_entail_wit_2.
Axiom proof_of_dedup_points_and_find_leftmost_entail_wit_3_1 : dedup_points_and_find_leftmost_entail_wit_3_1.
Axiom proof_of_dedup_points_and_find_leftmost_entail_wit_3_2 : dedup_points_and_find_leftmost_entail_wit_3_2.
Axiom proof_of_dedup_points_and_find_leftmost_entail_wit_4_1 : dedup_points_and_find_leftmost_entail_wit_4_1.
Axiom proof_of_dedup_points_and_find_leftmost_entail_wit_4_2 : dedup_points_and_find_leftmost_entail_wit_4_2.
Axiom proof_of_dedup_points_and_find_leftmost_entail_wit_5_1 : dedup_points_and_find_leftmost_entail_wit_5_1.
Axiom proof_of_dedup_points_and_find_leftmost_entail_wit_5_2 : dedup_points_and_find_leftmost_entail_wit_5_2.
Axiom proof_of_dedup_points_and_find_leftmost_entail_wit_5_3 : dedup_points_and_find_leftmost_entail_wit_5_3.
Axiom proof_of_dedup_points_and_find_leftmost_entail_wit_5_4 : dedup_points_and_find_leftmost_entail_wit_5_4.
Axiom proof_of_dedup_points_and_find_leftmost_entail_wit_5_5 : dedup_points_and_find_leftmost_entail_wit_5_5.
Axiom proof_of_dedup_points_and_find_leftmost_entail_wit_5_6 : dedup_points_and_find_leftmost_entail_wit_5_6.
Axiom proof_of_dedup_points_and_find_leftmost_return_wit_1 : dedup_points_and_find_leftmost_return_wit_1.
Axiom proof_of_dedup_points_and_find_leftmost_partial_solve_wit_1 : dedup_points_and_find_leftmost_partial_solve_wit_1.
Axiom proof_of_dedup_points_and_find_leftmost_partial_solve_wit_2 : dedup_points_and_find_leftmost_partial_solve_wit_2.
Axiom proof_of_dedup_points_and_find_leftmost_partial_solve_wit_3 : dedup_points_and_find_leftmost_partial_solve_wit_3.
Axiom proof_of_dedup_points_and_find_leftmost_partial_solve_wit_4 : dedup_points_and_find_leftmost_partial_solve_wit_4.
Axiom proof_of_dedup_points_and_find_leftmost_partial_solve_wit_5 : dedup_points_and_find_leftmost_partial_solve_wit_5.
Axiom proof_of_dedup_points_and_find_leftmost_partial_solve_wit_6 : dedup_points_and_find_leftmost_partial_solve_wit_6.
Axiom proof_of_dedup_points_and_find_leftmost_partial_solve_wit_7 : dedup_points_and_find_leftmost_partial_solve_wit_7.
Axiom proof_of_dedup_points_and_find_leftmost_partial_solve_wit_8 : dedup_points_and_find_leftmost_partial_solve_wit_8.
Axiom proof_of_dedup_points_and_find_leftmost_partial_solve_wit_9 : dedup_points_and_find_leftmost_partial_solve_wit_9.
Axiom proof_of_dedup_points_and_find_leftmost_partial_solve_wit_10 : dedup_points_and_find_leftmost_partial_solve_wit_10.
Axiom proof_of_graham_scan_dedup_safety_wit_1 : graham_scan_dedup_safety_wit_1.
Axiom proof_of_graham_scan_dedup_safety_wit_2 : graham_scan_dedup_safety_wit_2.
Axiom proof_of_graham_scan_dedup_safety_wit_3 : graham_scan_dedup_safety_wit_3.
Axiom proof_of_graham_scan_dedup_safety_wit_4 : graham_scan_dedup_safety_wit_4.
Axiom proof_of_graham_scan_dedup_safety_wit_5 : graham_scan_dedup_safety_wit_5.
Axiom proof_of_graham_scan_dedup_safety_wit_6 : graham_scan_dedup_safety_wit_6.
Axiom proof_of_graham_scan_dedup_safety_wit_7 : graham_scan_dedup_safety_wit_7.
Axiom proof_of_graham_scan_dedup_safety_wit_8 : graham_scan_dedup_safety_wit_8.
Axiom proof_of_graham_scan_dedup_safety_wit_9 : graham_scan_dedup_safety_wit_9.
Axiom proof_of_graham_scan_dedup_safety_wit_10 : graham_scan_dedup_safety_wit_10.
Axiom proof_of_graham_scan_dedup_safety_wit_11 : graham_scan_dedup_safety_wit_11.
Axiom proof_of_graham_scan_dedup_safety_wit_12 : graham_scan_dedup_safety_wit_12.
Axiom proof_of_graham_scan_dedup_safety_wit_13 : graham_scan_dedup_safety_wit_13.
Axiom proof_of_graham_scan_dedup_safety_wit_14 : graham_scan_dedup_safety_wit_14.
Axiom proof_of_graham_scan_dedup_safety_wit_15 : graham_scan_dedup_safety_wit_15.
Axiom proof_of_graham_scan_dedup_entail_wit_1 : graham_scan_dedup_entail_wit_1.
Axiom proof_of_graham_scan_dedup_entail_wit_2_1 : graham_scan_dedup_entail_wit_2_1.
Axiom proof_of_graham_scan_dedup_entail_wit_2_2 : graham_scan_dedup_entail_wit_2_2.
Axiom proof_of_graham_scan_dedup_entail_wit_3 : graham_scan_dedup_entail_wit_3.
Axiom proof_of_graham_scan_dedup_entail_wit_4 : graham_scan_dedup_entail_wit_4.
Axiom proof_of_graham_scan_dedup_return_wit_1 : graham_scan_dedup_return_wit_1.
Axiom proof_of_graham_scan_dedup_partial_solve_wit_1 : graham_scan_dedup_partial_solve_wit_1.
Axiom proof_of_graham_scan_dedup_partial_solve_wit_2 : graham_scan_dedup_partial_solve_wit_2.
Axiom proof_of_graham_scan_dedup_partial_solve_wit_3 : graham_scan_dedup_partial_solve_wit_3.
Axiom proof_of_graham_scan_dedup_partial_solve_wit_4 : graham_scan_dedup_partial_solve_wit_4.
Axiom proof_of_graham_scan_dedup_partial_solve_wit_5 : graham_scan_dedup_partial_solve_wit_5.
Axiom proof_of_graham_scan_dedup_partial_solve_wit_6 : graham_scan_dedup_partial_solve_wit_6.
Axiom proof_of_graham_scan_dedup_partial_solve_wit_7 : graham_scan_dedup_partial_solve_wit_7.
Axiom proof_of_graham_scan_dedup_partial_solve_wit_8 : graham_scan_dedup_partial_solve_wit_8.
Axiom proof_of_build_hull_from_sorted_tail_dedup_low_level_spec_entail_high_level_spec : build_hull_from_sorted_tail_dedup_low_level_spec_entail_high_level_spec.

End VC_Correct.
