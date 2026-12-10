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
Module andrew_monotone_chain.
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
  **  (PointArray.undef_full hull (2 * n ) )))
  (fun '((_ as pts), ((_ as n), (_ as hull))) retval =>
  (EX (pts_out: (@list Point))  (hull_out: (@list Point)) ,
  “ (((@Zlength Point) (pts_out)) = n) ”
  &&  “ (2 <= retval) ”
  &&  “ (retval <= (2 * n )) ”
  &&  “ (((@Zlength Point) (hull_out)) = retval) ”
  &&  “ (points_in_bound pts_out ) ”
  &&  “ (point_permutation pts_l pts_out ) ”
  &&  “ (point_xy_sorted pts_out ) ”
  &&  “ (is_convex_hull pts_l hull_out ) ”
  &&  (PointArray.full pts n pts_out )
  **  (PointArray.seg hull 0 retval hull_out )
  **  (PointArray.undef_seg hull retval (2 * n ) )))
  F.
End andrew_monotone_chain.
Module andrew_build_from_sorted.
Definition low_level_spec : naive_C_Rules.Spec ([ * struct "Point"; i32;  * struct "Point"], i32)%ctype :=
  fun F =>
ALL (pts_l: (@list Point)),
ALL (X: (unit -> ((@list Point) -> Prop))),
HoareFun ([ * struct "Point"; i32;  * struct "Point"], i32)%ctype
  (fun '((_ as pts), ((_ as n), (_ as hull))) =>
  (“ (2 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (((@Zlength Point) (pts_l)) = n) ”
  &&  “ (points_in_bound pts_l ) ”
  &&  “ (points_not_all_same pts_l ) ”
  &&  “ (point_xy_sorted pts_l ) ”
  &&  “ ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (empty_point_stack)) (andrew_monotone_chain_m (pts_l)) X ) ”
  &&  (PointArray.full pts n pts_l )
  **  (PointArray.undef_full hull (2 * n ) )))
  (fun '((_ as pts), ((_ as n), (_ as hull))) retval =>
  (EX (pts_out: (@list Point))  (hull_out: (@list Point)) ,
  “ (((@Zlength Point) (pts_out)) = n) ”
  &&  “ (2 <= retval) ”
  &&  “ (retval <= (2 * n )) ”
  &&  “ (((@Zlength Point) (hull_out)) = retval) ”
  &&  “ (points_in_bound pts_out ) ”
  &&  “ (point_permutation pts_l pts_out ) ”
  &&  “ (point_xy_sorted pts_out ) ”
  &&  “ ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (hull_out)))) ((@Monad.ret ( StateRelMonad.M  (@list Point)) _ unit) (tt)) X ) ”
  &&  (PointArray.full pts n pts_out )
  **  (PointArray.seg hull 0 retval hull_out )
  **  (PointArray.undef_seg hull retval (2 * n ) )))
  F.
Definition high_level_spec : naive_C_Rules.Spec ([ * struct "Point"; i32;  * struct "Point"], i32)%ctype :=
  fun F =>
ALL (pts_l: (@list Point)),
HoareFun ([ * struct "Point"; i32;  * struct "Point"], i32)%ctype
  (fun '((_ as pts), ((_ as n), (_ as hull))) =>
  (“ (2 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (((@Zlength Point) (pts_l)) = n) ”
  &&  “ (points_in_bound pts_l ) ”
  &&  “ (points_not_all_same pts_l ) ”
  &&  “ (point_xy_sorted pts_l ) ”
  &&  (PointArray.full pts n pts_l )
  **  (PointArray.undef_full hull (2 * n ) )))
  (fun '((_ as pts), ((_ as n), (_ as hull))) retval =>
  (EX (pts_out: (@list Point))  (hull_out: (@list Point)) ,
  “ (((@Zlength Point) (pts_out)) = n) ”
  &&  “ (2 <= retval) ”
  &&  “ (retval <= (2 * n )) ”
  &&  “ (((@Zlength Point) (hull_out)) = retval) ”
  &&  “ (points_in_bound pts_out ) ”
  &&  “ (point_permutation pts_l pts_out ) ”
  &&  “ (point_xy_sorted pts_out ) ”
  &&  “ (is_convex_hull pts_l hull_out ) ”
  &&  (PointArray.full pts n pts_out )
  **  (PointArray.seg hull 0 retval hull_out )
  **  (PointArray.undef_seg hull retval (2 * n ) )))
  F.
End andrew_build_from_sorted.
Module quicksort_xy_points.
Definition default : naive_C_Rules.Spec ([ * struct "Point"; i32; i32; i32], void)%ctype :=
  fun F =>
ALL (pts_l: (@list Point)),
HoareFun ([ * struct "Point"; i32; i32; i32], void)%ctype
  (fun '((_ as pts), ((_ as n), ((_ as left), (_ as right)))) =>
  (“ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= left) ”
  &&  “ ((-1) <= right) ”
  &&  “ (right < n) ”
  &&  “ (((@Zlength Point) (pts_l)) = n) ”
  &&  “ (points_in_bound pts_l ) ”
  &&  (PointArray.full pts n pts_l )))
  (fun '((_ as pts), ((_ as n), ((_ as left), (_ as right)))) (_ : unit) =>
  (EX (pts_out: (@list Point)) ,
  “ (((@Zlength Point) (pts_out)) = n) ”
  &&  “ (points_in_bound pts_out ) ”
  &&  “ (point_permutation pts_l pts_out ) ”
  &&  “ (point_same_outside_range pts_l pts_out left right ) ”
  &&  “ (point_xy_sorted_range pts_out left right ) ”
  &&  (PointArray.full pts n pts_out )))
  F.
End quicksort_xy_points.
Module partition_xy_points.
Definition default : naive_C_Rules.Spec ([ * struct "Point"; i32; i32; i32], i32)%ctype :=
  fun F =>
ALL (pts_l: (@list Point)),
HoareFun ([ * struct "Point"; i32; i32; i32], i32)%ctype
  (fun '((_ as pts), ((_ as n), ((_ as low), (_ as high)))) =>
  (“ (0 <= low) ”
  &&  “ (low <= high) ”
  &&  “ (high < n) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (((@Zlength Point) (pts_l)) = n) ”
  &&  “ (points_in_bound pts_l ) ”
  &&  (PointArray.full pts n pts_l )))
  (fun '((_ as pts), ((_ as n), ((_ as low), (_ as high)))) retval =>
  (EX (pts_out: (@list Point)) ,
  “ (low <= retval) ”
  &&  “ (retval <= high) ”
  &&  “ (((@Zlength Point) (pts_out)) = n) ”
  &&  “ (points_in_bound pts_out ) ”
  &&  “ (point_permutation pts_l pts_out ) ”
  &&  “ (point_same_outside_range pts_l pts_out low high ) ”
  &&  “ (point_xy_partitioned_at pts_out low high retval ) ”
  &&  (PointArray.full pts n pts_out )))
  F.
End partition_xy_points.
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
Module cmp_xy.
Definition default : naive_C_Rules.Spec ([i32; i32; i32; i32], i32)%ctype :=
  fun F =>
HoareFun ([i32; i32; i32; i32], i32)%ctype
  (fun '((_ as a_x), ((_ as a_y), ((_ as b_x), (_ as b_y)))) =>
  (TT && emp ))
  (fun '((_ as a_x), ((_ as a_y), ((_ as b_x), (_ as b_y)))) retval =>
  (“ (retval = (point_cmp_leftdown ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y))))) ”
  &&  emp))
  F.
End cmp_xy.
End Specs.

Module FnPtrSpec.
Module andrew_monotone_chain.
Definition default : Assertion :=
  func_ptr_spec ( &( "andrew_monotone_chain" ) ) Specs.andrew_monotone_chain.default.
End andrew_monotone_chain.
Module andrew_build_from_sorted.
Definition low_level_spec : Assertion :=
  func_ptr_spec ( &( "andrew_build_from_sorted" ) ) Specs.andrew_build_from_sorted.low_level_spec.
Definition high_level_spec : Assertion :=
  func_ptr_spec ( &( "andrew_build_from_sorted" ) ) Specs.andrew_build_from_sorted.high_level_spec.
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
Module cross_prod.
Definition default : Assertion :=
  func_ptr_spec ( &( "cross_prod" ) ) Specs.cross_prod.default.
End cross_prod.
Module cmp_xy.
Definition default : Assertion :=
  func_ptr_spec ( &( "cmp_xy" ) ) Specs.cmp_xy.default.
End cmp_xy.
End FnPtrSpec.

(*----- Function cmp_xy -----*)

Definition cmp_xy_safety_wit_1 :=
forall (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_x < b_x)),
  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (1 <> (INT_MIN)) ”
.

Definition cmp_xy_safety_wit_2 :=
forall (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_x < b_x)),
  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cmp_xy_safety_wit_3 :=
forall (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_x > b_x)) (PreH2 : (a_x >= b_x)),
  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cmp_xy_safety_wit_4 :=
forall (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_y < b_y)) (PreH2 : (a_x <= b_x)) (PreH3 : (a_x >= b_x)),
  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (1 <> (INT_MIN)) ”
.

Definition cmp_xy_safety_wit_5 :=
forall (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_y < b_y)) (PreH2 : (a_x <= b_x)) (PreH3 : (a_x >= b_x)),
  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cmp_xy_safety_wit_6 :=
forall (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_y > b_y)) (PreH2 : (a_y >= b_y)) (PreH3 : (a_x <= b_x)) (PreH4 : (a_x >= b_x)),
  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cmp_xy_safety_wit_7 :=
forall (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_y <= b_y)) (PreH2 : (a_y >= b_y)) (PreH3 : (a_x <= b_x)) (PreH4 : (a_x >= b_x)),
  ((( &( "a_x" ) )) # Int  |-> a_x)
  **  ((( &( "a_y" ) )) # Int  |-> a_y)
  **  ((( &( "b_x" ) )) # Int  |-> b_x)
  **  ((( &( "b_y" ) )) # Int  |-> b_y)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition cmp_xy_entail_wit_1 :=
  TT && emp 
|--
  TT && emp 
.

Definition cmp_xy_return_wit_1 :=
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

Definition cmp_xy_return_wit_1_split_goal_1 :=
forall (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_y <= b_y)) (PreH2 : (a_y >= b_y)) (PreH3 : (a_x <= b_x)) (PreH4 : (a_x >= b_x)),
  (0 = (point_cmp_leftdown ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y)))))
.

Definition cmp_xy_return_wit_2 :=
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

Definition cmp_xy_return_wit_2_split_goal_1 :=
forall (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_y > b_y)) (PreH2 : (a_y >= b_y)) (PreH3 : (a_x <= b_x)) (PreH4 : (a_x >= b_x)),
  (1 = (point_cmp_leftdown ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y)))))
.

Definition cmp_xy_return_wit_3 :=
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

Definition cmp_xy_return_wit_3_split_goal_1 :=
forall (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_y < b_y)) (PreH2 : (a_x <= b_x)) (PreH3 : (a_x >= b_x)),
  ((-1) = (point_cmp_leftdown ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y)))))
.

Definition cmp_xy_return_wit_4 :=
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

Definition cmp_xy_return_wit_4_split_goal_1 :=
forall (a_x: Z) (a_y: Z) (b_x: Z) (b_y: Z)  (PreH1 : (a_x > b_x)) (PreH2 : (a_x >= b_x)),
  (1 = (point_cmp_leftdown ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y)))))
.

Definition cmp_xy_return_wit_5 :=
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

Definition cmp_xy_return_wit_5_split_goal_1 :=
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

(*----- Function partition_xy_points -----*)

Definition partition_xy_points_safety_wit_1 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (low: Z) (high: Z)  `(Inhabited Point) (PreH1 : (0 <= low)) (PreH2 : (low <= high)) (PreH3 : (high < n)) (PreH4 : (0 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (((@Zlength Point) (pts_l)) = n)) (PreH7 : (points_in_bound pts_l )),
  ((( &( "i" ) )) # Int  |->_)
  **  (PointArray.full pts n pts_l )
  **  ((( &( "pivot_y" ) )) # Int  |-> (point_y ((Znth high pts_l inhabitant))))
  **  ((( &( "pivot_x" ) )) # Int  |-> (point_x ((Znth high pts_l inhabitant))))
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
|--
  “ ((low - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (low - 1 )) ”
.

Definition partition_xy_points_safety_wit_2 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (low: Z) (high: Z)  `(Inhabited Point) (PreH1 : (0 <= low)) (PreH2 : (low <= high)) (PreH3 : (high < n)) (PreH4 : (0 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (((@Zlength Point) (pts_l)) = n)) (PreH7 : (points_in_bound pts_l )),
  ((( &( "i" ) )) # Int  |->_)
  **  (PointArray.full pts n pts_l )
  **  ((( &( "pivot_y" ) )) # Int  |-> (point_y ((Znth high pts_l inhabitant))))
  **  ((( &( "pivot_x" ) )) # Int  |-> (point_x ((Znth high pts_l inhabitant))))
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition partition_xy_points_safety_wit_3 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (low: Z) (high: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z) (retval: Z)  `(Inhabited Point) (PreH1 : (retval = (point_cmp_leftdown ((point_mk ((point_x ((Znth j pts_cur inhabitant)))) ((point_y ((Znth j pts_cur inhabitant)))))) ((point_mk (pivot_x) (pivot_y)))))) (PreH2 : (j < high)) (PreH3 : (((@Zlength Point) (pts_cur)) = n)) (PreH4 : (0 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (0 <= low)) (PreH7 : (low <= high)) (PreH8 : (high < n)) (PreH9 : ((low - 1 ) <= i)) (PreH10 : (i < j)) (PreH11 : (j <= high)) (PreH12 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH13 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH14 : (points_in_bound pts_cur )) (PreH15 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH16 : (point_xy_partition_scan_inv pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
  ((( &( "c" ) )) # Int  |-> retval)
  **  (PointArray.full pts n pts_cur )
  **  ((( &( "ay" ) )) # Int  |-> (point_y ((Znth j pts_cur inhabitant))))
  **  ((( &( "ax" ) )) # Int  |-> (point_x ((Znth j pts_cur inhabitant))))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "pivot_x" ) )) # Int  |-> pivot_x)
  **  ((( &( "pivot_y" ) )) # Int  |-> pivot_y)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition partition_xy_points_safety_wit_4 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (low: Z) (high: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z) (retval: Z)  `(Inhabited Point) (PreH1 : (retval <= 0)) (PreH2 : (retval = (point_cmp_leftdown ((point_mk ((point_x ((Znth j pts_cur inhabitant)))) ((point_y ((Znth j pts_cur inhabitant)))))) ((point_mk (pivot_x) (pivot_y)))))) (PreH3 : (j < high)) (PreH4 : (((@Zlength Point) (pts_cur)) = n)) (PreH5 : (0 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (0 <= low)) (PreH8 : (low <= high)) (PreH9 : (high < n)) (PreH10 : ((low - 1 ) <= i)) (PreH11 : (i < j)) (PreH12 : (j <= high)) (PreH13 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH14 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH15 : (points_in_bound pts_cur )) (PreH16 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH17 : (point_xy_partition_scan_inv pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
  ((( &( "c" ) )) # Int  |-> retval)
  **  (PointArray.full pts n pts_cur )
  **  ((( &( "ay" ) )) # Int  |-> (point_y ((Znth j pts_cur inhabitant))))
  **  ((( &( "ax" ) )) # Int  |-> (point_x ((Znth j pts_cur inhabitant))))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "pivot_x" ) )) # Int  |-> pivot_x)
  **  ((( &( "pivot_y" ) )) # Int  |-> pivot_y)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition partition_xy_points_safety_wit_5 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (low: Z) (high: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z) (retval: Z)  `(Inhabited Point) (PreH1 : (retval <= 0)) (PreH2 : (retval = (point_cmp_leftdown ((point_mk ((point_x ((Znth j pts_cur inhabitant)))) ((point_y ((Znth j pts_cur inhabitant)))))) ((point_mk (pivot_x) (pivot_y)))))) (PreH3 : (j < high)) (PreH4 : (((@Zlength Point) (pts_cur)) = n)) (PreH5 : (0 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (0 <= low)) (PreH8 : (low <= high)) (PreH9 : (high < n)) (PreH10 : ((low - 1 ) <= i)) (PreH11 : (i < j)) (PreH12 : (j <= high)) (PreH13 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH14 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH15 : (points_in_bound pts_cur )) (PreH16 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH17 : (point_xy_partition_scan_inv pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
  ((( &( "c" ) )) # Int  |-> retval)
  **  (PointArray.full pts n pts_cur )
  **  ((( &( "ay" ) )) # Int  |-> (point_y ((Znth j pts_cur inhabitant))))
  **  ((( &( "ax" ) )) # Int  |-> (point_x ((Znth j pts_cur inhabitant))))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "pivot_x" ) )) # Int  |-> pivot_x)
  **  ((( &( "pivot_y" ) )) # Int  |-> pivot_y)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition partition_xy_points_safety_wit_6 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (low: Z) (high: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z) (retval: Z)  `(Inhabited Point) (PreH1 : (((@Zlength Point) (pts_cur)) = n)) (PreH2 : ((i + 1 ) <> j)) (PreH3 : (retval <= 0)) (PreH4 : (retval = (point_cmp_leftdown ((point_mk ((point_x ((Znth j pts_cur inhabitant)))) ((point_y ((Znth j pts_cur inhabitant)))))) ((point_mk (pivot_x) (pivot_y)))))) (PreH5 : (j < high)) (PreH6 : (((@Zlength Point) (pts_cur)) = n)) (PreH7 : (0 <= n)) (PreH8 : (n <= 50000)) (PreH9 : (0 <= low)) (PreH10 : (low <= high)) (PreH11 : (high < n)) (PreH12 : ((low - 1 ) <= i)) (PreH13 : (i < j)) (PreH14 : (j <= high)) (PreH15 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH16 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH17 : (points_in_bound pts_cur )) (PreH18 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH19 : (point_xy_partition_scan_inv pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
  (PointArray.full pts n (point_swap (pts_cur) ((i + 1 )) (j)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "i" ) )) # Int  |-> (i + 1 ))
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "pivot_x" ) )) # Int  |-> pivot_x)
  **  ((( &( "pivot_y" ) )) # Int  |-> pivot_y)
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition partition_xy_points_safety_wit_7 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (low: Z) (high: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z) (retval: Z)  `(Inhabited Point) (PreH1 : (((@Zlength Point) (pts_cur)) = n)) (PreH2 : ((i + 1 ) <> j)) (PreH3 : (retval <= 0)) (PreH4 : (retval = (point_cmp_leftdown ((point_mk ((point_x ((Znth j pts_cur inhabitant)))) ((point_y ((Znth j pts_cur inhabitant)))))) ((point_mk (pivot_x) (pivot_y)))))) (PreH5 : (j < high)) (PreH6 : (((@Zlength Point) (pts_cur)) = n)) (PreH7 : (0 <= n)) (PreH8 : (n <= 50000)) (PreH9 : (0 <= low)) (PreH10 : (low <= high)) (PreH11 : (high < n)) (PreH12 : ((low - 1 ) <= i)) (PreH13 : (i < j)) (PreH14 : (j <= high)) (PreH15 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH16 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH17 : (points_in_bound pts_cur )) (PreH18 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH19 : (point_xy_partition_scan_inv pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
  (PointArray.full pts n (point_swap (pts_cur) ((i + 1 )) (j)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "i" ) )) # Int  |-> (i + 1 ))
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "pivot_x" ) )) # Int  |-> pivot_x)
  **  ((( &( "pivot_y" ) )) # Int  |-> pivot_y)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition partition_xy_points_safety_wit_8 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (low: Z) (high: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z) (retval: Z)  `(Inhabited Point) (PreH1 : ((i + 1 ) = j)) (PreH2 : (retval <= 0)) (PreH3 : (retval = (point_cmp_leftdown ((point_mk ((point_x ((Znth j pts_cur inhabitant)))) ((point_y ((Znth j pts_cur inhabitant)))))) ((point_mk (pivot_x) (pivot_y)))))) (PreH4 : (j < high)) (PreH5 : (((@Zlength Point) (pts_cur)) = n)) (PreH6 : (0 <= n)) (PreH7 : (n <= 50000)) (PreH8 : (0 <= low)) (PreH9 : (low <= high)) (PreH10 : (high < n)) (PreH11 : ((low - 1 ) <= i)) (PreH12 : (i < j)) (PreH13 : (j <= high)) (PreH14 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH15 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH16 : (points_in_bound pts_cur )) (PreH17 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH18 : (point_xy_partition_scan_inv pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
  (PointArray.full pts n pts_cur )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "i" ) )) # Int  |-> (i + 1 ))
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "pivot_x" ) )) # Int  |-> pivot_x)
  **  ((( &( "pivot_y" ) )) # Int  |-> pivot_y)
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition partition_xy_points_safety_wit_9 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (low: Z) (high: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z) (retval: Z)  `(Inhabited Point) (PreH1 : ((i + 1 ) = j)) (PreH2 : (retval <= 0)) (PreH3 : (retval = (point_cmp_leftdown ((point_mk ((point_x ((Znth j pts_cur inhabitant)))) ((point_y ((Znth j pts_cur inhabitant)))))) ((point_mk (pivot_x) (pivot_y)))))) (PreH4 : (j < high)) (PreH5 : (((@Zlength Point) (pts_cur)) = n)) (PreH6 : (0 <= n)) (PreH7 : (n <= 50000)) (PreH8 : (0 <= low)) (PreH9 : (low <= high)) (PreH10 : (high < n)) (PreH11 : ((low - 1 ) <= i)) (PreH12 : (i < j)) (PreH13 : (j <= high)) (PreH14 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH15 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH16 : (points_in_bound pts_cur )) (PreH17 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH18 : (point_xy_partition_scan_inv pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
  (PointArray.full pts n pts_cur )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "i" ) )) # Int  |-> (i + 1 ))
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "pivot_x" ) )) # Int  |-> pivot_x)
  **  ((( &( "pivot_y" ) )) # Int  |-> pivot_y)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition partition_xy_points_safety_wit_10 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (low: Z) (high: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z) (retval: Z)  `(Inhabited Point) (PreH1 : (retval > 0)) (PreH2 : (retval = (point_cmp_leftdown ((point_mk ((point_x ((Znth j pts_cur inhabitant)))) ((point_y ((Znth j pts_cur inhabitant)))))) ((point_mk (pivot_x) (pivot_y)))))) (PreH3 : (j < high)) (PreH4 : (((@Zlength Point) (pts_cur)) = n)) (PreH5 : (0 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (0 <= low)) (PreH8 : (low <= high)) (PreH9 : (high < n)) (PreH10 : ((low - 1 ) <= i)) (PreH11 : (i < j)) (PreH12 : (j <= high)) (PreH13 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH14 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH15 : (points_in_bound pts_cur )) (PreH16 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH17 : (point_xy_partition_scan_inv pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
  (PointArray.full pts n pts_cur )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "pivot_x" ) )) # Int  |-> pivot_x)
  **  ((( &( "pivot_y" ) )) # Int  |-> pivot_y)
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition partition_xy_points_safety_wit_11 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (low: Z) (high: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z) (retval: Z)  `(Inhabited Point) (PreH1 : (retval > 0)) (PreH2 : (retval = (point_cmp_leftdown ((point_mk ((point_x ((Znth j pts_cur inhabitant)))) ((point_y ((Znth j pts_cur inhabitant)))))) ((point_mk (pivot_x) (pivot_y)))))) (PreH3 : (j < high)) (PreH4 : (((@Zlength Point) (pts_cur)) = n)) (PreH5 : (0 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (0 <= low)) (PreH8 : (low <= high)) (PreH9 : (high < n)) (PreH10 : ((low - 1 ) <= i)) (PreH11 : (i < j)) (PreH12 : (j <= high)) (PreH13 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH14 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH15 : (points_in_bound pts_cur )) (PreH16 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH17 : (point_xy_partition_scan_inv pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
  (PointArray.full pts n pts_cur )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "pivot_x" ) )) # Int  |-> pivot_x)
  **  ((( &( "pivot_y" ) )) # Int  |-> pivot_y)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition partition_xy_points_safety_wit_12 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (low: Z) (high: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z)  `(Inhabited Point) (PreH1 : (j >= high)) (PreH2 : (((@Zlength Point) (pts_cur)) = n)) (PreH3 : (0 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (0 <= low)) (PreH6 : (low <= high)) (PreH7 : (high < n)) (PreH8 : ((low - 1 ) <= i)) (PreH9 : (i < j)) (PreH10 : (j <= high)) (PreH11 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH12 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH13 : (points_in_bound pts_cur )) (PreH14 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH15 : (point_xy_partition_scan_inv pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "pivot_x" ) )) # Int  |-> pivot_x)
  **  ((( &( "pivot_y" ) )) # Int  |-> pivot_y)
  **  (PointArray.full pts n pts_cur )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition partition_xy_points_safety_wit_13 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (low: Z) (high: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z)  `(Inhabited Point) (PreH1 : (j >= high)) (PreH2 : (((@Zlength Point) (pts_cur)) = n)) (PreH3 : (0 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (0 <= low)) (PreH6 : (low <= high)) (PreH7 : (high < n)) (PreH8 : ((low - 1 ) <= i)) (PreH9 : (i < j)) (PreH10 : (j <= high)) (PreH11 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH12 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH13 : (points_in_bound pts_cur )) (PreH14 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH15 : (point_xy_partition_scan_inv pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "pivot_x" ) )) # Int  |-> pivot_x)
  **  ((( &( "pivot_y" ) )) # Int  |-> pivot_y)
  **  (PointArray.full pts n pts_cur )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition partition_xy_points_entail_wit_1 :=
(
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (low: Z) (high: Z)  `(Inhabited Point) (PreH1 : (0 <= low)) (PreH2 : (low <= high)) (PreH3 : (high < n)) (PreH4 : (0 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (((@Zlength Point) (pts_l)) = n)) (PreH7 : (points_in_bound pts_l )),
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
  &&  “ (point_in_bound (point_mk ((point_x ((Znth high pts_l inhabitant)))) ((point_y ((Znth high pts_l inhabitant))))) ) ”
  &&  “ (point_xy_partition_scan_inv pts_l pts_cur low high (point_mk ((point_x ((Znth high pts_l inhabitant)))) ((point_y ((Znth high pts_l inhabitant))))) (low - 1 ) low ) ”
  &&  (PointArray.full pts n pts_cur )
) \/
(
forall (pts_l: (@list Point)) (n: Z) (low: Z) (high: Z)  `(Inhabited Point) (PreH1 : (0 <= low)) (PreH2 : (low <= high)) (PreH3 : (high < n)) (PreH4 : (0 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (((@Zlength Point) (pts_l)) = n)) (PreH7 : (points_in_bound pts_l )),
  TT && emp 
|--
  “ (point_xy_partition_scan_inv pts_l pts_l low high (point_mk ((point_x ((Znth high pts_l inhabitant)))) ((point_y ((Znth high pts_l inhabitant))))) (low - 1 ) low ) ”
  &&  “ (point_in_bound (point_mk ((point_x ((Znth high pts_l inhabitant)))) ((point_y ((Znth high pts_l inhabitant))))) ) ”
  &&  “ (((Znth high pts_l inhabitant).(y) ) = (point_y ((Znth high pts_l inhabitant)))) ”
  &&  “ (((Znth high pts_l inhabitant).(x) ) = (point_x ((Znth high pts_l inhabitant)))) ”
  &&  emp
).

Definition partition_xy_points_entail_wit_1_split_goal_1 :=
forall (pts_l: (@list Point)) (n: Z) (low: Z) (high: Z)  `(Inhabited Point) (PreH1 : (0 <= low)) (PreH2 : (low <= high)) (PreH3 : (high < n)) (PreH4 : (0 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (((@Zlength Point) (pts_l)) = n)) (PreH7 : (points_in_bound pts_l )),
  (point_xy_partition_scan_inv pts_l pts_l low high (point_mk ((point_x ((Znth high pts_l inhabitant)))) ((point_y ((Znth high pts_l inhabitant))))) (low - 1 ) low )
.

Definition partition_xy_points_entail_wit_1_split_goal_2 :=
forall (pts_l: (@list Point)) (n: Z) (low: Z) (high: Z)  `(Inhabited Point) (PreH1 : (0 <= low)) (PreH2 : (low <= high)) (PreH3 : (high < n)) (PreH4 : (0 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (((@Zlength Point) (pts_l)) = n)) (PreH7 : (points_in_bound pts_l )),
  (point_in_bound (point_mk ((point_x ((Znth high pts_l inhabitant)))) ((point_y ((Znth high pts_l inhabitant))))) )
.

Definition partition_xy_points_entail_wit_1_split_goal_3 :=
forall (pts_l: (@list Point)) (n: Z) (low: Z) (high: Z)  `(Inhabited Point) (PreH1 : (0 <= low)) (PreH2 : (low <= high)) (PreH3 : (high < n)) (PreH4 : (0 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (((@Zlength Point) (pts_l)) = n)) (PreH7 : (points_in_bound pts_l )),
  (((Znth high pts_l inhabitant).(y) ) = (point_y ((Znth high pts_l inhabitant))))
.

Definition partition_xy_points_entail_wit_1_split_goal_4 :=
forall (pts_l: (@list Point)) (n: Z) (low: Z) (high: Z)  `(Inhabited Point) (PreH1 : (0 <= low)) (PreH2 : (low <= high)) (PreH3 : (high < n)) (PreH4 : (0 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (((@Zlength Point) (pts_l)) = n)) (PreH7 : (points_in_bound pts_l )),
  (((Znth high pts_l inhabitant).(x) ) = (point_x ((Znth high pts_l inhabitant))))
.

Definition partition_xy_points_entail_wit_2_1 :=
(
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (low: Z) (high: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z) (retval: Z)  `(Inhabited Point) (PreH1 : (((@Zlength Point) (pts_cur)) = n)) (PreH2 : ((i + 1 ) <> j)) (PreH3 : (retval <= 0)) (PreH4 : (retval = (point_cmp_leftdown ((point_mk ((point_x ((Znth j pts_cur inhabitant)))) ((point_y ((Znth j pts_cur inhabitant)))))) ((point_mk (pivot_x) (pivot_y)))))) (PreH5 : (j < high)) (PreH6 : (((@Zlength Point) (pts_cur)) = n)) (PreH7 : (0 <= n)) (PreH8 : (n <= 50000)) (PreH9 : (0 <= low)) (PreH10 : (low <= high)) (PreH11 : (high < n)) (PreH12 : ((low - 1 ) <= i)) (PreH13 : (i < j)) (PreH14 : (j <= high)) (PreH15 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH16 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH17 : (points_in_bound pts_cur )) (PreH18 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH19 : (point_xy_partition_scan_inv pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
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
  &&  “ (point_in_bound (point_mk (pivot_x) (pivot_y)) ) ”
  &&  “ (point_xy_partition_scan_inv pts_l pts_cur_2 low high (point_mk (pivot_x) (pivot_y)) (i + 1 ) (j + 1 ) ) ”
  &&  (PointArray.full pts n pts_cur_2 )
) \/
(
forall (pts_l: (@list Point)) (n: Z) (low: Z) (high: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z) (retval: Z)  `(Inhabited Point) (PreH1 : (((@Zlength Point) (pts_cur)) = n)) (PreH2 : ((i + 1 ) <> j)) (PreH3 : (retval <= 0)) (PreH4 : (retval = (point_cmp_leftdown ((point_mk ((point_x ((Znth j pts_cur inhabitant)))) ((point_y ((Znth j pts_cur inhabitant)))))) ((point_mk (pivot_x) (pivot_y)))))) (PreH5 : (j < high)) (PreH6 : (((@Zlength Point) (pts_cur)) = n)) (PreH7 : (0 <= n)) (PreH8 : (n <= 50000)) (PreH9 : (0 <= low)) (PreH10 : (low <= high)) (PreH11 : (high < n)) (PreH12 : ((low - 1 ) <= i)) (PreH13 : (i < j)) (PreH14 : (j <= high)) (PreH15 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH16 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH17 : (points_in_bound pts_cur )) (PreH18 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH19 : (point_xy_partition_scan_inv pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
  TT && emp 
|--
  “ (point_xy_partition_scan_inv pts_l (point_swap (pts_cur) ((i + 1 )) (j)) low high (point_mk (pivot_x) (pivot_y)) (i + 1 ) (j + 1 ) ) ”
  &&  “ (points_in_bound (point_swap (pts_cur) ((i + 1 )) (j)) ) ”
  &&  “ (((Znth high (point_swap (pts_cur) ((i + 1 )) (j)) inhabitant).(y) ) = pivot_y) ”
  &&  “ (((Znth high (point_swap (pts_cur) ((i + 1 )) (j)) inhabitant).(x) ) = pivot_x) ”
  &&  “ (((@Zlength Point) ((point_swap (pts_cur) ((i + 1 )) (j)))) = n) ”
  &&  emp
).

Definition partition_xy_points_entail_wit_2_1_split_goal_1 :=
forall (pts_l: (@list Point)) (n: Z) (low: Z) (high: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z) (retval: Z)  `(Inhabited Point) (PreH1 : (((@Zlength Point) (pts_cur)) = n)) (PreH2 : ((i + 1 ) <> j)) (PreH3 : (retval <= 0)) (PreH4 : (retval = (point_cmp_leftdown ((point_mk ((point_x ((Znth j pts_cur inhabitant)))) ((point_y ((Znth j pts_cur inhabitant)))))) ((point_mk (pivot_x) (pivot_y)))))) (PreH5 : (j < high)) (PreH6 : (((@Zlength Point) (pts_cur)) = n)) (PreH7 : (0 <= n)) (PreH8 : (n <= 50000)) (PreH9 : (0 <= low)) (PreH10 : (low <= high)) (PreH11 : (high < n)) (PreH12 : ((low - 1 ) <= i)) (PreH13 : (i < j)) (PreH14 : (j <= high)) (PreH15 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH16 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH17 : (points_in_bound pts_cur )) (PreH18 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH19 : (point_xy_partition_scan_inv pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
  (point_xy_partition_scan_inv pts_l (point_swap (pts_cur) ((i + 1 )) (j)) low high (point_mk (pivot_x) (pivot_y)) (i + 1 ) (j + 1 ) )
.

Definition partition_xy_points_entail_wit_2_1_split_goal_2 :=
forall (pts_l: (@list Point)) (n: Z) (low: Z) (high: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z) (retval: Z)  `(Inhabited Point) (PreH1 : (((@Zlength Point) (pts_cur)) = n)) (PreH2 : ((i + 1 ) <> j)) (PreH3 : (retval <= 0)) (PreH4 : (retval = (point_cmp_leftdown ((point_mk ((point_x ((Znth j pts_cur inhabitant)))) ((point_y ((Znth j pts_cur inhabitant)))))) ((point_mk (pivot_x) (pivot_y)))))) (PreH5 : (j < high)) (PreH6 : (((@Zlength Point) (pts_cur)) = n)) (PreH7 : (0 <= n)) (PreH8 : (n <= 50000)) (PreH9 : (0 <= low)) (PreH10 : (low <= high)) (PreH11 : (high < n)) (PreH12 : ((low - 1 ) <= i)) (PreH13 : (i < j)) (PreH14 : (j <= high)) (PreH15 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH16 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH17 : (points_in_bound pts_cur )) (PreH18 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH19 : (point_xy_partition_scan_inv pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
  (points_in_bound (point_swap (pts_cur) ((i + 1 )) (j)) )
.

Definition partition_xy_points_entail_wit_2_1_split_goal_3 :=
forall (pts_l: (@list Point)) (n: Z) (low: Z) (high: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z) (retval: Z)  `(Inhabited Point) (PreH1 : (((@Zlength Point) (pts_cur)) = n)) (PreH2 : ((i + 1 ) <> j)) (PreH3 : (retval <= 0)) (PreH4 : (retval = (point_cmp_leftdown ((point_mk ((point_x ((Znth j pts_cur inhabitant)))) ((point_y ((Znth j pts_cur inhabitant)))))) ((point_mk (pivot_x) (pivot_y)))))) (PreH5 : (j < high)) (PreH6 : (((@Zlength Point) (pts_cur)) = n)) (PreH7 : (0 <= n)) (PreH8 : (n <= 50000)) (PreH9 : (0 <= low)) (PreH10 : (low <= high)) (PreH11 : (high < n)) (PreH12 : ((low - 1 ) <= i)) (PreH13 : (i < j)) (PreH14 : (j <= high)) (PreH15 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH16 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH17 : (points_in_bound pts_cur )) (PreH18 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH19 : (point_xy_partition_scan_inv pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
  (((Znth high (point_swap (pts_cur) ((i + 1 )) (j)) inhabitant).(y) ) = pivot_y)
.

Definition partition_xy_points_entail_wit_2_1_split_goal_4 :=
forall (pts_l: (@list Point)) (n: Z) (low: Z) (high: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z) (retval: Z)  `(Inhabited Point) (PreH1 : (((@Zlength Point) (pts_cur)) = n)) (PreH2 : ((i + 1 ) <> j)) (PreH3 : (retval <= 0)) (PreH4 : (retval = (point_cmp_leftdown ((point_mk ((point_x ((Znth j pts_cur inhabitant)))) ((point_y ((Znth j pts_cur inhabitant)))))) ((point_mk (pivot_x) (pivot_y)))))) (PreH5 : (j < high)) (PreH6 : (((@Zlength Point) (pts_cur)) = n)) (PreH7 : (0 <= n)) (PreH8 : (n <= 50000)) (PreH9 : (0 <= low)) (PreH10 : (low <= high)) (PreH11 : (high < n)) (PreH12 : ((low - 1 ) <= i)) (PreH13 : (i < j)) (PreH14 : (j <= high)) (PreH15 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH16 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH17 : (points_in_bound pts_cur )) (PreH18 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH19 : (point_xy_partition_scan_inv pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
  (((Znth high (point_swap (pts_cur) ((i + 1 )) (j)) inhabitant).(x) ) = pivot_x)
.

Definition partition_xy_points_entail_wit_2_1_split_goal_5 :=
forall (pts_l: (@list Point)) (n: Z) (low: Z) (high: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z) (retval: Z)  `(Inhabited Point) (PreH1 : (((@Zlength Point) (pts_cur)) = n)) (PreH2 : ((i + 1 ) <> j)) (PreH3 : (retval <= 0)) (PreH4 : (retval = (point_cmp_leftdown ((point_mk ((point_x ((Znth j pts_cur inhabitant)))) ((point_y ((Znth j pts_cur inhabitant)))))) ((point_mk (pivot_x) (pivot_y)))))) (PreH5 : (j < high)) (PreH6 : (((@Zlength Point) (pts_cur)) = n)) (PreH7 : (0 <= n)) (PreH8 : (n <= 50000)) (PreH9 : (0 <= low)) (PreH10 : (low <= high)) (PreH11 : (high < n)) (PreH12 : ((low - 1 ) <= i)) (PreH13 : (i < j)) (PreH14 : (j <= high)) (PreH15 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH16 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH17 : (points_in_bound pts_cur )) (PreH18 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH19 : (point_xy_partition_scan_inv pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
  (((@Zlength Point) ((point_swap (pts_cur) ((i + 1 )) (j)))) = n)
.

Definition partition_xy_points_entail_wit_2_2 :=
(
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (low: Z) (high: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z) (retval: Z)  `(Inhabited Point) (PreH1 : ((i + 1 ) = j)) (PreH2 : (retval <= 0)) (PreH3 : (retval = (point_cmp_leftdown ((point_mk ((point_x ((Znth j pts_cur inhabitant)))) ((point_y ((Znth j pts_cur inhabitant)))))) ((point_mk (pivot_x) (pivot_y)))))) (PreH4 : (j < high)) (PreH5 : (((@Zlength Point) (pts_cur)) = n)) (PreH6 : (0 <= n)) (PreH7 : (n <= 50000)) (PreH8 : (0 <= low)) (PreH9 : (low <= high)) (PreH10 : (high < n)) (PreH11 : ((low - 1 ) <= i)) (PreH12 : (i < j)) (PreH13 : (j <= high)) (PreH14 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH15 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH16 : (points_in_bound pts_cur )) (PreH17 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH18 : (point_xy_partition_scan_inv pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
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
  &&  “ (point_in_bound (point_mk (pivot_x) (pivot_y)) ) ”
  &&  “ (point_xy_partition_scan_inv pts_l pts_cur_2 low high (point_mk (pivot_x) (pivot_y)) (i + 1 ) (j + 1 ) ) ”
  &&  (PointArray.full pts n pts_cur_2 )
) \/
(
forall (pts_l: (@list Point)) (n: Z) (low: Z) (high: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z) (retval: Z)  `(Inhabited Point) (PreH1 : ((i + 1 ) = j)) (PreH2 : (retval <= 0)) (PreH3 : (retval = (point_cmp_leftdown ((point_mk ((point_x ((Znth j pts_cur inhabitant)))) ((point_y ((Znth j pts_cur inhabitant)))))) ((point_mk (pivot_x) (pivot_y)))))) (PreH4 : (j < high)) (PreH5 : (((@Zlength Point) (pts_cur)) = n)) (PreH6 : (0 <= n)) (PreH7 : (n <= 50000)) (PreH8 : (0 <= low)) (PreH9 : (low <= high)) (PreH10 : (high < n)) (PreH11 : ((low - 1 ) <= i)) (PreH12 : (i < j)) (PreH13 : (j <= high)) (PreH14 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH15 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH16 : (points_in_bound pts_cur )) (PreH17 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH18 : (point_xy_partition_scan_inv pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
  TT && emp 
|--
  “ (point_xy_partition_scan_inv pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) (i + 1 ) ((i + 1 ) + 1 ) ) ”
  &&  emp
).

Definition partition_xy_points_entail_wit_2_2_split_goal_1 :=
forall (pts_l: (@list Point)) (n: Z) (low: Z) (high: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z) (retval: Z)  `(Inhabited Point) (PreH1 : ((i + 1 ) = j)) (PreH2 : (retval <= 0)) (PreH3 : (retval = (point_cmp_leftdown ((point_mk ((point_x ((Znth j pts_cur inhabitant)))) ((point_y ((Znth j pts_cur inhabitant)))))) ((point_mk (pivot_x) (pivot_y)))))) (PreH4 : (j < high)) (PreH5 : (((@Zlength Point) (pts_cur)) = n)) (PreH6 : (0 <= n)) (PreH7 : (n <= 50000)) (PreH8 : (0 <= low)) (PreH9 : (low <= high)) (PreH10 : (high < n)) (PreH11 : ((low - 1 ) <= i)) (PreH12 : (i < j)) (PreH13 : (j <= high)) (PreH14 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH15 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH16 : (points_in_bound pts_cur )) (PreH17 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH18 : (point_xy_partition_scan_inv pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
  (point_xy_partition_scan_inv pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) (i + 1 ) ((i + 1 ) + 1 ) )
.

Definition partition_xy_points_entail_wit_2_3 :=
(
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (low: Z) (high: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z) (retval: Z)  `(Inhabited Point) (PreH1 : (retval > 0)) (PreH2 : (retval = (point_cmp_leftdown ((point_mk ((point_x ((Znth j pts_cur inhabitant)))) ((point_y ((Znth j pts_cur inhabitant)))))) ((point_mk (pivot_x) (pivot_y)))))) (PreH3 : (j < high)) (PreH4 : (((@Zlength Point) (pts_cur)) = n)) (PreH5 : (0 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (0 <= low)) (PreH8 : (low <= high)) (PreH9 : (high < n)) (PreH10 : ((low - 1 ) <= i)) (PreH11 : (i < j)) (PreH12 : (j <= high)) (PreH13 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH14 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH15 : (points_in_bound pts_cur )) (PreH16 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH17 : (point_xy_partition_scan_inv pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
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
  &&  “ (point_in_bound (point_mk (pivot_x) (pivot_y)) ) ”
  &&  “ (point_xy_partition_scan_inv pts_l pts_cur_2 low high (point_mk (pivot_x) (pivot_y)) i (j + 1 ) ) ”
  &&  (PointArray.full pts n pts_cur_2 )
) \/
(
forall (pts_l: (@list Point)) (n: Z) (low: Z) (high: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z) (retval: Z)  `(Inhabited Point) (PreH1 : (retval > 0)) (PreH2 : (retval = (point_cmp_leftdown ((point_mk ((point_x ((Znth j pts_cur inhabitant)))) ((point_y ((Znth j pts_cur inhabitant)))))) ((point_mk (pivot_x) (pivot_y)))))) (PreH3 : (j < high)) (PreH4 : (((@Zlength Point) (pts_cur)) = n)) (PreH5 : (0 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (0 <= low)) (PreH8 : (low <= high)) (PreH9 : (high < n)) (PreH10 : ((low - 1 ) <= i)) (PreH11 : (i < j)) (PreH12 : (j <= high)) (PreH13 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH14 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH15 : (points_in_bound pts_cur )) (PreH16 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH17 : (point_xy_partition_scan_inv pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
  TT && emp 
|--
  “ (point_xy_partition_scan_inv pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i (j + 1 ) ) ”
  &&  emp
).

Definition partition_xy_points_entail_wit_2_3_split_goal_1 :=
forall (pts_l: (@list Point)) (n: Z) (low: Z) (high: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z) (retval: Z)  `(Inhabited Point) (PreH1 : (retval > 0)) (PreH2 : (retval = (point_cmp_leftdown ((point_mk ((point_x ((Znth j pts_cur inhabitant)))) ((point_y ((Znth j pts_cur inhabitant)))))) ((point_mk (pivot_x) (pivot_y)))))) (PreH3 : (j < high)) (PreH4 : (((@Zlength Point) (pts_cur)) = n)) (PreH5 : (0 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (0 <= low)) (PreH8 : (low <= high)) (PreH9 : (high < n)) (PreH10 : ((low - 1 ) <= i)) (PreH11 : (i < j)) (PreH12 : (j <= high)) (PreH13 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH14 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH15 : (points_in_bound pts_cur )) (PreH16 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH17 : (point_xy_partition_scan_inv pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
  (point_xy_partition_scan_inv pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i (j + 1 ) )
.

Definition partition_xy_points_return_wit_1 :=
(
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (low: Z) (high: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z)  `(Inhabited Point) (PreH1 : (((@Zlength Point) (pts_cur)) = n)) (PreH2 : ((i + 1 ) <> high)) (PreH3 : (j >= high)) (PreH4 : (((@Zlength Point) (pts_cur)) = n)) (PreH5 : (0 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (0 <= low)) (PreH8 : (low <= high)) (PreH9 : (high < n)) (PreH10 : ((low - 1 ) <= i)) (PreH11 : (i < j)) (PreH12 : (j <= high)) (PreH13 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH14 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH15 : (points_in_bound pts_cur )) (PreH16 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH17 : (point_xy_partition_scan_inv pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
  (PointArray.full pts n (point_swap (pts_cur) ((i + 1 )) (high)) )
|--
  EX (pts_out: (@list Point)) ,
  “ (low <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= high) ”
  &&  “ (((@Zlength Point) (pts_out)) = n) ”
  &&  “ (points_in_bound pts_out ) ”
  &&  “ (point_permutation pts_l pts_out ) ”
  &&  “ (point_same_outside_range pts_l pts_out low high ) ”
  &&  “ (point_xy_partitioned_at pts_out low high (i + 1 ) ) ”
  &&  (PointArray.full pts n pts_out )
) \/
(
forall (pts_l: (@list Point)) (n: Z) (low: Z) (high: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z)  `(Inhabited Point) (PreH1 : (((@Zlength Point) (pts_cur)) = n)) (PreH2 : ((i + 1 ) <> high)) (PreH3 : (j >= high)) (PreH4 : (((@Zlength Point) (pts_cur)) = n)) (PreH5 : (0 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (0 <= low)) (PreH8 : (low <= high)) (PreH9 : (high < n)) (PreH10 : ((low - 1 ) <= i)) (PreH11 : (i < j)) (PreH12 : (j <= high)) (PreH13 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH14 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH15 : (points_in_bound pts_cur )) (PreH16 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH17 : (point_xy_partition_scan_inv pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
  TT && emp 
|--
  “ (point_xy_partitioned_at (point_swap (pts_cur) ((i + 1 )) (high)) low high (i + 1 ) ) ”
  &&  “ (point_same_outside_range pts_l (point_swap (pts_cur) ((i + 1 )) (high)) low high ) ”
  &&  “ (point_permutation pts_l (point_swap (pts_cur) ((i + 1 )) (high)) ) ”
  &&  “ (points_in_bound (point_swap (pts_cur) ((i + 1 )) (high)) ) ”
  &&  “ (((@Zlength Point) ((point_swap (pts_cur) ((i + 1 )) (high)))) = n) ”
  &&  emp
).

Definition partition_xy_points_return_wit_1_split_goal_1 :=
forall (pts_l: (@list Point)) (n: Z) (low: Z) (high: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z)  `(Inhabited Point) (PreH1 : (((@Zlength Point) (pts_cur)) = n)) (PreH2 : ((i + 1 ) <> high)) (PreH3 : (j >= high)) (PreH4 : (((@Zlength Point) (pts_cur)) = n)) (PreH5 : (0 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (0 <= low)) (PreH8 : (low <= high)) (PreH9 : (high < n)) (PreH10 : ((low - 1 ) <= i)) (PreH11 : (i < j)) (PreH12 : (j <= high)) (PreH13 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH14 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH15 : (points_in_bound pts_cur )) (PreH16 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH17 : (point_xy_partition_scan_inv pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
  (point_xy_partitioned_at (point_swap (pts_cur) ((i + 1 )) (high)) low high (i + 1 ) )
.

Definition partition_xy_points_return_wit_1_split_goal_2 :=
forall (pts_l: (@list Point)) (n: Z) (low: Z) (high: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z)  `(Inhabited Point) (PreH1 : (((@Zlength Point) (pts_cur)) = n)) (PreH2 : ((i + 1 ) <> high)) (PreH3 : (j >= high)) (PreH4 : (((@Zlength Point) (pts_cur)) = n)) (PreH5 : (0 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (0 <= low)) (PreH8 : (low <= high)) (PreH9 : (high < n)) (PreH10 : ((low - 1 ) <= i)) (PreH11 : (i < j)) (PreH12 : (j <= high)) (PreH13 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH14 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH15 : (points_in_bound pts_cur )) (PreH16 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH17 : (point_xy_partition_scan_inv pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
  (point_same_outside_range pts_l (point_swap (pts_cur) ((i + 1 )) (high)) low high )
.

Definition partition_xy_points_return_wit_1_split_goal_3 :=
forall (pts_l: (@list Point)) (n: Z) (low: Z) (high: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z)  `(Inhabited Point) (PreH1 : (((@Zlength Point) (pts_cur)) = n)) (PreH2 : ((i + 1 ) <> high)) (PreH3 : (j >= high)) (PreH4 : (((@Zlength Point) (pts_cur)) = n)) (PreH5 : (0 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (0 <= low)) (PreH8 : (low <= high)) (PreH9 : (high < n)) (PreH10 : ((low - 1 ) <= i)) (PreH11 : (i < j)) (PreH12 : (j <= high)) (PreH13 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH14 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH15 : (points_in_bound pts_cur )) (PreH16 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH17 : (point_xy_partition_scan_inv pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
  (point_permutation pts_l (point_swap (pts_cur) ((i + 1 )) (high)) )
.

Definition partition_xy_points_return_wit_1_split_goal_4 :=
forall (pts_l: (@list Point)) (n: Z) (low: Z) (high: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z)  `(Inhabited Point) (PreH1 : (((@Zlength Point) (pts_cur)) = n)) (PreH2 : ((i + 1 ) <> high)) (PreH3 : (j >= high)) (PreH4 : (((@Zlength Point) (pts_cur)) = n)) (PreH5 : (0 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (0 <= low)) (PreH8 : (low <= high)) (PreH9 : (high < n)) (PreH10 : ((low - 1 ) <= i)) (PreH11 : (i < j)) (PreH12 : (j <= high)) (PreH13 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH14 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH15 : (points_in_bound pts_cur )) (PreH16 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH17 : (point_xy_partition_scan_inv pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
  (points_in_bound (point_swap (pts_cur) ((i + 1 )) (high)) )
.

Definition partition_xy_points_return_wit_1_split_goal_5 :=
forall (pts_l: (@list Point)) (n: Z) (low: Z) (high: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z)  `(Inhabited Point) (PreH1 : (((@Zlength Point) (pts_cur)) = n)) (PreH2 : ((i + 1 ) <> high)) (PreH3 : (j >= high)) (PreH4 : (((@Zlength Point) (pts_cur)) = n)) (PreH5 : (0 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (0 <= low)) (PreH8 : (low <= high)) (PreH9 : (high < n)) (PreH10 : ((low - 1 ) <= i)) (PreH11 : (i < j)) (PreH12 : (j <= high)) (PreH13 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH14 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH15 : (points_in_bound pts_cur )) (PreH16 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH17 : (point_xy_partition_scan_inv pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
  (((@Zlength Point) ((point_swap (pts_cur) ((i + 1 )) (high)))) = n)
.

Definition partition_xy_points_return_wit_2 :=
(
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (low: Z) (high: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z)  `(Inhabited Point) (PreH1 : ((i + 1 ) = high)) (PreH2 : (j >= high)) (PreH3 : (((@Zlength Point) (pts_cur)) = n)) (PreH4 : (0 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (0 <= low)) (PreH7 : (low <= high)) (PreH8 : (high < n)) (PreH9 : ((low - 1 ) <= i)) (PreH10 : (i < j)) (PreH11 : (j <= high)) (PreH12 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH13 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH14 : (points_in_bound pts_cur )) (PreH15 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH16 : (point_xy_partition_scan_inv pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
  (PointArray.full pts n pts_cur )
|--
  EX (pts_out: (@list Point)) ,
  “ (low <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= high) ”
  &&  “ (((@Zlength Point) (pts_out)) = n) ”
  &&  “ (points_in_bound pts_out ) ”
  &&  “ (point_permutation pts_l pts_out ) ”
  &&  “ (point_same_outside_range pts_l pts_out low high ) ”
  &&  “ (point_xy_partitioned_at pts_out low high (i + 1 ) ) ”
  &&  (PointArray.full pts n pts_out )
) \/
(
forall (pts_l: (@list Point)) (n: Z) (low: Z) (high: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z)  `(Inhabited Point) (PreH1 : ((i + 1 ) = high)) (PreH2 : (j >= high)) (PreH3 : (((@Zlength Point) (pts_cur)) = n)) (PreH4 : (0 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (0 <= low)) (PreH7 : (low <= high)) (PreH8 : (high < n)) (PreH9 : ((low - 1 ) <= i)) (PreH10 : (i < j)) (PreH11 : (j <= high)) (PreH12 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH13 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH14 : (points_in_bound pts_cur )) (PreH15 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH16 : (point_xy_partition_scan_inv pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
  TT && emp 
|--
  “ (point_xy_partitioned_at pts_cur low (i + 1 ) (i + 1 ) ) ”
  &&  “ (point_same_outside_range pts_l pts_cur low (i + 1 ) ) ”
  &&  “ (point_permutation pts_l pts_cur ) ”
  &&  emp
).

Definition partition_xy_points_return_wit_2_split_goal_1 :=
forall (pts_l: (@list Point)) (n: Z) (low: Z) (high: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z)  `(Inhabited Point) (PreH1 : ((i + 1 ) = high)) (PreH2 : (j >= high)) (PreH3 : (((@Zlength Point) (pts_cur)) = n)) (PreH4 : (0 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (0 <= low)) (PreH7 : (low <= high)) (PreH8 : (high < n)) (PreH9 : ((low - 1 ) <= i)) (PreH10 : (i < j)) (PreH11 : (j <= high)) (PreH12 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH13 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH14 : (points_in_bound pts_cur )) (PreH15 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH16 : (point_xy_partition_scan_inv pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
  (point_xy_partitioned_at pts_cur low (i + 1 ) (i + 1 ) )
.

Definition partition_xy_points_return_wit_2_split_goal_2 :=
forall (pts_l: (@list Point)) (n: Z) (low: Z) (high: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z)  `(Inhabited Point) (PreH1 : ((i + 1 ) = high)) (PreH2 : (j >= high)) (PreH3 : (((@Zlength Point) (pts_cur)) = n)) (PreH4 : (0 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (0 <= low)) (PreH7 : (low <= high)) (PreH8 : (high < n)) (PreH9 : ((low - 1 ) <= i)) (PreH10 : (i < j)) (PreH11 : (j <= high)) (PreH12 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH13 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH14 : (points_in_bound pts_cur )) (PreH15 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH16 : (point_xy_partition_scan_inv pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
  (point_same_outside_range pts_l pts_cur low (i + 1 ) )
.

Definition partition_xy_points_return_wit_2_split_goal_3 :=
forall (pts_l: (@list Point)) (n: Z) (low: Z) (high: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z)  `(Inhabited Point) (PreH1 : ((i + 1 ) = high)) (PreH2 : (j >= high)) (PreH3 : (((@Zlength Point) (pts_cur)) = n)) (PreH4 : (0 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (0 <= low)) (PreH7 : (low <= high)) (PreH8 : (high < n)) (PreH9 : ((low - 1 ) <= i)) (PreH10 : (i < j)) (PreH11 : (j <= high)) (PreH12 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH13 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH14 : (points_in_bound pts_cur )) (PreH15 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH16 : (point_xy_partition_scan_inv pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
  (point_permutation pts_l pts_cur )
.

Definition partition_xy_points_partial_solve_wit_1 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (low: Z) (high: Z)  `(Inhabited Point) (PreH1 : (0 <= low)) (PreH2 : (low <= high)) (PreH3 : (high < n)) (PreH4 : (0 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (((@Zlength Point) (pts_l)) = n)) (PreH7 : (points_in_bound pts_l )),
  (PointArray.full pts n pts_l )
|--
  “ (0 <= low) ”
  &&  “ (low <= high) ”
  &&  “ (high < n) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (((@Zlength Point) (pts_l)) = n) ”
  &&  “ (points_in_bound pts_l ) ”
  &&  ((&(((pts + (high * sizeof( "Point" ))))  # "Point" ->ₛ "x")) # Int  |-> (point_x ((Znth high pts_l inhabitant))))
  **  (PointArray.missing_i pts high 0 n pts_l )
  **  ((&(((pts + (high * sizeof( "Point" ))))  # "Point" ->ₛ "y")) # Int  |-> (point_y ((Znth high pts_l inhabitant))))
.

Definition partition_xy_points_partial_solve_wit_2 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (low: Z) (high: Z)  `(Inhabited Point) (PreH1 : (0 <= low)) (PreH2 : (low <= high)) (PreH3 : (high < n)) (PreH4 : (0 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (((@Zlength Point) (pts_l)) = n)) (PreH7 : (points_in_bound pts_l )),
  (PointArray.full pts n pts_l )
|--
  “ (0 <= low) ”
  &&  “ (low <= high) ”
  &&  “ (high < n) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (((@Zlength Point) (pts_l)) = n) ”
  &&  “ (points_in_bound pts_l ) ”
  &&  ((&(((pts + (high * sizeof( "Point" ))))  # "Point" ->ₛ "y")) # Int  |-> (point_y ((Znth high pts_l inhabitant))))
  **  (PointArray.missing_i pts high 0 n pts_l )
  **  ((&(((pts + (high * sizeof( "Point" ))))  # "Point" ->ₛ "x")) # Int  |-> (point_x ((Znth high pts_l inhabitant))))
.

Definition partition_xy_points_partial_solve_wit_3 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (low: Z) (high: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z)  `(Inhabited Point) (PreH1 : (j < high)) (PreH2 : (((@Zlength Point) (pts_cur)) = n)) (PreH3 : (0 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (0 <= low)) (PreH6 : (low <= high)) (PreH7 : (high < n)) (PreH8 : ((low - 1 ) <= i)) (PreH9 : (i < j)) (PreH10 : (j <= high)) (PreH11 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH12 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH13 : (points_in_bound pts_cur )) (PreH14 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH15 : (point_xy_partition_scan_inv pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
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
  &&  “ (point_in_bound (point_mk (pivot_x) (pivot_y)) ) ”
  &&  “ (point_xy_partition_scan_inv pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j ) ”
  &&  ((&(((pts + (j * sizeof( "Point" ))))  # "Point" ->ₛ "x")) # Int  |-> (point_x ((Znth j pts_cur inhabitant))))
  **  (PointArray.missing_i pts j 0 n pts_cur )
  **  ((&(((pts + (j * sizeof( "Point" ))))  # "Point" ->ₛ "y")) # Int  |-> (point_y ((Znth j pts_cur inhabitant))))
.

Definition partition_xy_points_partial_solve_wit_4 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (low: Z) (high: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z)  `(Inhabited Point) (PreH1 : (j < high)) (PreH2 : (((@Zlength Point) (pts_cur)) = n)) (PreH3 : (0 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (0 <= low)) (PreH6 : (low <= high)) (PreH7 : (high < n)) (PreH8 : ((low - 1 ) <= i)) (PreH9 : (i < j)) (PreH10 : (j <= high)) (PreH11 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH12 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH13 : (points_in_bound pts_cur )) (PreH14 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH15 : (point_xy_partition_scan_inv pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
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
  &&  “ (point_in_bound (point_mk (pivot_x) (pivot_y)) ) ”
  &&  “ (point_xy_partition_scan_inv pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j ) ”
  &&  ((&(((pts + (j * sizeof( "Point" ))))  # "Point" ->ₛ "y")) # Int  |-> (point_y ((Znth j pts_cur inhabitant))))
  **  (PointArray.missing_i pts j 0 n pts_cur )
  **  ((&(((pts + (j * sizeof( "Point" ))))  # "Point" ->ₛ "x")) # Int  |-> (point_x ((Znth j pts_cur inhabitant))))
.

Definition partition_xy_points_partial_solve_wit_5 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (low: Z) (high: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z)  `(Inhabited Point) (PreH1 : (j < high)) (PreH2 : (((@Zlength Point) (pts_cur)) = n)) (PreH3 : (0 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (0 <= low)) (PreH6 : (low <= high)) (PreH7 : (high < n)) (PreH8 : ((low - 1 ) <= i)) (PreH9 : (i < j)) (PreH10 : (j <= high)) (PreH11 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH12 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH13 : (points_in_bound pts_cur )) (PreH14 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH15 : (point_xy_partition_scan_inv pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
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
  &&  “ (point_in_bound (point_mk (pivot_x) (pivot_y)) ) ”
  &&  “ (point_xy_partition_scan_inv pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j ) ”
  &&  (PointArray.full pts n pts_cur )
.

Definition partition_xy_points_partial_solve_wit_6 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (low: Z) (high: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z) (retval: Z)  `(Inhabited Point) (PreH1 : ((i + 1 ) <> j)) (PreH2 : (retval <= 0)) (PreH3 : (retval = (point_cmp_leftdown ((point_mk ((point_x ((Znth j pts_cur inhabitant)))) ((point_y ((Znth j pts_cur inhabitant)))))) ((point_mk (pivot_x) (pivot_y)))))) (PreH4 : (j < high)) (PreH5 : (((@Zlength Point) (pts_cur)) = n)) (PreH6 : (0 <= n)) (PreH7 : (n <= 50000)) (PreH8 : (0 <= low)) (PreH9 : (low <= high)) (PreH10 : (high < n)) (PreH11 : ((low - 1 ) <= i)) (PreH12 : (i < j)) (PreH13 : (j <= high)) (PreH14 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH15 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH16 : (points_in_bound pts_cur )) (PreH17 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH18 : (point_xy_partition_scan_inv pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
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
  &&  “ (retval = (point_cmp_leftdown ((point_mk ((point_x ((Znth j pts_cur inhabitant)))) ((point_y ((Znth j pts_cur inhabitant)))))) ((point_mk (pivot_x) (pivot_y))))) ”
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
  &&  “ (point_in_bound (point_mk (pivot_x) (pivot_y)) ) ”
  &&  “ (point_xy_partition_scan_inv pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j ) ”
  &&  (PointArray.full pts n pts_cur )
.

Definition partition_xy_points_partial_solve_wit_7 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (low: Z) (high: Z) (pts_cur: (@list Point)) (i: Z) (j: Z) (pivot_x: Z) (pivot_y: Z)  `(Inhabited Point) (PreH1 : ((i + 1 ) <> high)) (PreH2 : (j >= high)) (PreH3 : (((@Zlength Point) (pts_cur)) = n)) (PreH4 : (0 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (0 <= low)) (PreH7 : (low <= high)) (PreH8 : (high < n)) (PreH9 : ((low - 1 ) <= i)) (PreH10 : (i < j)) (PreH11 : (j <= high)) (PreH12 : (((Znth high pts_cur inhabitant).(x) ) = pivot_x)) (PreH13 : (((Znth high pts_cur inhabitant).(y) ) = pivot_y)) (PreH14 : (points_in_bound pts_cur )) (PreH15 : (point_in_bound (point_mk (pivot_x) (pivot_y)) )) (PreH16 : (point_xy_partition_scan_inv pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j )),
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
  &&  “ (point_in_bound (point_mk (pivot_x) (pivot_y)) ) ”
  &&  “ (point_xy_partition_scan_inv pts_l pts_cur low high (point_mk (pivot_x) (pivot_y)) i j ) ”
  &&  (PointArray.full pts n pts_cur )
.

(*----- Function quicksort_xy_points -----*)

Definition quicksort_xy_points_safety_wit_1 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (left: Z) (right: Z) (retval: Z) (pts_out: (@list Point))  (PreH1 : (retval > left)) (PreH2 : (left <= retval)) (PreH3 : (retval <= right)) (PreH4 : (((@Zlength Point) (pts_out)) = n)) (PreH5 : (points_in_bound pts_out )) (PreH6 : (point_permutation pts_l pts_out )) (PreH7 : (point_same_outside_range pts_l pts_out left right )) (PreH8 : (point_xy_partitioned_at pts_out left right retval )) (PreH9 : (left < right)) (PreH10 : (0 <= n)) (PreH11 : (n <= 50000)) (PreH12 : (0 <= left)) (PreH13 : ((-1) <= right)) (PreH14 : (right < n)) (PreH15 : (((@Zlength Point) (pts_l)) = n)) (PreH16 : (points_in_bound pts_l )),
  (PointArray.full pts n pts_out )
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
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (left: Z) (right: Z) (retval: Z) (pts_out: (@list Point))  (PreH1 : (retval > left)) (PreH2 : (left <= retval)) (PreH3 : (retval <= right)) (PreH4 : (((@Zlength Point) (pts_out)) = n)) (PreH5 : (points_in_bound pts_out )) (PreH6 : (point_permutation pts_l pts_out )) (PreH7 : (point_same_outside_range pts_l pts_out left right )) (PreH8 : (point_xy_partitioned_at pts_out left right retval )) (PreH9 : (left < right)) (PreH10 : (0 <= n)) (PreH11 : (n <= 50000)) (PreH12 : (0 <= left)) (PreH13 : ((-1) <= right)) (PreH14 : (right < n)) (PreH15 : (((@Zlength Point) (pts_l)) = n)) (PreH16 : (points_in_bound pts_l )),
  (PointArray.full pts n pts_out )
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
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (left: Z) (right: Z) (retval: Z) (pts_out: (@list Point))  (PreH1 : (retval >= right)) (PreH2 : (retval <= left)) (PreH3 : (left <= retval)) (PreH4 : (retval <= right)) (PreH5 : (((@Zlength Point) (pts_out)) = n)) (PreH6 : (points_in_bound pts_out )) (PreH7 : (point_permutation pts_l pts_out )) (PreH8 : (point_same_outside_range pts_l pts_out left right )) (PreH9 : (point_xy_partitioned_at pts_out left right retval )) (PreH10 : (left < right)) (PreH11 : (0 <= n)) (PreH12 : (n <= 50000)) (PreH13 : (0 <= left)) (PreH14 : ((-1) <= right)) (PreH15 : (right < n)) (PreH16 : (((@Zlength Point) (pts_l)) = n)) (PreH17 : (points_in_bound pts_l )),
  (PointArray.full pts n pts_out )
  **  ((( &( "p" ) )) # Int  |-> retval)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
|--
  “ False ”
.

Definition quicksort_xy_points_safety_wit_4 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (left: Z) (right: Z) (retval: Z) (pts_out: (@list Point)) (pts_out_2: (@list Point))  (PreH1 : (retval < right)) (PreH2 : (((@Zlength Point) (pts_out_2)) = n)) (PreH3 : (points_in_bound pts_out_2 )) (PreH4 : (point_permutation pts_out pts_out_2 )) (PreH5 : (point_same_outside_range pts_out pts_out_2 left (retval - 1 ) )) (PreH6 : (point_xy_sorted_range pts_out_2 left (retval - 1 ) )) (PreH7 : (retval > left)) (PreH8 : (left <= retval)) (PreH9 : (retval <= right)) (PreH10 : (((@Zlength Point) (pts_out)) = n)) (PreH11 : (points_in_bound pts_out )) (PreH12 : (point_permutation pts_l pts_out )) (PreH13 : (point_same_outside_range pts_l pts_out left right )) (PreH14 : (point_xy_partitioned_at pts_out left right retval )) (PreH15 : (left < right)) (PreH16 : (0 <= n)) (PreH17 : (n <= 50000)) (PreH18 : (0 <= left)) (PreH19 : ((-1) <= right)) (PreH20 : (right < n)) (PreH21 : (((@Zlength Point) (pts_l)) = n)) (PreH22 : (points_in_bound pts_l )),
  (PointArray.full pts n pts_out_2 )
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
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (left: Z) (right: Z) (retval: Z) (pts_out: (@list Point)) (pts_out_2: (@list Point))  (PreH1 : (retval < right)) (PreH2 : (((@Zlength Point) (pts_out_2)) = n)) (PreH3 : (points_in_bound pts_out_2 )) (PreH4 : (point_permutation pts_out pts_out_2 )) (PreH5 : (point_same_outside_range pts_out pts_out_2 left (retval - 1 ) )) (PreH6 : (point_xy_sorted_range pts_out_2 left (retval - 1 ) )) (PreH7 : (retval > left)) (PreH8 : (left <= retval)) (PreH9 : (retval <= right)) (PreH10 : (((@Zlength Point) (pts_out)) = n)) (PreH11 : (points_in_bound pts_out )) (PreH12 : (point_permutation pts_l pts_out )) (PreH13 : (point_same_outside_range pts_l pts_out left right )) (PreH14 : (point_xy_partitioned_at pts_out left right retval )) (PreH15 : (left < right)) (PreH16 : (0 <= n)) (PreH17 : (n <= 50000)) (PreH18 : (0 <= left)) (PreH19 : ((-1) <= right)) (PreH20 : (right < n)) (PreH21 : (((@Zlength Point) (pts_l)) = n)) (PreH22 : (points_in_bound pts_l )),
  (PointArray.full pts n pts_out_2 )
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
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (left: Z) (right: Z) (retval: Z) (pts_out: (@list Point))  (PreH1 : (retval < right)) (PreH2 : (retval <= left)) (PreH3 : (left <= retval)) (PreH4 : (retval <= right)) (PreH5 : (((@Zlength Point) (pts_out)) = n)) (PreH6 : (points_in_bound pts_out )) (PreH7 : (point_permutation pts_l pts_out )) (PreH8 : (point_same_outside_range pts_l pts_out left right )) (PreH9 : (point_xy_partitioned_at pts_out left right retval )) (PreH10 : (left < right)) (PreH11 : (0 <= n)) (PreH12 : (n <= 50000)) (PreH13 : (0 <= left)) (PreH14 : ((-1) <= right)) (PreH15 : (right < n)) (PreH16 : (((@Zlength Point) (pts_l)) = n)) (PreH17 : (points_in_bound pts_l )),
  (PointArray.full pts n pts_out )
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
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (left: Z) (right: Z) (retval: Z) (pts_out: (@list Point))  (PreH1 : (retval < right)) (PreH2 : (retval <= left)) (PreH3 : (left <= retval)) (PreH4 : (retval <= right)) (PreH5 : (((@Zlength Point) (pts_out)) = n)) (PreH6 : (points_in_bound pts_out )) (PreH7 : (point_permutation pts_l pts_out )) (PreH8 : (point_same_outside_range pts_l pts_out left right )) (PreH9 : (point_xy_partitioned_at pts_out left right retval )) (PreH10 : (left < right)) (PreH11 : (0 <= n)) (PreH12 : (n <= 50000)) (PreH13 : (0 <= left)) (PreH14 : ((-1) <= right)) (PreH15 : (right < n)) (PreH16 : (((@Zlength Point) (pts_l)) = n)) (PreH17 : (points_in_bound pts_l )),
  (PointArray.full pts n pts_out )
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
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (left: Z) (right: Z) (retval: Z) (pts_out: (@list Point)) (pts_out_2: (@list Point)) (pts_out_3: (@list Point))  (PreH1 : (((@Zlength Point) (pts_out_3)) = n)) (PreH2 : (points_in_bound pts_out_3 )) (PreH3 : (point_permutation pts_out_2 pts_out_3 )) (PreH4 : (point_same_outside_range pts_out_2 pts_out_3 (retval + 1 ) right )) (PreH5 : (point_xy_sorted_range pts_out_3 (retval + 1 ) right )) (PreH6 : (retval < right)) (PreH7 : (((@Zlength Point) (pts_out_2)) = n)) (PreH8 : (points_in_bound pts_out_2 )) (PreH9 : (point_permutation pts_out pts_out_2 )) (PreH10 : (point_same_outside_range pts_out pts_out_2 left (retval - 1 ) )) (PreH11 : (point_xy_sorted_range pts_out_2 left (retval - 1 ) )) (PreH12 : (retval > left)) (PreH13 : (left <= retval)) (PreH14 : (retval <= right)) (PreH15 : (((@Zlength Point) (pts_out)) = n)) (PreH16 : (points_in_bound pts_out )) (PreH17 : (point_permutation pts_l pts_out )) (PreH18 : (point_same_outside_range pts_l pts_out left right )) (PreH19 : (point_xy_partitioned_at pts_out left right retval )) (PreH20 : (left < right)) (PreH21 : (0 <= n)) (PreH22 : (n <= 50000)) (PreH23 : (0 <= left)) (PreH24 : ((-1) <= right)) (PreH25 : (right < n)) (PreH26 : (((@Zlength Point) (pts_l)) = n)) (PreH27 : (points_in_bound pts_l )),
  (PointArray.full pts n pts_out_3 )
|--
  EX (pts_out_4: (@list Point)) ,
  “ (((@Zlength Point) (pts_out_4)) = n) ”
  &&  “ (points_in_bound pts_out_4 ) ”
  &&  “ (point_permutation pts_l pts_out_4 ) ”
  &&  “ (point_same_outside_range pts_l pts_out_4 left right ) ”
  &&  “ (point_xy_sorted_range pts_out_4 left right ) ”
  &&  (PointArray.full pts n pts_out_4 )
) \/
(
forall (pts_l: (@list Point)) (n: Z) (left: Z) (right: Z) (retval: Z) (pts_out: (@list Point)) (pts_out_2: (@list Point)) (pts_out_3: (@list Point))  (PreH1 : (((@Zlength Point) (pts_out_3)) = n)) (PreH2 : (points_in_bound pts_out_3 )) (PreH3 : (point_permutation pts_out_2 pts_out_3 )) (PreH4 : (point_same_outside_range pts_out_2 pts_out_3 (retval + 1 ) right )) (PreH5 : (point_xy_sorted_range pts_out_3 (retval + 1 ) right )) (PreH6 : (retval < right)) (PreH7 : (((@Zlength Point) (pts_out_2)) = n)) (PreH8 : (points_in_bound pts_out_2 )) (PreH9 : (point_permutation pts_out pts_out_2 )) (PreH10 : (point_same_outside_range pts_out pts_out_2 left (retval - 1 ) )) (PreH11 : (point_xy_sorted_range pts_out_2 left (retval - 1 ) )) (PreH12 : (retval > left)) (PreH13 : (left <= retval)) (PreH14 : (retval <= right)) (PreH15 : (((@Zlength Point) (pts_out)) = n)) (PreH16 : (points_in_bound pts_out )) (PreH17 : (point_permutation pts_l pts_out )) (PreH18 : (point_same_outside_range pts_l pts_out left right )) (PreH19 : (point_xy_partitioned_at pts_out left right retval )) (PreH20 : (left < right)) (PreH21 : (0 <= n)) (PreH22 : (n <= 50000)) (PreH23 : (0 <= left)) (PreH24 : ((-1) <= right)) (PreH25 : (right < n)) (PreH26 : (((@Zlength Point) (pts_l)) = n)) (PreH27 : (points_in_bound pts_l )),
  TT && emp 
|--
  “ (point_xy_sorted_range pts_out_3 left right ) ”
  &&  “ (point_same_outside_range pts_l pts_out_3 left right ) ”
  &&  “ (point_permutation pts_l pts_out_3 ) ”
  &&  emp
).

Definition quicksort_xy_points_return_wit_1_split_goal_1 :=
forall (pts_l: (@list Point)) (n: Z) (left: Z) (right: Z) (retval: Z) (pts_out: (@list Point)) (pts_out_2: (@list Point)) (pts_out_3: (@list Point))  (PreH1 : (((@Zlength Point) (pts_out_3)) = n)) (PreH2 : (points_in_bound pts_out_3 )) (PreH3 : (point_permutation pts_out_2 pts_out_3 )) (PreH4 : (point_same_outside_range pts_out_2 pts_out_3 (retval + 1 ) right )) (PreH5 : (point_xy_sorted_range pts_out_3 (retval + 1 ) right )) (PreH6 : (retval < right)) (PreH7 : (((@Zlength Point) (pts_out_2)) = n)) (PreH8 : (points_in_bound pts_out_2 )) (PreH9 : (point_permutation pts_out pts_out_2 )) (PreH10 : (point_same_outside_range pts_out pts_out_2 left (retval - 1 ) )) (PreH11 : (point_xy_sorted_range pts_out_2 left (retval - 1 ) )) (PreH12 : (retval > left)) (PreH13 : (left <= retval)) (PreH14 : (retval <= right)) (PreH15 : (((@Zlength Point) (pts_out)) = n)) (PreH16 : (points_in_bound pts_out )) (PreH17 : (point_permutation pts_l pts_out )) (PreH18 : (point_same_outside_range pts_l pts_out left right )) (PreH19 : (point_xy_partitioned_at pts_out left right retval )) (PreH20 : (left < right)) (PreH21 : (0 <= n)) (PreH22 : (n <= 50000)) (PreH23 : (0 <= left)) (PreH24 : ((-1) <= right)) (PreH25 : (right < n)) (PreH26 : (((@Zlength Point) (pts_l)) = n)) (PreH27 : (points_in_bound pts_l )),
  (point_xy_sorted_range pts_out_3 left right )
.

Definition quicksort_xy_points_return_wit_1_split_goal_2 :=
forall (pts_l: (@list Point)) (n: Z) (left: Z) (right: Z) (retval: Z) (pts_out: (@list Point)) (pts_out_2: (@list Point)) (pts_out_3: (@list Point))  (PreH1 : (((@Zlength Point) (pts_out_3)) = n)) (PreH2 : (points_in_bound pts_out_3 )) (PreH3 : (point_permutation pts_out_2 pts_out_3 )) (PreH4 : (point_same_outside_range pts_out_2 pts_out_3 (retval + 1 ) right )) (PreH5 : (point_xy_sorted_range pts_out_3 (retval + 1 ) right )) (PreH6 : (retval < right)) (PreH7 : (((@Zlength Point) (pts_out_2)) = n)) (PreH8 : (points_in_bound pts_out_2 )) (PreH9 : (point_permutation pts_out pts_out_2 )) (PreH10 : (point_same_outside_range pts_out pts_out_2 left (retval - 1 ) )) (PreH11 : (point_xy_sorted_range pts_out_2 left (retval - 1 ) )) (PreH12 : (retval > left)) (PreH13 : (left <= retval)) (PreH14 : (retval <= right)) (PreH15 : (((@Zlength Point) (pts_out)) = n)) (PreH16 : (points_in_bound pts_out )) (PreH17 : (point_permutation pts_l pts_out )) (PreH18 : (point_same_outside_range pts_l pts_out left right )) (PreH19 : (point_xy_partitioned_at pts_out left right retval )) (PreH20 : (left < right)) (PreH21 : (0 <= n)) (PreH22 : (n <= 50000)) (PreH23 : (0 <= left)) (PreH24 : ((-1) <= right)) (PreH25 : (right < n)) (PreH26 : (((@Zlength Point) (pts_l)) = n)) (PreH27 : (points_in_bound pts_l )),
  (point_same_outside_range pts_l pts_out_3 left right )
.

Definition quicksort_xy_points_return_wit_1_split_goal_3 :=
forall (pts_l: (@list Point)) (n: Z) (left: Z) (right: Z) (retval: Z) (pts_out: (@list Point)) (pts_out_2: (@list Point)) (pts_out_3: (@list Point))  (PreH1 : (((@Zlength Point) (pts_out_3)) = n)) (PreH2 : (points_in_bound pts_out_3 )) (PreH3 : (point_permutation pts_out_2 pts_out_3 )) (PreH4 : (point_same_outside_range pts_out_2 pts_out_3 (retval + 1 ) right )) (PreH5 : (point_xy_sorted_range pts_out_3 (retval + 1 ) right )) (PreH6 : (retval < right)) (PreH7 : (((@Zlength Point) (pts_out_2)) = n)) (PreH8 : (points_in_bound pts_out_2 )) (PreH9 : (point_permutation pts_out pts_out_2 )) (PreH10 : (point_same_outside_range pts_out pts_out_2 left (retval - 1 ) )) (PreH11 : (point_xy_sorted_range pts_out_2 left (retval - 1 ) )) (PreH12 : (retval > left)) (PreH13 : (left <= retval)) (PreH14 : (retval <= right)) (PreH15 : (((@Zlength Point) (pts_out)) = n)) (PreH16 : (points_in_bound pts_out )) (PreH17 : (point_permutation pts_l pts_out )) (PreH18 : (point_same_outside_range pts_l pts_out left right )) (PreH19 : (point_xy_partitioned_at pts_out left right retval )) (PreH20 : (left < right)) (PreH21 : (0 <= n)) (PreH22 : (n <= 50000)) (PreH23 : (0 <= left)) (PreH24 : ((-1) <= right)) (PreH25 : (right < n)) (PreH26 : (((@Zlength Point) (pts_l)) = n)) (PreH27 : (points_in_bound pts_l )),
  (point_permutation pts_l pts_out_3 )
.

Definition quicksort_xy_points_return_wit_2 :=
(
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (left: Z) (right: Z) (retval: Z) (pts_out: (@list Point)) (pts_out_2: (@list Point))  (PreH1 : (((@Zlength Point) (pts_out_2)) = n)) (PreH2 : (points_in_bound pts_out_2 )) (PreH3 : (point_permutation pts_out pts_out_2 )) (PreH4 : (point_same_outside_range pts_out pts_out_2 (retval + 1 ) right )) (PreH5 : (point_xy_sorted_range pts_out_2 (retval + 1 ) right )) (PreH6 : (retval < right)) (PreH7 : (retval <= left)) (PreH8 : (left <= retval)) (PreH9 : (retval <= right)) (PreH10 : (((@Zlength Point) (pts_out)) = n)) (PreH11 : (points_in_bound pts_out )) (PreH12 : (point_permutation pts_l pts_out )) (PreH13 : (point_same_outside_range pts_l pts_out left right )) (PreH14 : (point_xy_partitioned_at pts_out left right retval )) (PreH15 : (left < right)) (PreH16 : (0 <= n)) (PreH17 : (n <= 50000)) (PreH18 : (0 <= left)) (PreH19 : ((-1) <= right)) (PreH20 : (right < n)) (PreH21 : (((@Zlength Point) (pts_l)) = n)) (PreH22 : (points_in_bound pts_l )),
  (PointArray.full pts n pts_out_2 )
|--
  EX (pts_out_3: (@list Point)) ,
  “ (((@Zlength Point) (pts_out_3)) = n) ”
  &&  “ (points_in_bound pts_out_3 ) ”
  &&  “ (point_permutation pts_l pts_out_3 ) ”
  &&  “ (point_same_outside_range pts_l pts_out_3 left right ) ”
  &&  “ (point_xy_sorted_range pts_out_3 left right ) ”
  &&  (PointArray.full pts n pts_out_3 )
) \/
(
forall (pts_l: (@list Point)) (n: Z) (left: Z) (right: Z) (retval: Z) (pts_out: (@list Point)) (pts_out_2: (@list Point))  (PreH1 : (((@Zlength Point) (pts_out_2)) = n)) (PreH2 : (points_in_bound pts_out_2 )) (PreH3 : (point_permutation pts_out pts_out_2 )) (PreH4 : (point_same_outside_range pts_out pts_out_2 (retval + 1 ) right )) (PreH5 : (point_xy_sorted_range pts_out_2 (retval + 1 ) right )) (PreH6 : (retval < right)) (PreH7 : (retval <= left)) (PreH8 : (left <= retval)) (PreH9 : (retval <= right)) (PreH10 : (((@Zlength Point) (pts_out)) = n)) (PreH11 : (points_in_bound pts_out )) (PreH12 : (point_permutation pts_l pts_out )) (PreH13 : (point_same_outside_range pts_l pts_out left right )) (PreH14 : (point_xy_partitioned_at pts_out left right retval )) (PreH15 : (left < right)) (PreH16 : (0 <= n)) (PreH17 : (n <= 50000)) (PreH18 : (0 <= left)) (PreH19 : ((-1) <= right)) (PreH20 : (right < n)) (PreH21 : (((@Zlength Point) (pts_l)) = n)) (PreH22 : (points_in_bound pts_l )),
  TT && emp 
|--
  “ (point_xy_sorted_range pts_out_2 left right ) ”
  &&  “ (point_same_outside_range pts_l pts_out_2 left right ) ”
  &&  “ (point_permutation pts_l pts_out_2 ) ”
  &&  emp
).

Definition quicksort_xy_points_return_wit_2_split_goal_1 :=
forall (pts_l: (@list Point)) (n: Z) (left: Z) (right: Z) (retval: Z) (pts_out: (@list Point)) (pts_out_2: (@list Point))  (PreH1 : (((@Zlength Point) (pts_out_2)) = n)) (PreH2 : (points_in_bound pts_out_2 )) (PreH3 : (point_permutation pts_out pts_out_2 )) (PreH4 : (point_same_outside_range pts_out pts_out_2 (retval + 1 ) right )) (PreH5 : (point_xy_sorted_range pts_out_2 (retval + 1 ) right )) (PreH6 : (retval < right)) (PreH7 : (retval <= left)) (PreH8 : (left <= retval)) (PreH9 : (retval <= right)) (PreH10 : (((@Zlength Point) (pts_out)) = n)) (PreH11 : (points_in_bound pts_out )) (PreH12 : (point_permutation pts_l pts_out )) (PreH13 : (point_same_outside_range pts_l pts_out left right )) (PreH14 : (point_xy_partitioned_at pts_out left right retval )) (PreH15 : (left < right)) (PreH16 : (0 <= n)) (PreH17 : (n <= 50000)) (PreH18 : (0 <= left)) (PreH19 : ((-1) <= right)) (PreH20 : (right < n)) (PreH21 : (((@Zlength Point) (pts_l)) = n)) (PreH22 : (points_in_bound pts_l )),
  (point_xy_sorted_range pts_out_2 left right )
.

Definition quicksort_xy_points_return_wit_2_split_goal_2 :=
forall (pts_l: (@list Point)) (n: Z) (left: Z) (right: Z) (retval: Z) (pts_out: (@list Point)) (pts_out_2: (@list Point))  (PreH1 : (((@Zlength Point) (pts_out_2)) = n)) (PreH2 : (points_in_bound pts_out_2 )) (PreH3 : (point_permutation pts_out pts_out_2 )) (PreH4 : (point_same_outside_range pts_out pts_out_2 (retval + 1 ) right )) (PreH5 : (point_xy_sorted_range pts_out_2 (retval + 1 ) right )) (PreH6 : (retval < right)) (PreH7 : (retval <= left)) (PreH8 : (left <= retval)) (PreH9 : (retval <= right)) (PreH10 : (((@Zlength Point) (pts_out)) = n)) (PreH11 : (points_in_bound pts_out )) (PreH12 : (point_permutation pts_l pts_out )) (PreH13 : (point_same_outside_range pts_l pts_out left right )) (PreH14 : (point_xy_partitioned_at pts_out left right retval )) (PreH15 : (left < right)) (PreH16 : (0 <= n)) (PreH17 : (n <= 50000)) (PreH18 : (0 <= left)) (PreH19 : ((-1) <= right)) (PreH20 : (right < n)) (PreH21 : (((@Zlength Point) (pts_l)) = n)) (PreH22 : (points_in_bound pts_l )),
  (point_same_outside_range pts_l pts_out_2 left right )
.

Definition quicksort_xy_points_return_wit_2_split_goal_3 :=
forall (pts_l: (@list Point)) (n: Z) (left: Z) (right: Z) (retval: Z) (pts_out: (@list Point)) (pts_out_2: (@list Point))  (PreH1 : (((@Zlength Point) (pts_out_2)) = n)) (PreH2 : (points_in_bound pts_out_2 )) (PreH3 : (point_permutation pts_out pts_out_2 )) (PreH4 : (point_same_outside_range pts_out pts_out_2 (retval + 1 ) right )) (PreH5 : (point_xy_sorted_range pts_out_2 (retval + 1 ) right )) (PreH6 : (retval < right)) (PreH7 : (retval <= left)) (PreH8 : (left <= retval)) (PreH9 : (retval <= right)) (PreH10 : (((@Zlength Point) (pts_out)) = n)) (PreH11 : (points_in_bound pts_out )) (PreH12 : (point_permutation pts_l pts_out )) (PreH13 : (point_same_outside_range pts_l pts_out left right )) (PreH14 : (point_xy_partitioned_at pts_out left right retval )) (PreH15 : (left < right)) (PreH16 : (0 <= n)) (PreH17 : (n <= 50000)) (PreH18 : (0 <= left)) (PreH19 : ((-1) <= right)) (PreH20 : (right < n)) (PreH21 : (((@Zlength Point) (pts_l)) = n)) (PreH22 : (points_in_bound pts_l )),
  (point_permutation pts_l pts_out_2 )
.

Definition quicksort_xy_points_return_wit_3 :=
(
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (left: Z) (right: Z) (retval: Z) (pts_out: (@list Point)) (pts_out_2: (@list Point))  (PreH1 : (retval >= right)) (PreH2 : (((@Zlength Point) (pts_out_2)) = n)) (PreH3 : (points_in_bound pts_out_2 )) (PreH4 : (point_permutation pts_out pts_out_2 )) (PreH5 : (point_same_outside_range pts_out pts_out_2 left (retval - 1 ) )) (PreH6 : (point_xy_sorted_range pts_out_2 left (retval - 1 ) )) (PreH7 : (retval > left)) (PreH8 : (left <= retval)) (PreH9 : (retval <= right)) (PreH10 : (((@Zlength Point) (pts_out)) = n)) (PreH11 : (points_in_bound pts_out )) (PreH12 : (point_permutation pts_l pts_out )) (PreH13 : (point_same_outside_range pts_l pts_out left right )) (PreH14 : (point_xy_partitioned_at pts_out left right retval )) (PreH15 : (left < right)) (PreH16 : (0 <= n)) (PreH17 : (n <= 50000)) (PreH18 : (0 <= left)) (PreH19 : ((-1) <= right)) (PreH20 : (right < n)) (PreH21 : (((@Zlength Point) (pts_l)) = n)) (PreH22 : (points_in_bound pts_l )),
  (PointArray.full pts n pts_out_2 )
|--
  EX (pts_out_3: (@list Point)) ,
  “ (((@Zlength Point) (pts_out_3)) = n) ”
  &&  “ (points_in_bound pts_out_3 ) ”
  &&  “ (point_permutation pts_l pts_out_3 ) ”
  &&  “ (point_same_outside_range pts_l pts_out_3 left right ) ”
  &&  “ (point_xy_sorted_range pts_out_3 left right ) ”
  &&  (PointArray.full pts n pts_out_3 )
) \/
(
forall (pts_l: (@list Point)) (n: Z) (left: Z) (right: Z) (retval: Z) (pts_out: (@list Point)) (pts_out_2: (@list Point))  (PreH1 : (retval >= right)) (PreH2 : (((@Zlength Point) (pts_out_2)) = n)) (PreH3 : (points_in_bound pts_out_2 )) (PreH4 : (point_permutation pts_out pts_out_2 )) (PreH5 : (point_same_outside_range pts_out pts_out_2 left (retval - 1 ) )) (PreH6 : (point_xy_sorted_range pts_out_2 left (retval - 1 ) )) (PreH7 : (retval > left)) (PreH8 : (left <= retval)) (PreH9 : (retval <= right)) (PreH10 : (((@Zlength Point) (pts_out)) = n)) (PreH11 : (points_in_bound pts_out )) (PreH12 : (point_permutation pts_l pts_out )) (PreH13 : (point_same_outside_range pts_l pts_out left right )) (PreH14 : (point_xy_partitioned_at pts_out left right retval )) (PreH15 : (left < right)) (PreH16 : (0 <= n)) (PreH17 : (n <= 50000)) (PreH18 : (0 <= left)) (PreH19 : ((-1) <= right)) (PreH20 : (right < n)) (PreH21 : (((@Zlength Point) (pts_l)) = n)) (PreH22 : (points_in_bound pts_l )),
  TT && emp 
|--
  “ (point_xy_sorted_range pts_out_2 left right ) ”
  &&  “ (point_same_outside_range pts_l pts_out_2 left right ) ”
  &&  “ (point_permutation pts_l pts_out_2 ) ”
  &&  emp
).

Definition quicksort_xy_points_return_wit_3_split_goal_1 :=
forall (pts_l: (@list Point)) (n: Z) (left: Z) (right: Z) (retval: Z) (pts_out: (@list Point)) (pts_out_2: (@list Point))  (PreH1 : (retval >= right)) (PreH2 : (((@Zlength Point) (pts_out_2)) = n)) (PreH3 : (points_in_bound pts_out_2 )) (PreH4 : (point_permutation pts_out pts_out_2 )) (PreH5 : (point_same_outside_range pts_out pts_out_2 left (retval - 1 ) )) (PreH6 : (point_xy_sorted_range pts_out_2 left (retval - 1 ) )) (PreH7 : (retval > left)) (PreH8 : (left <= retval)) (PreH9 : (retval <= right)) (PreH10 : (((@Zlength Point) (pts_out)) = n)) (PreH11 : (points_in_bound pts_out )) (PreH12 : (point_permutation pts_l pts_out )) (PreH13 : (point_same_outside_range pts_l pts_out left right )) (PreH14 : (point_xy_partitioned_at pts_out left right retval )) (PreH15 : (left < right)) (PreH16 : (0 <= n)) (PreH17 : (n <= 50000)) (PreH18 : (0 <= left)) (PreH19 : ((-1) <= right)) (PreH20 : (right < n)) (PreH21 : (((@Zlength Point) (pts_l)) = n)) (PreH22 : (points_in_bound pts_l )),
  (point_xy_sorted_range pts_out_2 left right )
.

Definition quicksort_xy_points_return_wit_3_split_goal_2 :=
forall (pts_l: (@list Point)) (n: Z) (left: Z) (right: Z) (retval: Z) (pts_out: (@list Point)) (pts_out_2: (@list Point))  (PreH1 : (retval >= right)) (PreH2 : (((@Zlength Point) (pts_out_2)) = n)) (PreH3 : (points_in_bound pts_out_2 )) (PreH4 : (point_permutation pts_out pts_out_2 )) (PreH5 : (point_same_outside_range pts_out pts_out_2 left (retval - 1 ) )) (PreH6 : (point_xy_sorted_range pts_out_2 left (retval - 1 ) )) (PreH7 : (retval > left)) (PreH8 : (left <= retval)) (PreH9 : (retval <= right)) (PreH10 : (((@Zlength Point) (pts_out)) = n)) (PreH11 : (points_in_bound pts_out )) (PreH12 : (point_permutation pts_l pts_out )) (PreH13 : (point_same_outside_range pts_l pts_out left right )) (PreH14 : (point_xy_partitioned_at pts_out left right retval )) (PreH15 : (left < right)) (PreH16 : (0 <= n)) (PreH17 : (n <= 50000)) (PreH18 : (0 <= left)) (PreH19 : ((-1) <= right)) (PreH20 : (right < n)) (PreH21 : (((@Zlength Point) (pts_l)) = n)) (PreH22 : (points_in_bound pts_l )),
  (point_same_outside_range pts_l pts_out_2 left right )
.

Definition quicksort_xy_points_return_wit_3_split_goal_3 :=
forall (pts_l: (@list Point)) (n: Z) (left: Z) (right: Z) (retval: Z) (pts_out: (@list Point)) (pts_out_2: (@list Point))  (PreH1 : (retval >= right)) (PreH2 : (((@Zlength Point) (pts_out_2)) = n)) (PreH3 : (points_in_bound pts_out_2 )) (PreH4 : (point_permutation pts_out pts_out_2 )) (PreH5 : (point_same_outside_range pts_out pts_out_2 left (retval - 1 ) )) (PreH6 : (point_xy_sorted_range pts_out_2 left (retval - 1 ) )) (PreH7 : (retval > left)) (PreH8 : (left <= retval)) (PreH9 : (retval <= right)) (PreH10 : (((@Zlength Point) (pts_out)) = n)) (PreH11 : (points_in_bound pts_out )) (PreH12 : (point_permutation pts_l pts_out )) (PreH13 : (point_same_outside_range pts_l pts_out left right )) (PreH14 : (point_xy_partitioned_at pts_out left right retval )) (PreH15 : (left < right)) (PreH16 : (0 <= n)) (PreH17 : (n <= 50000)) (PreH18 : (0 <= left)) (PreH19 : ((-1) <= right)) (PreH20 : (right < n)) (PreH21 : (((@Zlength Point) (pts_l)) = n)) (PreH22 : (points_in_bound pts_l )),
  (point_permutation pts_l pts_out_2 )
.

Definition quicksort_xy_points_return_wit_4 :=
(
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (left: Z) (right: Z)  (PreH1 : (left >= right)) (PreH2 : (0 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= left)) (PreH5 : ((-1) <= right)) (PreH6 : (right < n)) (PreH7 : (((@Zlength Point) (pts_l)) = n)) (PreH8 : (points_in_bound pts_l )),
  (PointArray.full pts n pts_l )
|--
  EX (pts_out: (@list Point)) ,
  “ (((@Zlength Point) (pts_out)) = n) ”
  &&  “ (points_in_bound pts_out ) ”
  &&  “ (point_permutation pts_l pts_out ) ”
  &&  “ (point_same_outside_range pts_l pts_out left right ) ”
  &&  “ (point_xy_sorted_range pts_out left right ) ”
  &&  (PointArray.full pts n pts_out )
) \/
(
forall (pts_l: (@list Point)) (n: Z) (left: Z) (right: Z)  (PreH1 : (left >= right)) (PreH2 : (0 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= left)) (PreH5 : ((-1) <= right)) (PreH6 : (right < n)) (PreH7 : (((@Zlength Point) (pts_l)) = n)) (PreH8 : (points_in_bound pts_l )),
  TT && emp 
|--
  “ (point_xy_sorted_range pts_l left right ) ”
  &&  “ (point_same_outside_range pts_l pts_l left right ) ”
  &&  “ (point_permutation pts_l pts_l ) ”
  &&  emp
).

Definition quicksort_xy_points_return_wit_4_split_goal_1 :=
forall (pts_l: (@list Point)) (n: Z) (left: Z) (right: Z)  (PreH1 : (left >= right)) (PreH2 : (0 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= left)) (PreH5 : ((-1) <= right)) (PreH6 : (right < n)) (PreH7 : (((@Zlength Point) (pts_l)) = n)) (PreH8 : (points_in_bound pts_l )),
  (point_xy_sorted_range pts_l left right )
.

Definition quicksort_xy_points_return_wit_4_split_goal_2 :=
forall (pts_l: (@list Point)) (n: Z) (left: Z) (right: Z)  (PreH1 : (left >= right)) (PreH2 : (0 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= left)) (PreH5 : ((-1) <= right)) (PreH6 : (right < n)) (PreH7 : (((@Zlength Point) (pts_l)) = n)) (PreH8 : (points_in_bound pts_l )),
  (point_same_outside_range pts_l pts_l left right )
.

Definition quicksort_xy_points_return_wit_4_split_goal_3 :=
forall (pts_l: (@list Point)) (n: Z) (left: Z) (right: Z)  (PreH1 : (left >= right)) (PreH2 : (0 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= left)) (PreH5 : ((-1) <= right)) (PreH6 : (right < n)) (PreH7 : (((@Zlength Point) (pts_l)) = n)) (PreH8 : (points_in_bound pts_l )),
  (point_permutation pts_l pts_l )
.

Definition quicksort_xy_points_partial_solve_wit_1 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (left: Z) (right: Z)  (PreH1 : (left < right)) (PreH2 : (0 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= left)) (PreH5 : ((-1) <= right)) (PreH6 : (right < n)) (PreH7 : (((@Zlength Point) (pts_l)) = n)) (PreH8 : (points_in_bound pts_l )),
  (PointArray.full pts n pts_l )
|--
  “ (0 <= left) ”
  &&  “ (left <= right) ”
  &&  “ (right < n) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (((@Zlength Point) (pts_l)) = n) ”
  &&  “ (points_in_bound pts_l ) ”
  &&  “ (left < right) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= left) ”
  &&  “ ((-1) <= right) ”
  &&  “ (right < n) ”
  &&  “ (((@Zlength Point) (pts_l)) = n) ”
  &&  “ (points_in_bound pts_l ) ”
  &&  (PointArray.full pts n pts_l )
.

Definition quicksort_xy_points_partial_solve_wit_2 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (left: Z) (right: Z) (retval: Z) (pts_out: (@list Point))  (PreH1 : (retval > left)) (PreH2 : (left <= retval)) (PreH3 : (retval <= right)) (PreH4 : (((@Zlength Point) (pts_out)) = n)) (PreH5 : (points_in_bound pts_out )) (PreH6 : (point_permutation pts_l pts_out )) (PreH7 : (point_same_outside_range pts_l pts_out left right )) (PreH8 : (point_xy_partitioned_at pts_out left right retval )) (PreH9 : (left < right)) (PreH10 : (0 <= n)) (PreH11 : (n <= 50000)) (PreH12 : (0 <= left)) (PreH13 : ((-1) <= right)) (PreH14 : (right < n)) (PreH15 : (((@Zlength Point) (pts_l)) = n)) (PreH16 : (points_in_bound pts_l )),
  (PointArray.full pts n pts_out )
|--
  “ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= left) ”
  &&  “ ((-1) <= (retval - 1 )) ”
  &&  “ ((retval - 1 ) < n) ”
  &&  “ (((@Zlength Point) (pts_out)) = n) ”
  &&  “ (points_in_bound pts_out ) ”
  &&  “ (retval > left) ”
  &&  “ (left <= retval) ”
  &&  “ (retval <= right) ”
  &&  “ (((@Zlength Point) (pts_out)) = n) ”
  &&  “ (points_in_bound pts_out ) ”
  &&  “ (point_permutation pts_l pts_out ) ”
  &&  “ (point_same_outside_range pts_l pts_out left right ) ”
  &&  “ (point_xy_partitioned_at pts_out left right retval ) ”
  &&  “ (left < right) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= left) ”
  &&  “ ((-1) <= right) ”
  &&  “ (right < n) ”
  &&  “ (((@Zlength Point) (pts_l)) = n) ”
  &&  “ (points_in_bound pts_l ) ”
  &&  (PointArray.full pts n pts_out )
.

Definition quicksort_xy_points_partial_solve_wit_3 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (left: Z) (right: Z) (retval: Z) (pts_out: (@list Point)) (pts_out_2: (@list Point))  (PreH1 : (retval < right)) (PreH2 : (((@Zlength Point) (pts_out_2)) = n)) (PreH3 : (points_in_bound pts_out_2 )) (PreH4 : (point_permutation pts_out pts_out_2 )) (PreH5 : (point_same_outside_range pts_out pts_out_2 left (retval - 1 ) )) (PreH6 : (point_xy_sorted_range pts_out_2 left (retval - 1 ) )) (PreH7 : (retval > left)) (PreH8 : (left <= retval)) (PreH9 : (retval <= right)) (PreH10 : (((@Zlength Point) (pts_out)) = n)) (PreH11 : (points_in_bound pts_out )) (PreH12 : (point_permutation pts_l pts_out )) (PreH13 : (point_same_outside_range pts_l pts_out left right )) (PreH14 : (point_xy_partitioned_at pts_out left right retval )) (PreH15 : (left < right)) (PreH16 : (0 <= n)) (PreH17 : (n <= 50000)) (PreH18 : (0 <= left)) (PreH19 : ((-1) <= right)) (PreH20 : (right < n)) (PreH21 : (((@Zlength Point) (pts_l)) = n)) (PreH22 : (points_in_bound pts_l )),
  (PointArray.full pts n pts_out_2 )
|--
  “ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= (retval + 1 )) ”
  &&  “ ((-1) <= right) ”
  &&  “ (right < n) ”
  &&  “ (((@Zlength Point) (pts_out_2)) = n) ”
  &&  “ (points_in_bound pts_out_2 ) ”
  &&  “ (retval < right) ”
  &&  “ (((@Zlength Point) (pts_out_2)) = n) ”
  &&  “ (points_in_bound pts_out_2 ) ”
  &&  “ (point_permutation pts_out pts_out_2 ) ”
  &&  “ (point_same_outside_range pts_out pts_out_2 left (retval - 1 ) ) ”
  &&  “ (point_xy_sorted_range pts_out_2 left (retval - 1 ) ) ”
  &&  “ (retval > left) ”
  &&  “ (left <= retval) ”
  &&  “ (retval <= right) ”
  &&  “ (((@Zlength Point) (pts_out)) = n) ”
  &&  “ (points_in_bound pts_out ) ”
  &&  “ (point_permutation pts_l pts_out ) ”
  &&  “ (point_same_outside_range pts_l pts_out left right ) ”
  &&  “ (point_xy_partitioned_at pts_out left right retval ) ”
  &&  “ (left < right) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= left) ”
  &&  “ ((-1) <= right) ”
  &&  “ (right < n) ”
  &&  “ (((@Zlength Point) (pts_l)) = n) ”
  &&  “ (points_in_bound pts_l ) ”
  &&  (PointArray.full pts n pts_out_2 )
.

Definition quicksort_xy_points_partial_solve_wit_4 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (left: Z) (right: Z) (retval: Z) (pts_out: (@list Point))  (PreH1 : (retval < right)) (PreH2 : (retval <= left)) (PreH3 : (left <= retval)) (PreH4 : (retval <= right)) (PreH5 : (((@Zlength Point) (pts_out)) = n)) (PreH6 : (points_in_bound pts_out )) (PreH7 : (point_permutation pts_l pts_out )) (PreH8 : (point_same_outside_range pts_l pts_out left right )) (PreH9 : (point_xy_partitioned_at pts_out left right retval )) (PreH10 : (left < right)) (PreH11 : (0 <= n)) (PreH12 : (n <= 50000)) (PreH13 : (0 <= left)) (PreH14 : ((-1) <= right)) (PreH15 : (right < n)) (PreH16 : (((@Zlength Point) (pts_l)) = n)) (PreH17 : (points_in_bound pts_l )),
  (PointArray.full pts n pts_out )
|--
  “ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= (retval + 1 )) ”
  &&  “ ((-1) <= right) ”
  &&  “ (right < n) ”
  &&  “ (((@Zlength Point) (pts_out)) = n) ”
  &&  “ (points_in_bound pts_out ) ”
  &&  “ (retval < right) ”
  &&  “ (retval <= left) ”
  &&  “ (left <= retval) ”
  &&  “ (retval <= right) ”
  &&  “ (((@Zlength Point) (pts_out)) = n) ”
  &&  “ (points_in_bound pts_out ) ”
  &&  “ (point_permutation pts_l pts_out ) ”
  &&  “ (point_same_outside_range pts_l pts_out left right ) ”
  &&  “ (point_xy_partitioned_at pts_out left right retval ) ”
  &&  “ (left < right) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= left) ”
  &&  “ ((-1) <= right) ”
  &&  “ (right < n) ”
  &&  “ (((@Zlength Point) (pts_l)) = n) ”
  &&  “ (points_in_bound pts_l ) ”
  &&  (PointArray.full pts n pts_out )
.

(*----- Function andrew_build_from_sorted -----*)

Definition andrew_build_from_sorted_safety_wit_1 :=
forall (pts_l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pts: Z) (n: Z) (hull: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 50000)) (PreH3 : (((@Zlength Point) (pts_l)) = n)) (PreH4 : (points_in_bound pts_l )) (PreH5 : (points_not_all_same pts_l )) (PreH6 : (point_xy_sorted pts_l )) (PreH7 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (empty_point_stack)) (andrew_monotone_chain_m (pts_l)) X )),
  ((( &( "k" ) )) # Int  |->_)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  (PointArray.full pts n pts_l )
  **  (PointArray.undef_full hull (2 * n ) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition andrew_build_from_sorted_safety_wit_2 :=
forall (pts_l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pts: Z) (n: Z) (hull: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 50000)) (PreH3 : (((@Zlength Point) (pts_l)) = n)) (PreH4 : (points_in_bound pts_l )) (PreH5 : (points_not_all_same pts_l )) (PreH6 : (point_xy_sorted pts_l )) (PreH7 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (empty_point_stack)) (andrew_monotone_chain_m (pts_l)) X )),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "k" ) )) # Int  |-> 0)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  (PointArray.full pts n pts_l )
  **  (PointArray.undef_full hull (2 * n ) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition andrew_build_from_sorted_safety_wit_3 :=
forall (pts_l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pts: Z) (n: Z) (hull: Z) (pts_sorted: (@list Point)) (lower: (@list Point)) (i: Z) (k: Z)  `(Inhabited Point) (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= k)) (PreH4 : (k <= i)) (PreH5 : ((0 < i) -> (1 <= k))) (PreH6 : (2 <= n)) (PreH7 : (n <= 50000)) (PreH8 : (((@Zlength Point) (pts_l)) = n)) (PreH9 : (((@Zlength Point) (pts_sorted)) = n)) (PreH10 : (points_in_bound pts_sorted )) (PreH11 : (point_permutation pts_l pts_sorted )) (PreH12 : (point_xy_sorted pts_sorted )) (PreH13 : (point_in_bound (Znth i pts_sorted inhabitant) )) (PreH14 : (andrew_lower_scan_inv pts_sorted lower i k )) (PreH15 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (lower)))) (andrew_lower_cont (pts_sorted) (i)) X )) (PreH16 : ((((@Zlength Point) (pts_sorted)) <= i) -> ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((k - 1 )) (((@Zlength Point) (lower))) (lower)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (k) (lower))) ((((@Zlength Point) (pts_sorted)) - 1 ))) X ))),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  (PointArray.full pts n pts_sorted )
  **  (PointArray.seg hull 0 k lower )
  **  (PointArray.undef_seg hull k (2 * n ) )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition andrew_build_from_sorted_safety_wit_4 :=
forall (pts_l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pts: Z) (n: Z) (hull: Z) (pts_sorted: (@list Point)) (lower: (@list Point)) (i: Z) (k: Z)  `(Inhabited Point) (PreH1 : (k >= 2)) (PreH2 : (0 <= i)) (PreH3 : (i < n)) (PreH4 : (0 <= k)) (PreH5 : (k <= i)) (PreH6 : ((0 < i) -> (1 <= k))) (PreH7 : (2 <= n)) (PreH8 : (n <= 50000)) (PreH9 : (((@Zlength Point) (pts_l)) = n)) (PreH10 : (((@Zlength Point) (pts_sorted)) = n)) (PreH11 : (points_in_bound pts_sorted )) (PreH12 : (point_permutation pts_l pts_sorted )) (PreH13 : (point_xy_sorted pts_sorted )) (PreH14 : (point_in_bound (Znth i pts_sorted inhabitant) )) (PreH15 : (andrew_lower_scan_inv pts_sorted lower i k )) (PreH16 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (lower)))) (andrew_lower_cont (pts_sorted) (i)) X )) (PreH17 : ((((@Zlength Point) (pts_sorted)) <= i) -> ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((k - 1 )) (((@Zlength Point) (lower))) (lower)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (k) (lower))) ((((@Zlength Point) (pts_sorted)) - 1 ))) X ))),
  (PointArray.seg hull 0 k lower )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  (PointArray.full pts n pts_sorted )
  **  (PointArray.undef_seg hull k (2 * n ) )
|--
  “ ((k - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k - 1 )) ”
.

Definition andrew_build_from_sorted_safety_wit_5 :=
forall (pts_l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pts: Z) (n: Z) (hull: Z) (pts_sorted: (@list Point)) (lower: (@list Point)) (i: Z) (k: Z)  `(Inhabited Point) (PreH1 : (k >= 2)) (PreH2 : (0 <= i)) (PreH3 : (i < n)) (PreH4 : (0 <= k)) (PreH5 : (k <= i)) (PreH6 : ((0 < i) -> (1 <= k))) (PreH7 : (2 <= n)) (PreH8 : (n <= 50000)) (PreH9 : (((@Zlength Point) (pts_l)) = n)) (PreH10 : (((@Zlength Point) (pts_sorted)) = n)) (PreH11 : (points_in_bound pts_sorted )) (PreH12 : (point_permutation pts_l pts_sorted )) (PreH13 : (point_xy_sorted pts_sorted )) (PreH14 : (point_in_bound (Znth i pts_sorted inhabitant) )) (PreH15 : (andrew_lower_scan_inv pts_sorted lower i k )) (PreH16 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (lower)))) (andrew_lower_cont (pts_sorted) (i)) X )) (PreH17 : ((((@Zlength Point) (pts_sorted)) <= i) -> ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((k - 1 )) (((@Zlength Point) (lower))) (lower)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (k) (lower))) ((((@Zlength Point) (pts_sorted)) - 1 ))) X ))),
  (PointArray.seg hull 0 k lower )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  (PointArray.full pts n pts_sorted )
  **  (PointArray.undef_seg hull k (2 * n ) )
|--
  “ ((k - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k - 1 )) ”
.

Definition andrew_build_from_sorted_safety_wit_6 :=
forall (pts_l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pts: Z) (n: Z) (hull: Z) (pts_sorted: (@list Point)) (lower: (@list Point)) (i: Z) (k: Z)  `(Inhabited Point) (PreH1 : (k >= 2)) (PreH2 : (0 <= i)) (PreH3 : (i < n)) (PreH4 : (0 <= k)) (PreH5 : (k <= i)) (PreH6 : ((0 < i) -> (1 <= k))) (PreH7 : (2 <= n)) (PreH8 : (n <= 50000)) (PreH9 : (((@Zlength Point) (pts_l)) = n)) (PreH10 : (((@Zlength Point) (pts_sorted)) = n)) (PreH11 : (points_in_bound pts_sorted )) (PreH12 : (point_permutation pts_l pts_sorted )) (PreH13 : (point_xy_sorted pts_sorted )) (PreH14 : (point_in_bound (Znth i pts_sorted inhabitant) )) (PreH15 : (andrew_lower_scan_inv pts_sorted lower i k )) (PreH16 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (lower)))) (andrew_lower_cont (pts_sorted) (i)) X )) (PreH17 : ((((@Zlength Point) (pts_sorted)) <= i) -> ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((k - 1 )) (((@Zlength Point) (lower))) (lower)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (k) (lower))) ((((@Zlength Point) (pts_sorted)) - 1 ))) X ))),
  (PointArray.seg hull 0 k lower )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  (PointArray.full pts n pts_sorted )
  **  (PointArray.undef_seg hull k (2 * n ) )
|--
  “ ((k - 2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k - 2 )) ”
.

Definition andrew_build_from_sorted_safety_wit_7 :=
forall (pts_l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pts: Z) (n: Z) (hull: Z) (pts_sorted: (@list Point)) (lower: (@list Point)) (i: Z) (k: Z)  `(Inhabited Point) (PreH1 : (k >= 2)) (PreH2 : (0 <= i)) (PreH3 : (i < n)) (PreH4 : (0 <= k)) (PreH5 : (k <= i)) (PreH6 : ((0 < i) -> (1 <= k))) (PreH7 : (2 <= n)) (PreH8 : (n <= 50000)) (PreH9 : (((@Zlength Point) (pts_l)) = n)) (PreH10 : (((@Zlength Point) (pts_sorted)) = n)) (PreH11 : (points_in_bound pts_sorted )) (PreH12 : (point_permutation pts_l pts_sorted )) (PreH13 : (point_xy_sorted pts_sorted )) (PreH14 : (point_in_bound (Znth i pts_sorted inhabitant) )) (PreH15 : (andrew_lower_scan_inv pts_sorted lower i k )) (PreH16 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (lower)))) (andrew_lower_cont (pts_sorted) (i)) X )) (PreH17 : ((((@Zlength Point) (pts_sorted)) <= i) -> ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((k - 1 )) (((@Zlength Point) (lower))) (lower)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (k) (lower))) ((((@Zlength Point) (pts_sorted)) - 1 ))) X ))),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  (PointArray.full pts n pts_sorted )
  **  (PointArray.seg hull 0 k lower )
  **  (PointArray.undef_seg hull k (2 * n ) )
|--
  “ ((k - 2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k - 2 )) ”
.

Definition andrew_build_from_sorted_safety_wit_8 :=
forall (pts_l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pts: Z) (n: Z) (hull: Z) (pts_sorted: (@list Point)) (lower: (@list Point)) (i: Z) (k: Z)  `(Inhabited Point) (PreH1 : (k >= 2)) (PreH2 : (0 <= i)) (PreH3 : (i < n)) (PreH4 : (0 <= k)) (PreH5 : (k <= i)) (PreH6 : ((0 < i) -> (1 <= k))) (PreH7 : (2 <= n)) (PreH8 : (n <= 50000)) (PreH9 : (((@Zlength Point) (pts_l)) = n)) (PreH10 : (((@Zlength Point) (pts_sorted)) = n)) (PreH11 : (points_in_bound pts_sorted )) (PreH12 : (point_permutation pts_l pts_sorted )) (PreH13 : (point_xy_sorted pts_sorted )) (PreH14 : (point_in_bound (Znth i pts_sorted inhabitant) )) (PreH15 : (andrew_lower_scan_inv pts_sorted lower i k )) (PreH16 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (lower)))) (andrew_lower_cont (pts_sorted) (i)) X )) (PreH17 : ((((@Zlength Point) (pts_sorted)) <= i) -> ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((k - 1 )) (((@Zlength Point) (lower))) (lower)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (k) (lower))) ((((@Zlength Point) (pts_sorted)) - 1 ))) X ))),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  (PointArray.full pts n pts_sorted )
  **  (PointArray.seg hull 0 k lower )
  **  (PointArray.undef_seg hull k (2 * n ) )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition andrew_build_from_sorted_safety_wit_9 :=
forall (pts_l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pts: Z) (n: Z) (hull: Z) (pts_sorted: (@list Point)) (lower: (@list Point)) (i: Z) (k: Z)  `(Inhabited Point) (PreH1 : (k >= 2)) (PreH2 : (0 <= i)) (PreH3 : (i < n)) (PreH4 : (0 <= k)) (PreH5 : (k <= i)) (PreH6 : ((0 < i) -> (1 <= k))) (PreH7 : (2 <= n)) (PreH8 : (n <= 50000)) (PreH9 : (((@Zlength Point) (pts_l)) = n)) (PreH10 : (((@Zlength Point) (pts_sorted)) = n)) (PreH11 : (points_in_bound pts_sorted )) (PreH12 : (point_permutation pts_l pts_sorted )) (PreH13 : (point_xy_sorted pts_sorted )) (PreH14 : (point_in_bound (Znth i pts_sorted inhabitant) )) (PreH15 : (andrew_lower_scan_inv pts_sorted lower i k )) (PreH16 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (lower)))) (andrew_lower_cont (pts_sorted) (i)) X )) (PreH17 : ((((@Zlength Point) (pts_sorted)) <= i) -> ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((k - 1 )) (((@Zlength Point) (lower))) (lower)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (k) (lower))) ((((@Zlength Point) (pts_sorted)) - 1 ))) X ))),
  (PointArray.seg hull 0 k lower )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  (PointArray.full pts n pts_sorted )
  **  (PointArray.undef_seg hull k (2 * n ) )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition andrew_build_from_sorted_safety_wit_10 :=
forall (pts_l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pts: Z) (n: Z) (hull: Z) (pts_sorted: (@list Point)) (lower: (@list Point)) (i: Z) (k: Z)  `(Inhabited Point) (PreH1 : (k >= 2)) (PreH2 : (0 <= i)) (PreH3 : (i < n)) (PreH4 : (0 <= k)) (PreH5 : (k <= i)) (PreH6 : ((0 < i) -> (1 <= k))) (PreH7 : (2 <= n)) (PreH8 : (n <= 50000)) (PreH9 : (((@Zlength Point) (pts_l)) = n)) (PreH10 : (((@Zlength Point) (pts_sorted)) = n)) (PreH11 : (points_in_bound pts_sorted )) (PreH12 : (point_permutation pts_l pts_sorted )) (PreH13 : (point_xy_sorted pts_sorted )) (PreH14 : (point_in_bound (Znth i pts_sorted inhabitant) )) (PreH15 : (andrew_lower_scan_inv pts_sorted lower i k )) (PreH16 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (lower)))) (andrew_lower_cont (pts_sorted) (i)) X )) (PreH17 : ((((@Zlength Point) (pts_sorted)) <= i) -> ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((k - 1 )) (((@Zlength Point) (lower))) (lower)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (k) (lower))) ((((@Zlength Point) (pts_sorted)) - 1 ))) X ))),
  (PointArray.seg hull 0 k lower )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  (PointArray.full pts n pts_sorted )
  **  (PointArray.undef_seg hull k (2 * n ) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition andrew_build_from_sorted_safety_wit_11 :=
forall (pts_l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pts: Z) (n: Z) (hull: Z) (pts_sorted: (@list Point)) (lower: (@list Point)) (i: Z) (k: Z)  `(Inhabited Point) (PreH1 : (k >= 2)) (PreH2 : (0 <= i)) (PreH3 : (i < n)) (PreH4 : (0 <= k)) (PreH5 : (k <= i)) (PreH6 : ((0 < i) -> (1 <= k))) (PreH7 : (2 <= n)) (PreH8 : (n <= 50000)) (PreH9 : (((@Zlength Point) (pts_l)) = n)) (PreH10 : (((@Zlength Point) (pts_sorted)) = n)) (PreH11 : (points_in_bound pts_sorted )) (PreH12 : (point_permutation pts_l pts_sorted )) (PreH13 : (point_xy_sorted pts_sorted )) (PreH14 : (point_in_bound (Znth i pts_sorted inhabitant) )) (PreH15 : (andrew_lower_scan_inv pts_sorted lower i k )) (PreH16 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (lower)))) (andrew_lower_cont (pts_sorted) (i)) X )) (PreH17 : ((((@Zlength Point) (pts_sorted)) <= i) -> ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((k - 1 )) (((@Zlength Point) (lower))) (lower)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (k) (lower))) ((((@Zlength Point) (pts_sorted)) - 1 ))) X ))),
  (PointArray.seg hull 0 k lower )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  (PointArray.full pts n pts_sorted )
  **  (PointArray.undef_seg hull k (2 * n ) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition andrew_build_from_sorted_safety_wit_12 :=
forall (pts_l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pts: Z) (n: Z) (hull: Z) (pts_sorted: (@list Point)) (lower: (@list Point)) (i: Z) (k: Z) (retval: Z)  `(Inhabited Point) (PreH1 : (retval = (point_cross_by_value ((point_x ((Znth ((k - 2 ) - 0 ) lower inhabitant)))) ((point_y ((Znth ((k - 2 ) - 0 ) lower inhabitant)))) ((point_x ((Znth ((k - 1 ) - 0 ) lower inhabitant)))) ((point_y ((Znth ((k - 1 ) - 0 ) lower inhabitant)))) ((point_x ((Znth i pts_sorted inhabitant)))) ((point_y ((Znth i pts_sorted inhabitant))))))) (PreH2 : (k >= 2)) (PreH3 : (0 <= i)) (PreH4 : (i < n)) (PreH5 : (0 <= k)) (PreH6 : (k <= i)) (PreH7 : ((0 < i) -> (1 <= k))) (PreH8 : (2 <= n)) (PreH9 : (n <= 50000)) (PreH10 : (((@Zlength Point) (pts_l)) = n)) (PreH11 : (((@Zlength Point) (pts_sorted)) = n)) (PreH12 : (points_in_bound pts_sorted )) (PreH13 : (point_permutation pts_l pts_sorted )) (PreH14 : (point_xy_sorted pts_sorted )) (PreH15 : (point_in_bound (Znth i pts_sorted inhabitant) )) (PreH16 : (andrew_lower_scan_inv pts_sorted lower i k )) (PreH17 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (lower)))) (andrew_lower_cont (pts_sorted) (i)) X )) (PreH18 : ((((@Zlength Point) (pts_sorted)) <= i) -> ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((k - 1 )) (((@Zlength Point) (lower))) (lower)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (k) (lower))) ((((@Zlength Point) (pts_sorted)) - 1 ))) X ))),
  (PointArray.full pts n pts_sorted )
  **  (PointArray.seg hull 0 k lower )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  (PointArray.undef_seg hull k (2 * n ) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition andrew_build_from_sorted_safety_wit_13 :=
forall (pts_l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pts: Z) (n: Z) (hull: Z) (pts_sorted: (@list Point)) (lower: (@list Point)) (i: Z) (k: Z) (retval: Z)  `(Inhabited Point) (PreH1 : (retval <= 0)) (PreH2 : (retval = (point_cross_by_value ((point_x ((Znth ((k - 2 ) - 0 ) lower inhabitant)))) ((point_y ((Znth ((k - 2 ) - 0 ) lower inhabitant)))) ((point_x ((Znth ((k - 1 ) - 0 ) lower inhabitant)))) ((point_y ((Znth ((k - 1 ) - 0 ) lower inhabitant)))) ((point_x ((Znth i pts_sorted inhabitant)))) ((point_y ((Znth i pts_sorted inhabitant))))))) (PreH3 : (k >= 2)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (0 <= k)) (PreH7 : (k <= i)) (PreH8 : ((0 < i) -> (1 <= k))) (PreH9 : (2 <= n)) (PreH10 : (n <= 50000)) (PreH11 : (((@Zlength Point) (pts_l)) = n)) (PreH12 : (((@Zlength Point) (pts_sorted)) = n)) (PreH13 : (points_in_bound pts_sorted )) (PreH14 : (point_permutation pts_l pts_sorted )) (PreH15 : (point_xy_sorted pts_sorted )) (PreH16 : (point_in_bound (Znth i pts_sorted inhabitant) )) (PreH17 : (andrew_lower_scan_inv pts_sorted lower i k )) (PreH18 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (lower)))) (andrew_lower_cont (pts_sorted) (i)) X )) (PreH19 : ((((@Zlength Point) (pts_sorted)) <= i) -> ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((k - 1 )) (((@Zlength Point) (lower))) (lower)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (k) (lower))) ((((@Zlength Point) (pts_sorted)) - 1 ))) X ))),
  (PointArray.full pts n pts_sorted )
  **  (PointArray.seg hull 0 k lower )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  (PointArray.undef_seg hull k (2 * n ) )
|--
  “ ((k - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k - 1 )) ”
.

Definition andrew_build_from_sorted_safety_wit_14 :=
forall (pts_l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pts: Z) (n: Z) (hull: Z) (pts_sorted: (@list Point)) (lower: (@list Point)) (i: Z) (k: Z) (retval: Z)  `(Inhabited Point) (PreH1 : (retval <= 0)) (PreH2 : (retval = (point_cross_by_value ((point_x ((Znth ((k - 2 ) - 0 ) lower inhabitant)))) ((point_y ((Znth ((k - 2 ) - 0 ) lower inhabitant)))) ((point_x ((Znth ((k - 1 ) - 0 ) lower inhabitant)))) ((point_y ((Znth ((k - 1 ) - 0 ) lower inhabitant)))) ((point_x ((Znth i pts_sorted inhabitant)))) ((point_y ((Znth i pts_sorted inhabitant))))))) (PreH3 : (k >= 2)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (0 <= k)) (PreH7 : (k <= i)) (PreH8 : ((0 < i) -> (1 <= k))) (PreH9 : (2 <= n)) (PreH10 : (n <= 50000)) (PreH11 : (((@Zlength Point) (pts_l)) = n)) (PreH12 : (((@Zlength Point) (pts_sorted)) = n)) (PreH13 : (points_in_bound pts_sorted )) (PreH14 : (point_permutation pts_l pts_sorted )) (PreH15 : (point_xy_sorted pts_sorted )) (PreH16 : (point_in_bound (Znth i pts_sorted inhabitant) )) (PreH17 : (andrew_lower_scan_inv pts_sorted lower i k )) (PreH18 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (lower)))) (andrew_lower_cont (pts_sorted) (i)) X )) (PreH19 : ((((@Zlength Point) (pts_sorted)) <= i) -> ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((k - 1 )) (((@Zlength Point) (lower))) (lower)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (k) (lower))) ((((@Zlength Point) (pts_sorted)) - 1 ))) X ))),
  (PointArray.full pts n pts_sorted )
  **  (PointArray.seg hull 0 k lower )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  (PointArray.undef_seg hull k (2 * n ) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition andrew_build_from_sorted_safety_wit_15 :=
forall (pts_l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pts: Z) (n: Z) (hull: Z) (pts_sorted: (@list Point)) (lower: (@list Point)) (i: Z) (k: Z)  `(Inhabited Point) (PreH1 : (k < 2)) (PreH2 : (0 <= i)) (PreH3 : (i < n)) (PreH4 : (0 <= k)) (PreH5 : (k <= i)) (PreH6 : ((0 < i) -> (1 <= k))) (PreH7 : (2 <= n)) (PreH8 : (n <= 50000)) (PreH9 : (((@Zlength Point) (pts_l)) = n)) (PreH10 : (((@Zlength Point) (pts_sorted)) = n)) (PreH11 : (points_in_bound pts_sorted )) (PreH12 : (point_permutation pts_l pts_sorted )) (PreH13 : (point_xy_sorted pts_sorted )) (PreH14 : (point_in_bound (Znth i pts_sorted inhabitant) )) (PreH15 : (andrew_lower_scan_inv pts_sorted lower i k )) (PreH16 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (lower)))) (andrew_lower_cont (pts_sorted) (i)) X )) (PreH17 : ((((@Zlength Point) (pts_sorted)) <= i) -> ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((k - 1 )) (((@Zlength Point) (lower))) (lower)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (k) (lower))) ((((@Zlength Point) (pts_sorted)) - 1 ))) X ))),
  (PointArray.full pts n pts_sorted )
  **  ((&(((hull + (k * sizeof( "Point" ))))  # "Point" ->ₛ "x")) # Int  |-> (point_x ((Znth i pts_sorted inhabitant))))
  **  (PointArray.undef_seg hull (k + 1 ) (2 * n ) )
  **  ((&(((hull + (k * sizeof( "Point" ))))  # "Point" ->ₛ "y")) # Int  |-> (point_y ((Znth i pts_sorted inhabitant))))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  (PointArray.seg hull 0 k lower )
|--
  “ ((k + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition andrew_build_from_sorted_safety_wit_16 :=
forall (pts_l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pts: Z) (n: Z) (hull: Z) (pts_sorted: (@list Point)) (lower: (@list Point)) (i: Z) (k: Z)  `(Inhabited Point) (PreH1 : (k < 2)) (PreH2 : (0 <= i)) (PreH3 : (i < n)) (PreH4 : (0 <= k)) (PreH5 : (k <= i)) (PreH6 : ((0 < i) -> (1 <= k))) (PreH7 : (2 <= n)) (PreH8 : (n <= 50000)) (PreH9 : (((@Zlength Point) (pts_l)) = n)) (PreH10 : (((@Zlength Point) (pts_sorted)) = n)) (PreH11 : (points_in_bound pts_sorted )) (PreH12 : (point_permutation pts_l pts_sorted )) (PreH13 : (point_xy_sorted pts_sorted )) (PreH14 : (point_in_bound (Znth i pts_sorted inhabitant) )) (PreH15 : (andrew_lower_scan_inv pts_sorted lower i k )) (PreH16 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (lower)))) (andrew_lower_cont (pts_sorted) (i)) X )) (PreH17 : ((((@Zlength Point) (pts_sorted)) <= i) -> ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((k - 1 )) (((@Zlength Point) (lower))) (lower)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (k) (lower))) ((((@Zlength Point) (pts_sorted)) - 1 ))) X ))),
  (PointArray.full pts n pts_sorted )
  **  ((&(((hull + (k * sizeof( "Point" ))))  # "Point" ->ₛ "x")) # Int  |-> (point_x ((Znth i pts_sorted inhabitant))))
  **  (PointArray.undef_seg hull (k + 1 ) (2 * n ) )
  **  ((&(((hull + (k * sizeof( "Point" ))))  # "Point" ->ₛ "y")) # Int  |-> (point_y ((Znth i pts_sorted inhabitant))))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  (PointArray.seg hull 0 k lower )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition andrew_build_from_sorted_safety_wit_17 :=
forall (pts_l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pts: Z) (n: Z) (hull: Z) (pts_sorted: (@list Point)) (lower: (@list Point)) (i: Z) (k: Z) (retval: Z)  `(Inhabited Point) (PreH1 : (retval > 0)) (PreH2 : (retval = (point_cross_by_value ((point_x ((Znth ((k - 2 ) - 0 ) lower inhabitant)))) ((point_y ((Znth ((k - 2 ) - 0 ) lower inhabitant)))) ((point_x ((Znth ((k - 1 ) - 0 ) lower inhabitant)))) ((point_y ((Znth ((k - 1 ) - 0 ) lower inhabitant)))) ((point_x ((Znth i pts_sorted inhabitant)))) ((point_y ((Znth i pts_sorted inhabitant))))))) (PreH3 : (k >= 2)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (0 <= k)) (PreH7 : (k <= i)) (PreH8 : ((0 < i) -> (1 <= k))) (PreH9 : (2 <= n)) (PreH10 : (n <= 50000)) (PreH11 : (((@Zlength Point) (pts_l)) = n)) (PreH12 : (((@Zlength Point) (pts_sorted)) = n)) (PreH13 : (points_in_bound pts_sorted )) (PreH14 : (point_permutation pts_l pts_sorted )) (PreH15 : (point_xy_sorted pts_sorted )) (PreH16 : (point_in_bound (Znth i pts_sorted inhabitant) )) (PreH17 : (andrew_lower_scan_inv pts_sorted lower i k )) (PreH18 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (lower)))) (andrew_lower_cont (pts_sorted) (i)) X )) (PreH19 : ((((@Zlength Point) (pts_sorted)) <= i) -> ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((k - 1 )) (((@Zlength Point) (lower))) (lower)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (k) (lower))) ((((@Zlength Point) (pts_sorted)) - 1 ))) X ))),
  (PointArray.full pts n pts_sorted )
  **  ((&(((hull + (k * sizeof( "Point" ))))  # "Point" ->ₛ "x")) # Int  |-> (point_x ((Znth i pts_sorted inhabitant))))
  **  (PointArray.undef_seg hull (k + 1 ) (2 * n ) )
  **  ((&(((hull + (k * sizeof( "Point" ))))  # "Point" ->ₛ "y")) # Int  |-> (point_y ((Znth i pts_sorted inhabitant))))
  **  (PointArray.seg hull 0 k lower )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
|--
  “ ((k + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition andrew_build_from_sorted_safety_wit_18 :=
forall (pts_l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pts: Z) (n: Z) (hull: Z) (pts_sorted: (@list Point)) (lower: (@list Point)) (i: Z) (k: Z) (retval: Z)  `(Inhabited Point) (PreH1 : (retval > 0)) (PreH2 : (retval = (point_cross_by_value ((point_x ((Znth ((k - 2 ) - 0 ) lower inhabitant)))) ((point_y ((Znth ((k - 2 ) - 0 ) lower inhabitant)))) ((point_x ((Znth ((k - 1 ) - 0 ) lower inhabitant)))) ((point_y ((Znth ((k - 1 ) - 0 ) lower inhabitant)))) ((point_x ((Znth i pts_sorted inhabitant)))) ((point_y ((Znth i pts_sorted inhabitant))))))) (PreH3 : (k >= 2)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (0 <= k)) (PreH7 : (k <= i)) (PreH8 : ((0 < i) -> (1 <= k))) (PreH9 : (2 <= n)) (PreH10 : (n <= 50000)) (PreH11 : (((@Zlength Point) (pts_l)) = n)) (PreH12 : (((@Zlength Point) (pts_sorted)) = n)) (PreH13 : (points_in_bound pts_sorted )) (PreH14 : (point_permutation pts_l pts_sorted )) (PreH15 : (point_xy_sorted pts_sorted )) (PreH16 : (point_in_bound (Znth i pts_sorted inhabitant) )) (PreH17 : (andrew_lower_scan_inv pts_sorted lower i k )) (PreH18 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (lower)))) (andrew_lower_cont (pts_sorted) (i)) X )) (PreH19 : ((((@Zlength Point) (pts_sorted)) <= i) -> ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((k - 1 )) (((@Zlength Point) (lower))) (lower)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (k) (lower))) ((((@Zlength Point) (pts_sorted)) - 1 ))) X ))),
  (PointArray.full pts n pts_sorted )
  **  ((&(((hull + (k * sizeof( "Point" ))))  # "Point" ->ₛ "x")) # Int  |-> (point_x ((Znth i pts_sorted inhabitant))))
  **  (PointArray.undef_seg hull (k + 1 ) (2 * n ) )
  **  ((&(((hull + (k * sizeof( "Point" ))))  # "Point" ->ₛ "y")) # Int  |-> (point_y ((Znth i pts_sorted inhabitant))))
  **  (PointArray.seg hull 0 k lower )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition andrew_build_from_sorted_safety_wit_19 :=
forall (pts_l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pts: Z) (n: Z) (hull: Z) (pts_sorted: (@list Point)) (lower: (@list Point)) (i: Z) (k: Z)  `(Inhabited Point) (PreH1 : (k < 2)) (PreH2 : (0 <= i)) (PreH3 : (i < n)) (PreH4 : (0 <= k)) (PreH5 : (k <= i)) (PreH6 : ((0 < i) -> (1 <= k))) (PreH7 : (2 <= n)) (PreH8 : (n <= 50000)) (PreH9 : (((@Zlength Point) (pts_l)) = n)) (PreH10 : (((@Zlength Point) (pts_sorted)) = n)) (PreH11 : (points_in_bound pts_sorted )) (PreH12 : (point_permutation pts_l pts_sorted )) (PreH13 : (point_xy_sorted pts_sorted )) (PreH14 : (point_in_bound (Znth i pts_sorted inhabitant) )) (PreH15 : (andrew_lower_scan_inv pts_sorted lower i k )) (PreH16 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (lower)))) (andrew_lower_cont (pts_sorted) (i)) X )) (PreH17 : ((((@Zlength Point) (pts_sorted)) <= i) -> ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((k - 1 )) (((@Zlength Point) (lower))) (lower)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (k) (lower))) ((((@Zlength Point) (pts_sorted)) - 1 ))) X ))),
  (PointArray.full pts n pts_sorted )
  **  ((&(((hull + (k * sizeof( "Point" ))))  # "Point" ->ₛ "x")) # Int  |-> (point_x ((Znth i pts_sorted inhabitant))))
  **  (PointArray.undef_seg hull (k + 1 ) (2 * n ) )
  **  ((&(((hull + (k * sizeof( "Point" ))))  # "Point" ->ₛ "y")) # Int  |-> (point_y ((Znth i pts_sorted inhabitant))))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> (k + 1 ))
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  (PointArray.seg hull 0 k lower )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition andrew_build_from_sorted_safety_wit_20 :=
forall (pts_l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pts: Z) (n: Z) (hull: Z) (pts_sorted: (@list Point)) (lower: (@list Point)) (i: Z) (k: Z)  `(Inhabited Point) (PreH1 : (k < 2)) (PreH2 : (0 <= i)) (PreH3 : (i < n)) (PreH4 : (0 <= k)) (PreH5 : (k <= i)) (PreH6 : ((0 < i) -> (1 <= k))) (PreH7 : (2 <= n)) (PreH8 : (n <= 50000)) (PreH9 : (((@Zlength Point) (pts_l)) = n)) (PreH10 : (((@Zlength Point) (pts_sorted)) = n)) (PreH11 : (points_in_bound pts_sorted )) (PreH12 : (point_permutation pts_l pts_sorted )) (PreH13 : (point_xy_sorted pts_sorted )) (PreH14 : (point_in_bound (Znth i pts_sorted inhabitant) )) (PreH15 : (andrew_lower_scan_inv pts_sorted lower i k )) (PreH16 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (lower)))) (andrew_lower_cont (pts_sorted) (i)) X )) (PreH17 : ((((@Zlength Point) (pts_sorted)) <= i) -> ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((k - 1 )) (((@Zlength Point) (lower))) (lower)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (k) (lower))) ((((@Zlength Point) (pts_sorted)) - 1 ))) X ))),
  (PointArray.full pts n pts_sorted )
  **  ((&(((hull + (k * sizeof( "Point" ))))  # "Point" ->ₛ "x")) # Int  |-> (point_x ((Znth i pts_sorted inhabitant))))
  **  (PointArray.undef_seg hull (k + 1 ) (2 * n ) )
  **  ((&(((hull + (k * sizeof( "Point" ))))  # "Point" ->ₛ "y")) # Int  |-> (point_y ((Znth i pts_sorted inhabitant))))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> (k + 1 ))
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  (PointArray.seg hull 0 k lower )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition andrew_build_from_sorted_safety_wit_21 :=
forall (pts_l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pts: Z) (n: Z) (hull: Z) (pts_sorted: (@list Point)) (lower: (@list Point)) (i: Z) (k: Z) (retval: Z)  `(Inhabited Point) (PreH1 : (retval > 0)) (PreH2 : (retval = (point_cross_by_value ((point_x ((Znth ((k - 2 ) - 0 ) lower inhabitant)))) ((point_y ((Znth ((k - 2 ) - 0 ) lower inhabitant)))) ((point_x ((Znth ((k - 1 ) - 0 ) lower inhabitant)))) ((point_y ((Znth ((k - 1 ) - 0 ) lower inhabitant)))) ((point_x ((Znth i pts_sorted inhabitant)))) ((point_y ((Znth i pts_sorted inhabitant))))))) (PreH3 : (k >= 2)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (0 <= k)) (PreH7 : (k <= i)) (PreH8 : ((0 < i) -> (1 <= k))) (PreH9 : (2 <= n)) (PreH10 : (n <= 50000)) (PreH11 : (((@Zlength Point) (pts_l)) = n)) (PreH12 : (((@Zlength Point) (pts_sorted)) = n)) (PreH13 : (points_in_bound pts_sorted )) (PreH14 : (point_permutation pts_l pts_sorted )) (PreH15 : (point_xy_sorted pts_sorted )) (PreH16 : (point_in_bound (Znth i pts_sorted inhabitant) )) (PreH17 : (andrew_lower_scan_inv pts_sorted lower i k )) (PreH18 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (lower)))) (andrew_lower_cont (pts_sorted) (i)) X )) (PreH19 : ((((@Zlength Point) (pts_sorted)) <= i) -> ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((k - 1 )) (((@Zlength Point) (lower))) (lower)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (k) (lower))) ((((@Zlength Point) (pts_sorted)) - 1 ))) X ))),
  (PointArray.full pts n pts_sorted )
  **  ((&(((hull + (k * sizeof( "Point" ))))  # "Point" ->ₛ "x")) # Int  |-> (point_x ((Znth i pts_sorted inhabitant))))
  **  (PointArray.undef_seg hull (k + 1 ) (2 * n ) )
  **  ((&(((hull + (k * sizeof( "Point" ))))  # "Point" ->ₛ "y")) # Int  |-> (point_y ((Znth i pts_sorted inhabitant))))
  **  (PointArray.seg hull 0 k lower )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> (k + 1 ))
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition andrew_build_from_sorted_safety_wit_22 :=
forall (pts_l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pts: Z) (n: Z) (hull: Z) (pts_sorted: (@list Point)) (lower: (@list Point)) (i: Z) (k: Z) (retval: Z)  `(Inhabited Point) (PreH1 : (retval > 0)) (PreH2 : (retval = (point_cross_by_value ((point_x ((Znth ((k - 2 ) - 0 ) lower inhabitant)))) ((point_y ((Znth ((k - 2 ) - 0 ) lower inhabitant)))) ((point_x ((Znth ((k - 1 ) - 0 ) lower inhabitant)))) ((point_y ((Znth ((k - 1 ) - 0 ) lower inhabitant)))) ((point_x ((Znth i pts_sorted inhabitant)))) ((point_y ((Znth i pts_sorted inhabitant))))))) (PreH3 : (k >= 2)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (0 <= k)) (PreH7 : (k <= i)) (PreH8 : ((0 < i) -> (1 <= k))) (PreH9 : (2 <= n)) (PreH10 : (n <= 50000)) (PreH11 : (((@Zlength Point) (pts_l)) = n)) (PreH12 : (((@Zlength Point) (pts_sorted)) = n)) (PreH13 : (points_in_bound pts_sorted )) (PreH14 : (point_permutation pts_l pts_sorted )) (PreH15 : (point_xy_sorted pts_sorted )) (PreH16 : (point_in_bound (Znth i pts_sorted inhabitant) )) (PreH17 : (andrew_lower_scan_inv pts_sorted lower i k )) (PreH18 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (lower)))) (andrew_lower_cont (pts_sorted) (i)) X )) (PreH19 : ((((@Zlength Point) (pts_sorted)) <= i) -> ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((k - 1 )) (((@Zlength Point) (lower))) (lower)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (k) (lower))) ((((@Zlength Point) (pts_sorted)) - 1 ))) X ))),
  (PointArray.full pts n pts_sorted )
  **  ((&(((hull + (k * sizeof( "Point" ))))  # "Point" ->ₛ "x")) # Int  |-> (point_x ((Znth i pts_sorted inhabitant))))
  **  (PointArray.undef_seg hull (k + 1 ) (2 * n ) )
  **  ((&(((hull + (k * sizeof( "Point" ))))  # "Point" ->ₛ "y")) # Int  |-> (point_y ((Znth i pts_sorted inhabitant))))
  **  (PointArray.seg hull 0 k lower )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> (k + 1 ))
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition andrew_build_from_sorted_safety_wit_23 :=
forall (pts_l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pts: Z) (n: Z) (hull: Z) (pts_sorted: (@list Point)) (lower: (@list Point)) (i: Z) (k: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= k)) (PreH5 : (k <= i)) (PreH6 : ((0 < i) -> (1 <= k))) (PreH7 : (2 <= n)) (PreH8 : (n <= 50000)) (PreH9 : (((@Zlength Point) (pts_l)) = n)) (PreH10 : (((@Zlength Point) (pts_sorted)) = n)) (PreH11 : (points_in_bound pts_sorted )) (PreH12 : (point_permutation pts_l pts_sorted )) (PreH13 : (point_xy_sorted pts_sorted )) (PreH14 : (andrew_lower_scan_inv pts_sorted lower i k )) (PreH15 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (lower)))) (andrew_lower_cont (pts_sorted) (i)) X )) (PreH16 : ((((@Zlength Point) (pts_sorted)) <= i) -> ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((k - 1 )) (((@Zlength Point) (lower))) (lower)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (k) (lower))) ((((@Zlength Point) (pts_sorted)) - 1 ))) X ))),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "lower_n" ) )) # Int  |-> k)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  (PointArray.full pts n pts_sorted )
  **  (PointArray.seg hull 0 k lower )
  **  (PointArray.undef_seg hull k (2 * n ) )
|--
  “ ((n - 2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n - 2 )) ”
.

Definition andrew_build_from_sorted_safety_wit_24 :=
forall (pts_l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pts: Z) (n: Z) (hull: Z) (pts_sorted: (@list Point)) (lower: (@list Point)) (i: Z) (k: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= k)) (PreH5 : (k <= i)) (PreH6 : ((0 < i) -> (1 <= k))) (PreH7 : (2 <= n)) (PreH8 : (n <= 50000)) (PreH9 : (((@Zlength Point) (pts_l)) = n)) (PreH10 : (((@Zlength Point) (pts_sorted)) = n)) (PreH11 : (points_in_bound pts_sorted )) (PreH12 : (point_permutation pts_l pts_sorted )) (PreH13 : (point_xy_sorted pts_sorted )) (PreH14 : (andrew_lower_scan_inv pts_sorted lower i k )) (PreH15 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (lower)))) (andrew_lower_cont (pts_sorted) (i)) X )) (PreH16 : ((((@Zlength Point) (pts_sorted)) <= i) -> ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((k - 1 )) (((@Zlength Point) (lower))) (lower)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (k) (lower))) ((((@Zlength Point) (pts_sorted)) - 1 ))) X ))),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "lower_n" ) )) # Int  |-> k)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  (PointArray.full pts n pts_sorted )
  **  (PointArray.seg hull 0 k lower )
  **  (PointArray.undef_seg hull k (2 * n ) )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition andrew_build_from_sorted_safety_wit_25 :=
forall (pts_l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pts: Z) (n: Z) (hull: Z) (pts_sorted: (@list Point)) (hull_cur: (@list Point)) (i: Z) (lower_n: Z) (k: Z)  (PreH1 : (0 <= (i + 1 ))) (PreH2 : ((i + 1 ) <= (n - 1 ))) (PreH3 : (2 <= lower_n)) (PreH4 : (lower_n <= k)) (PreH5 : (k <= (2 * n ))) (PreH6 : (2 <= n)) (PreH7 : (n <= 50000)) (PreH8 : (((@Zlength Point) (pts_l)) = n)) (PreH9 : (((@Zlength Point) (pts_sorted)) = n)) (PreH10 : (points_in_bound pts_sorted )) (PreH11 : (point_permutation pts_l pts_sorted )) (PreH12 : (point_xy_sorted pts_sorted )) (PreH13 : (andrew_upper_scan_inv pts_sorted hull_cur (i + 1 ) k lower_n )) (PreH14 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((lower_n - 1 )) (((@Zlength Point) (hull_cur))) (hull_cur)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (lower_n) (hull_cur))) ((i + 1 ))) X )),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "lower_n" ) )) # Int  |-> lower_n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  (PointArray.full pts n pts_sorted )
  **  (PointArray.seg hull 0 k hull_cur )
  **  (PointArray.undef_seg hull k (2 * n ) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition andrew_build_from_sorted_safety_wit_26 :=
forall (pts_l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pts: Z) (n: Z) (hull: Z) (pts_sorted: (@list Point)) (hull_cur: (@list Point)) (i: Z) (lower_n: Z) (k: Z)  `(Inhabited Point) (PreH1 : (k > lower_n)) (PreH2 : (0 <= i)) (PreH3 : (i <= (n - 2 ))) (PreH4 : (2 <= lower_n)) (PreH5 : (lower_n <= k)) (PreH6 : (k < (2 * n ))) (PreH7 : (2 <= n)) (PreH8 : (n <= 50000)) (PreH9 : (((@Zlength Point) (pts_l)) = n)) (PreH10 : (((@Zlength Point) (pts_sorted)) = n)) (PreH11 : (points_in_bound pts_sorted )) (PreH12 : (point_permutation pts_l pts_sorted )) (PreH13 : (point_xy_sorted pts_sorted )) (PreH14 : (point_in_bound (Znth i pts_sorted inhabitant) )) (PreH15 : (andrew_upper_scan_inv pts_sorted hull_cur (i + 1 ) k lower_n )) (PreH16 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((lower_n - 1 )) (((@Zlength Point) (hull_cur))) (hull_cur)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (lower_n) (hull_cur))) ((i + 1 ))) X )),
  (PointArray.seg hull 0 k hull_cur )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "lower_n" ) )) # Int  |-> lower_n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  (PointArray.full pts n pts_sorted )
  **  (PointArray.undef_seg hull k (2 * n ) )
|--
  “ ((k - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k - 1 )) ”
.

Definition andrew_build_from_sorted_safety_wit_27 :=
forall (pts_l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pts: Z) (n: Z) (hull: Z) (pts_sorted: (@list Point)) (hull_cur: (@list Point)) (i: Z) (lower_n: Z) (k: Z)  `(Inhabited Point) (PreH1 : (k > lower_n)) (PreH2 : (0 <= i)) (PreH3 : (i <= (n - 2 ))) (PreH4 : (2 <= lower_n)) (PreH5 : (lower_n <= k)) (PreH6 : (k < (2 * n ))) (PreH7 : (2 <= n)) (PreH8 : (n <= 50000)) (PreH9 : (((@Zlength Point) (pts_l)) = n)) (PreH10 : (((@Zlength Point) (pts_sorted)) = n)) (PreH11 : (points_in_bound pts_sorted )) (PreH12 : (point_permutation pts_l pts_sorted )) (PreH13 : (point_xy_sorted pts_sorted )) (PreH14 : (point_in_bound (Znth i pts_sorted inhabitant) )) (PreH15 : (andrew_upper_scan_inv pts_sorted hull_cur (i + 1 ) k lower_n )) (PreH16 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((lower_n - 1 )) (((@Zlength Point) (hull_cur))) (hull_cur)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (lower_n) (hull_cur))) ((i + 1 ))) X )),
  (PointArray.seg hull 0 k hull_cur )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "lower_n" ) )) # Int  |-> lower_n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  (PointArray.full pts n pts_sorted )
  **  (PointArray.undef_seg hull k (2 * n ) )
|--
  “ ((k - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k - 1 )) ”
.

Definition andrew_build_from_sorted_safety_wit_28 :=
forall (pts_l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pts: Z) (n: Z) (hull: Z) (pts_sorted: (@list Point)) (hull_cur: (@list Point)) (i: Z) (lower_n: Z) (k: Z)  `(Inhabited Point) (PreH1 : (k > lower_n)) (PreH2 : (0 <= i)) (PreH3 : (i <= (n - 2 ))) (PreH4 : (2 <= lower_n)) (PreH5 : (lower_n <= k)) (PreH6 : (k < (2 * n ))) (PreH7 : (2 <= n)) (PreH8 : (n <= 50000)) (PreH9 : (((@Zlength Point) (pts_l)) = n)) (PreH10 : (((@Zlength Point) (pts_sorted)) = n)) (PreH11 : (points_in_bound pts_sorted )) (PreH12 : (point_permutation pts_l pts_sorted )) (PreH13 : (point_xy_sorted pts_sorted )) (PreH14 : (point_in_bound (Znth i pts_sorted inhabitant) )) (PreH15 : (andrew_upper_scan_inv pts_sorted hull_cur (i + 1 ) k lower_n )) (PreH16 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((lower_n - 1 )) (((@Zlength Point) (hull_cur))) (hull_cur)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (lower_n) (hull_cur))) ((i + 1 ))) X )),
  (PointArray.seg hull 0 k hull_cur )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "lower_n" ) )) # Int  |-> lower_n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  (PointArray.full pts n pts_sorted )
  **  (PointArray.undef_seg hull k (2 * n ) )
|--
  “ ((k - 2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k - 2 )) ”
.

Definition andrew_build_from_sorted_safety_wit_29 :=
forall (pts_l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pts: Z) (n: Z) (hull: Z) (pts_sorted: (@list Point)) (hull_cur: (@list Point)) (i: Z) (lower_n: Z) (k: Z)  `(Inhabited Point) (PreH1 : (k > lower_n)) (PreH2 : (0 <= i)) (PreH3 : (i <= (n - 2 ))) (PreH4 : (2 <= lower_n)) (PreH5 : (lower_n <= k)) (PreH6 : (k < (2 * n ))) (PreH7 : (2 <= n)) (PreH8 : (n <= 50000)) (PreH9 : (((@Zlength Point) (pts_l)) = n)) (PreH10 : (((@Zlength Point) (pts_sorted)) = n)) (PreH11 : (points_in_bound pts_sorted )) (PreH12 : (point_permutation pts_l pts_sorted )) (PreH13 : (point_xy_sorted pts_sorted )) (PreH14 : (point_in_bound (Znth i pts_sorted inhabitant) )) (PreH15 : (andrew_upper_scan_inv pts_sorted hull_cur (i + 1 ) k lower_n )) (PreH16 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((lower_n - 1 )) (((@Zlength Point) (hull_cur))) (hull_cur)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (lower_n) (hull_cur))) ((i + 1 ))) X )),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "lower_n" ) )) # Int  |-> lower_n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  (PointArray.full pts n pts_sorted )
  **  (PointArray.seg hull 0 k hull_cur )
  **  (PointArray.undef_seg hull k (2 * n ) )
|--
  “ ((k - 2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k - 2 )) ”
.

Definition andrew_build_from_sorted_safety_wit_30 :=
forall (pts_l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pts: Z) (n: Z) (hull: Z) (pts_sorted: (@list Point)) (hull_cur: (@list Point)) (i: Z) (lower_n: Z) (k: Z)  `(Inhabited Point) (PreH1 : (k > lower_n)) (PreH2 : (0 <= i)) (PreH3 : (i <= (n - 2 ))) (PreH4 : (2 <= lower_n)) (PreH5 : (lower_n <= k)) (PreH6 : (k < (2 * n ))) (PreH7 : (2 <= n)) (PreH8 : (n <= 50000)) (PreH9 : (((@Zlength Point) (pts_l)) = n)) (PreH10 : (((@Zlength Point) (pts_sorted)) = n)) (PreH11 : (points_in_bound pts_sorted )) (PreH12 : (point_permutation pts_l pts_sorted )) (PreH13 : (point_xy_sorted pts_sorted )) (PreH14 : (point_in_bound (Znth i pts_sorted inhabitant) )) (PreH15 : (andrew_upper_scan_inv pts_sorted hull_cur (i + 1 ) k lower_n )) (PreH16 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((lower_n - 1 )) (((@Zlength Point) (hull_cur))) (hull_cur)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (lower_n) (hull_cur))) ((i + 1 ))) X )),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "lower_n" ) )) # Int  |-> lower_n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  (PointArray.full pts n pts_sorted )
  **  (PointArray.seg hull 0 k hull_cur )
  **  (PointArray.undef_seg hull k (2 * n ) )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition andrew_build_from_sorted_safety_wit_31 :=
forall (pts_l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pts: Z) (n: Z) (hull: Z) (pts_sorted: (@list Point)) (hull_cur: (@list Point)) (i: Z) (lower_n: Z) (k: Z)  `(Inhabited Point) (PreH1 : (k > lower_n)) (PreH2 : (0 <= i)) (PreH3 : (i <= (n - 2 ))) (PreH4 : (2 <= lower_n)) (PreH5 : (lower_n <= k)) (PreH6 : (k < (2 * n ))) (PreH7 : (2 <= n)) (PreH8 : (n <= 50000)) (PreH9 : (((@Zlength Point) (pts_l)) = n)) (PreH10 : (((@Zlength Point) (pts_sorted)) = n)) (PreH11 : (points_in_bound pts_sorted )) (PreH12 : (point_permutation pts_l pts_sorted )) (PreH13 : (point_xy_sorted pts_sorted )) (PreH14 : (point_in_bound (Znth i pts_sorted inhabitant) )) (PreH15 : (andrew_upper_scan_inv pts_sorted hull_cur (i + 1 ) k lower_n )) (PreH16 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((lower_n - 1 )) (((@Zlength Point) (hull_cur))) (hull_cur)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (lower_n) (hull_cur))) ((i + 1 ))) X )),
  (PointArray.seg hull 0 k hull_cur )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "lower_n" ) )) # Int  |-> lower_n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  (PointArray.full pts n pts_sorted )
  **  (PointArray.undef_seg hull k (2 * n ) )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition andrew_build_from_sorted_safety_wit_32 :=
forall (pts_l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pts: Z) (n: Z) (hull: Z) (pts_sorted: (@list Point)) (hull_cur: (@list Point)) (i: Z) (lower_n: Z) (k: Z)  `(Inhabited Point) (PreH1 : (k > lower_n)) (PreH2 : (0 <= i)) (PreH3 : (i <= (n - 2 ))) (PreH4 : (2 <= lower_n)) (PreH5 : (lower_n <= k)) (PreH6 : (k < (2 * n ))) (PreH7 : (2 <= n)) (PreH8 : (n <= 50000)) (PreH9 : (((@Zlength Point) (pts_l)) = n)) (PreH10 : (((@Zlength Point) (pts_sorted)) = n)) (PreH11 : (points_in_bound pts_sorted )) (PreH12 : (point_permutation pts_l pts_sorted )) (PreH13 : (point_xy_sorted pts_sorted )) (PreH14 : (point_in_bound (Znth i pts_sorted inhabitant) )) (PreH15 : (andrew_upper_scan_inv pts_sorted hull_cur (i + 1 ) k lower_n )) (PreH16 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((lower_n - 1 )) (((@Zlength Point) (hull_cur))) (hull_cur)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (lower_n) (hull_cur))) ((i + 1 ))) X )),
  (PointArray.seg hull 0 k hull_cur )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "lower_n" ) )) # Int  |-> lower_n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  (PointArray.full pts n pts_sorted )
  **  (PointArray.undef_seg hull k (2 * n ) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition andrew_build_from_sorted_safety_wit_33 :=
forall (pts_l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pts: Z) (n: Z) (hull: Z) (pts_sorted: (@list Point)) (hull_cur: (@list Point)) (i: Z) (lower_n: Z) (k: Z)  `(Inhabited Point) (PreH1 : (k > lower_n)) (PreH2 : (0 <= i)) (PreH3 : (i <= (n - 2 ))) (PreH4 : (2 <= lower_n)) (PreH5 : (lower_n <= k)) (PreH6 : (k < (2 * n ))) (PreH7 : (2 <= n)) (PreH8 : (n <= 50000)) (PreH9 : (((@Zlength Point) (pts_l)) = n)) (PreH10 : (((@Zlength Point) (pts_sorted)) = n)) (PreH11 : (points_in_bound pts_sorted )) (PreH12 : (point_permutation pts_l pts_sorted )) (PreH13 : (point_xy_sorted pts_sorted )) (PreH14 : (point_in_bound (Znth i pts_sorted inhabitant) )) (PreH15 : (andrew_upper_scan_inv pts_sorted hull_cur (i + 1 ) k lower_n )) (PreH16 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((lower_n - 1 )) (((@Zlength Point) (hull_cur))) (hull_cur)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (lower_n) (hull_cur))) ((i + 1 ))) X )),
  (PointArray.seg hull 0 k hull_cur )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "lower_n" ) )) # Int  |-> lower_n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  (PointArray.full pts n pts_sorted )
  **  (PointArray.undef_seg hull k (2 * n ) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition andrew_build_from_sorted_safety_wit_34 :=
forall (pts_l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pts: Z) (n: Z) (hull: Z) (pts_sorted: (@list Point)) (hull_cur: (@list Point)) (i: Z) (lower_n: Z) (k: Z) (retval: Z)  `(Inhabited Point) (PreH1 : (retval = (point_cross_by_value ((point_x ((Znth ((k - 2 ) - 0 ) hull_cur inhabitant)))) ((point_y ((Znth ((k - 2 ) - 0 ) hull_cur inhabitant)))) ((point_x ((Znth ((k - 1 ) - 0 ) hull_cur inhabitant)))) ((point_y ((Znth ((k - 1 ) - 0 ) hull_cur inhabitant)))) ((point_x ((Znth i pts_sorted inhabitant)))) ((point_y ((Znth i pts_sorted inhabitant))))))) (PreH2 : (k > lower_n)) (PreH3 : (0 <= i)) (PreH4 : (i <= (n - 2 ))) (PreH5 : (2 <= lower_n)) (PreH6 : (lower_n <= k)) (PreH7 : (k < (2 * n ))) (PreH8 : (2 <= n)) (PreH9 : (n <= 50000)) (PreH10 : (((@Zlength Point) (pts_l)) = n)) (PreH11 : (((@Zlength Point) (pts_sorted)) = n)) (PreH12 : (points_in_bound pts_sorted )) (PreH13 : (point_permutation pts_l pts_sorted )) (PreH14 : (point_xy_sorted pts_sorted )) (PreH15 : (point_in_bound (Znth i pts_sorted inhabitant) )) (PreH16 : (andrew_upper_scan_inv pts_sorted hull_cur (i + 1 ) k lower_n )) (PreH17 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((lower_n - 1 )) (((@Zlength Point) (hull_cur))) (hull_cur)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (lower_n) (hull_cur))) ((i + 1 ))) X )),
  (PointArray.full pts n pts_sorted )
  **  (PointArray.seg hull 0 k hull_cur )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "lower_n" ) )) # Int  |-> lower_n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  (PointArray.undef_seg hull k (2 * n ) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition andrew_build_from_sorted_safety_wit_35 :=
forall (pts_l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pts: Z) (n: Z) (hull: Z) (pts_sorted: (@list Point)) (hull_cur: (@list Point)) (i: Z) (lower_n: Z) (k: Z) (retval: Z)  `(Inhabited Point) (PreH1 : (retval <= 0)) (PreH2 : (retval = (point_cross_by_value ((point_x ((Znth ((k - 2 ) - 0 ) hull_cur inhabitant)))) ((point_y ((Znth ((k - 2 ) - 0 ) hull_cur inhabitant)))) ((point_x ((Znth ((k - 1 ) - 0 ) hull_cur inhabitant)))) ((point_y ((Znth ((k - 1 ) - 0 ) hull_cur inhabitant)))) ((point_x ((Znth i pts_sorted inhabitant)))) ((point_y ((Znth i pts_sorted inhabitant))))))) (PreH3 : (k > lower_n)) (PreH4 : (0 <= i)) (PreH5 : (i <= (n - 2 ))) (PreH6 : (2 <= lower_n)) (PreH7 : (lower_n <= k)) (PreH8 : (k < (2 * n ))) (PreH9 : (2 <= n)) (PreH10 : (n <= 50000)) (PreH11 : (((@Zlength Point) (pts_l)) = n)) (PreH12 : (((@Zlength Point) (pts_sorted)) = n)) (PreH13 : (points_in_bound pts_sorted )) (PreH14 : (point_permutation pts_l pts_sorted )) (PreH15 : (point_xy_sorted pts_sorted )) (PreH16 : (point_in_bound (Znth i pts_sorted inhabitant) )) (PreH17 : (andrew_upper_scan_inv pts_sorted hull_cur (i + 1 ) k lower_n )) (PreH18 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((lower_n - 1 )) (((@Zlength Point) (hull_cur))) (hull_cur)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (lower_n) (hull_cur))) ((i + 1 ))) X )),
  (PointArray.full pts n pts_sorted )
  **  (PointArray.seg hull 0 k hull_cur )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "lower_n" ) )) # Int  |-> lower_n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  (PointArray.undef_seg hull k (2 * n ) )
|--
  “ ((k - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k - 1 )) ”
.

Definition andrew_build_from_sorted_safety_wit_36 :=
forall (pts_l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pts: Z) (n: Z) (hull: Z) (pts_sorted: (@list Point)) (hull_cur: (@list Point)) (i: Z) (lower_n: Z) (k: Z) (retval: Z)  `(Inhabited Point) (PreH1 : (retval <= 0)) (PreH2 : (retval = (point_cross_by_value ((point_x ((Znth ((k - 2 ) - 0 ) hull_cur inhabitant)))) ((point_y ((Znth ((k - 2 ) - 0 ) hull_cur inhabitant)))) ((point_x ((Znth ((k - 1 ) - 0 ) hull_cur inhabitant)))) ((point_y ((Znth ((k - 1 ) - 0 ) hull_cur inhabitant)))) ((point_x ((Znth i pts_sorted inhabitant)))) ((point_y ((Znth i pts_sorted inhabitant))))))) (PreH3 : (k > lower_n)) (PreH4 : (0 <= i)) (PreH5 : (i <= (n - 2 ))) (PreH6 : (2 <= lower_n)) (PreH7 : (lower_n <= k)) (PreH8 : (k < (2 * n ))) (PreH9 : (2 <= n)) (PreH10 : (n <= 50000)) (PreH11 : (((@Zlength Point) (pts_l)) = n)) (PreH12 : (((@Zlength Point) (pts_sorted)) = n)) (PreH13 : (points_in_bound pts_sorted )) (PreH14 : (point_permutation pts_l pts_sorted )) (PreH15 : (point_xy_sorted pts_sorted )) (PreH16 : (point_in_bound (Znth i pts_sorted inhabitant) )) (PreH17 : (andrew_upper_scan_inv pts_sorted hull_cur (i + 1 ) k lower_n )) (PreH18 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((lower_n - 1 )) (((@Zlength Point) (hull_cur))) (hull_cur)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (lower_n) (hull_cur))) ((i + 1 ))) X )),
  (PointArray.full pts n pts_sorted )
  **  (PointArray.seg hull 0 k hull_cur )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "lower_n" ) )) # Int  |-> lower_n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  (PointArray.undef_seg hull k (2 * n ) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition andrew_build_from_sorted_safety_wit_37 :=
forall (pts_l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pts: Z) (n: Z) (hull: Z) (pts_sorted: (@list Point)) (hull_cur: (@list Point)) (i: Z) (lower_n: Z) (k: Z)  `(Inhabited Point) (PreH1 : (k <= lower_n)) (PreH2 : (0 <= i)) (PreH3 : (i <= (n - 2 ))) (PreH4 : (2 <= lower_n)) (PreH5 : (lower_n <= k)) (PreH6 : (k < (2 * n ))) (PreH7 : (2 <= n)) (PreH8 : (n <= 50000)) (PreH9 : (((@Zlength Point) (pts_l)) = n)) (PreH10 : (((@Zlength Point) (pts_sorted)) = n)) (PreH11 : (points_in_bound pts_sorted )) (PreH12 : (point_permutation pts_l pts_sorted )) (PreH13 : (point_xy_sorted pts_sorted )) (PreH14 : (point_in_bound (Znth i pts_sorted inhabitant) )) (PreH15 : (andrew_upper_scan_inv pts_sorted hull_cur (i + 1 ) k lower_n )) (PreH16 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((lower_n - 1 )) (((@Zlength Point) (hull_cur))) (hull_cur)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (lower_n) (hull_cur))) ((i + 1 ))) X )),
  (PointArray.full pts n pts_sorted )
  **  ((&(((hull + (k * sizeof( "Point" ))))  # "Point" ->ₛ "x")) # Int  |-> (point_x ((Znth i pts_sorted inhabitant))))
  **  (PointArray.undef_seg hull (k + 1 ) (2 * n ) )
  **  ((&(((hull + (k * sizeof( "Point" ))))  # "Point" ->ₛ "y")) # Int  |-> (point_y ((Znth i pts_sorted inhabitant))))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "lower_n" ) )) # Int  |-> lower_n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  (PointArray.seg hull 0 k hull_cur )
|--
  “ ((k + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition andrew_build_from_sorted_safety_wit_38 :=
forall (pts_l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pts: Z) (n: Z) (hull: Z) (pts_sorted: (@list Point)) (hull_cur: (@list Point)) (i: Z) (lower_n: Z) (k: Z)  `(Inhabited Point) (PreH1 : (k <= lower_n)) (PreH2 : (0 <= i)) (PreH3 : (i <= (n - 2 ))) (PreH4 : (2 <= lower_n)) (PreH5 : (lower_n <= k)) (PreH6 : (k < (2 * n ))) (PreH7 : (2 <= n)) (PreH8 : (n <= 50000)) (PreH9 : (((@Zlength Point) (pts_l)) = n)) (PreH10 : (((@Zlength Point) (pts_sorted)) = n)) (PreH11 : (points_in_bound pts_sorted )) (PreH12 : (point_permutation pts_l pts_sorted )) (PreH13 : (point_xy_sorted pts_sorted )) (PreH14 : (point_in_bound (Znth i pts_sorted inhabitant) )) (PreH15 : (andrew_upper_scan_inv pts_sorted hull_cur (i + 1 ) k lower_n )) (PreH16 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((lower_n - 1 )) (((@Zlength Point) (hull_cur))) (hull_cur)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (lower_n) (hull_cur))) ((i + 1 ))) X )),
  (PointArray.full pts n pts_sorted )
  **  ((&(((hull + (k * sizeof( "Point" ))))  # "Point" ->ₛ "x")) # Int  |-> (point_x ((Znth i pts_sorted inhabitant))))
  **  (PointArray.undef_seg hull (k + 1 ) (2 * n ) )
  **  ((&(((hull + (k * sizeof( "Point" ))))  # "Point" ->ₛ "y")) # Int  |-> (point_y ((Znth i pts_sorted inhabitant))))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "lower_n" ) )) # Int  |-> lower_n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  (PointArray.seg hull 0 k hull_cur )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition andrew_build_from_sorted_safety_wit_39 :=
forall (pts_l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pts: Z) (n: Z) (hull: Z) (pts_sorted: (@list Point)) (hull_cur: (@list Point)) (i: Z) (lower_n: Z) (k: Z) (retval: Z)  `(Inhabited Point) (PreH1 : (retval > 0)) (PreH2 : (retval = (point_cross_by_value ((point_x ((Znth ((k - 2 ) - 0 ) hull_cur inhabitant)))) ((point_y ((Znth ((k - 2 ) - 0 ) hull_cur inhabitant)))) ((point_x ((Znth ((k - 1 ) - 0 ) hull_cur inhabitant)))) ((point_y ((Znth ((k - 1 ) - 0 ) hull_cur inhabitant)))) ((point_x ((Znth i pts_sorted inhabitant)))) ((point_y ((Znth i pts_sorted inhabitant))))))) (PreH3 : (k > lower_n)) (PreH4 : (0 <= i)) (PreH5 : (i <= (n - 2 ))) (PreH6 : (2 <= lower_n)) (PreH7 : (lower_n <= k)) (PreH8 : (k < (2 * n ))) (PreH9 : (2 <= n)) (PreH10 : (n <= 50000)) (PreH11 : (((@Zlength Point) (pts_l)) = n)) (PreH12 : (((@Zlength Point) (pts_sorted)) = n)) (PreH13 : (points_in_bound pts_sorted )) (PreH14 : (point_permutation pts_l pts_sorted )) (PreH15 : (point_xy_sorted pts_sorted )) (PreH16 : (point_in_bound (Znth i pts_sorted inhabitant) )) (PreH17 : (andrew_upper_scan_inv pts_sorted hull_cur (i + 1 ) k lower_n )) (PreH18 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((lower_n - 1 )) (((@Zlength Point) (hull_cur))) (hull_cur)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (lower_n) (hull_cur))) ((i + 1 ))) X )),
  (PointArray.full pts n pts_sorted )
  **  ((&(((hull + (k * sizeof( "Point" ))))  # "Point" ->ₛ "x")) # Int  |-> (point_x ((Znth i pts_sorted inhabitant))))
  **  (PointArray.undef_seg hull (k + 1 ) (2 * n ) )
  **  ((&(((hull + (k * sizeof( "Point" ))))  # "Point" ->ₛ "y")) # Int  |-> (point_y ((Znth i pts_sorted inhabitant))))
  **  (PointArray.seg hull 0 k hull_cur )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "lower_n" ) )) # Int  |-> lower_n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
|--
  “ ((k + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition andrew_build_from_sorted_safety_wit_40 :=
forall (pts_l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pts: Z) (n: Z) (hull: Z) (pts_sorted: (@list Point)) (hull_cur: (@list Point)) (i: Z) (lower_n: Z) (k: Z) (retval: Z)  `(Inhabited Point) (PreH1 : (retval > 0)) (PreH2 : (retval = (point_cross_by_value ((point_x ((Znth ((k - 2 ) - 0 ) hull_cur inhabitant)))) ((point_y ((Znth ((k - 2 ) - 0 ) hull_cur inhabitant)))) ((point_x ((Znth ((k - 1 ) - 0 ) hull_cur inhabitant)))) ((point_y ((Znth ((k - 1 ) - 0 ) hull_cur inhabitant)))) ((point_x ((Znth i pts_sorted inhabitant)))) ((point_y ((Znth i pts_sorted inhabitant))))))) (PreH3 : (k > lower_n)) (PreH4 : (0 <= i)) (PreH5 : (i <= (n - 2 ))) (PreH6 : (2 <= lower_n)) (PreH7 : (lower_n <= k)) (PreH8 : (k < (2 * n ))) (PreH9 : (2 <= n)) (PreH10 : (n <= 50000)) (PreH11 : (((@Zlength Point) (pts_l)) = n)) (PreH12 : (((@Zlength Point) (pts_sorted)) = n)) (PreH13 : (points_in_bound pts_sorted )) (PreH14 : (point_permutation pts_l pts_sorted )) (PreH15 : (point_xy_sorted pts_sorted )) (PreH16 : (point_in_bound (Znth i pts_sorted inhabitant) )) (PreH17 : (andrew_upper_scan_inv pts_sorted hull_cur (i + 1 ) k lower_n )) (PreH18 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((lower_n - 1 )) (((@Zlength Point) (hull_cur))) (hull_cur)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (lower_n) (hull_cur))) ((i + 1 ))) X )),
  (PointArray.full pts n pts_sorted )
  **  ((&(((hull + (k * sizeof( "Point" ))))  # "Point" ->ₛ "x")) # Int  |-> (point_x ((Znth i pts_sorted inhabitant))))
  **  (PointArray.undef_seg hull (k + 1 ) (2 * n ) )
  **  ((&(((hull + (k * sizeof( "Point" ))))  # "Point" ->ₛ "y")) # Int  |-> (point_y ((Znth i pts_sorted inhabitant))))
  **  (PointArray.seg hull 0 k hull_cur )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "lower_n" ) )) # Int  |-> lower_n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition andrew_build_from_sorted_safety_wit_41 :=
forall (pts_l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pts: Z) (n: Z) (hull: Z) (pts_sorted: (@list Point)) (hull_cur: (@list Point)) (i: Z) (lower_n: Z) (k: Z)  `(Inhabited Point) (PreH1 : (k <= lower_n)) (PreH2 : (0 <= i)) (PreH3 : (i <= (n - 2 ))) (PreH4 : (2 <= lower_n)) (PreH5 : (lower_n <= k)) (PreH6 : (k < (2 * n ))) (PreH7 : (2 <= n)) (PreH8 : (n <= 50000)) (PreH9 : (((@Zlength Point) (pts_l)) = n)) (PreH10 : (((@Zlength Point) (pts_sorted)) = n)) (PreH11 : (points_in_bound pts_sorted )) (PreH12 : (point_permutation pts_l pts_sorted )) (PreH13 : (point_xy_sorted pts_sorted )) (PreH14 : (point_in_bound (Znth i pts_sorted inhabitant) )) (PreH15 : (andrew_upper_scan_inv pts_sorted hull_cur (i + 1 ) k lower_n )) (PreH16 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((lower_n - 1 )) (((@Zlength Point) (hull_cur))) (hull_cur)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (lower_n) (hull_cur))) ((i + 1 ))) X )),
  (PointArray.full pts n pts_sorted )
  **  ((&(((hull + (k * sizeof( "Point" ))))  # "Point" ->ₛ "x")) # Int  |-> (point_x ((Znth i pts_sorted inhabitant))))
  **  (PointArray.undef_seg hull (k + 1 ) (2 * n ) )
  **  ((&(((hull + (k * sizeof( "Point" ))))  # "Point" ->ₛ "y")) # Int  |-> (point_y ((Znth i pts_sorted inhabitant))))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "lower_n" ) )) # Int  |-> lower_n)
  **  ((( &( "k" ) )) # Int  |-> (k + 1 ))
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  (PointArray.seg hull 0 k hull_cur )
|--
  “ ((i - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i - 1 )) ”
.

Definition andrew_build_from_sorted_safety_wit_42 :=
forall (pts_l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pts: Z) (n: Z) (hull: Z) (pts_sorted: (@list Point)) (hull_cur: (@list Point)) (i: Z) (lower_n: Z) (k: Z)  `(Inhabited Point) (PreH1 : (k <= lower_n)) (PreH2 : (0 <= i)) (PreH3 : (i <= (n - 2 ))) (PreH4 : (2 <= lower_n)) (PreH5 : (lower_n <= k)) (PreH6 : (k < (2 * n ))) (PreH7 : (2 <= n)) (PreH8 : (n <= 50000)) (PreH9 : (((@Zlength Point) (pts_l)) = n)) (PreH10 : (((@Zlength Point) (pts_sorted)) = n)) (PreH11 : (points_in_bound pts_sorted )) (PreH12 : (point_permutation pts_l pts_sorted )) (PreH13 : (point_xy_sorted pts_sorted )) (PreH14 : (point_in_bound (Znth i pts_sorted inhabitant) )) (PreH15 : (andrew_upper_scan_inv pts_sorted hull_cur (i + 1 ) k lower_n )) (PreH16 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((lower_n - 1 )) (((@Zlength Point) (hull_cur))) (hull_cur)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (lower_n) (hull_cur))) ((i + 1 ))) X )),
  (PointArray.full pts n pts_sorted )
  **  ((&(((hull + (k * sizeof( "Point" ))))  # "Point" ->ₛ "x")) # Int  |-> (point_x ((Znth i pts_sorted inhabitant))))
  **  (PointArray.undef_seg hull (k + 1 ) (2 * n ) )
  **  ((&(((hull + (k * sizeof( "Point" ))))  # "Point" ->ₛ "y")) # Int  |-> (point_y ((Znth i pts_sorted inhabitant))))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "lower_n" ) )) # Int  |-> lower_n)
  **  ((( &( "k" ) )) # Int  |-> (k + 1 ))
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  (PointArray.seg hull 0 k hull_cur )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition andrew_build_from_sorted_safety_wit_43 :=
forall (pts_l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pts: Z) (n: Z) (hull: Z) (pts_sorted: (@list Point)) (hull_cur: (@list Point)) (i: Z) (lower_n: Z) (k: Z) (retval: Z)  `(Inhabited Point) (PreH1 : (retval > 0)) (PreH2 : (retval = (point_cross_by_value ((point_x ((Znth ((k - 2 ) - 0 ) hull_cur inhabitant)))) ((point_y ((Znth ((k - 2 ) - 0 ) hull_cur inhabitant)))) ((point_x ((Znth ((k - 1 ) - 0 ) hull_cur inhabitant)))) ((point_y ((Znth ((k - 1 ) - 0 ) hull_cur inhabitant)))) ((point_x ((Znth i pts_sorted inhabitant)))) ((point_y ((Znth i pts_sorted inhabitant))))))) (PreH3 : (k > lower_n)) (PreH4 : (0 <= i)) (PreH5 : (i <= (n - 2 ))) (PreH6 : (2 <= lower_n)) (PreH7 : (lower_n <= k)) (PreH8 : (k < (2 * n ))) (PreH9 : (2 <= n)) (PreH10 : (n <= 50000)) (PreH11 : (((@Zlength Point) (pts_l)) = n)) (PreH12 : (((@Zlength Point) (pts_sorted)) = n)) (PreH13 : (points_in_bound pts_sorted )) (PreH14 : (point_permutation pts_l pts_sorted )) (PreH15 : (point_xy_sorted pts_sorted )) (PreH16 : (point_in_bound (Znth i pts_sorted inhabitant) )) (PreH17 : (andrew_upper_scan_inv pts_sorted hull_cur (i + 1 ) k lower_n )) (PreH18 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((lower_n - 1 )) (((@Zlength Point) (hull_cur))) (hull_cur)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (lower_n) (hull_cur))) ((i + 1 ))) X )),
  (PointArray.full pts n pts_sorted )
  **  ((&(((hull + (k * sizeof( "Point" ))))  # "Point" ->ₛ "x")) # Int  |-> (point_x ((Znth i pts_sorted inhabitant))))
  **  (PointArray.undef_seg hull (k + 1 ) (2 * n ) )
  **  ((&(((hull + (k * sizeof( "Point" ))))  # "Point" ->ₛ "y")) # Int  |-> (point_y ((Znth i pts_sorted inhabitant))))
  **  (PointArray.seg hull 0 k hull_cur )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "lower_n" ) )) # Int  |-> lower_n)
  **  ((( &( "k" ) )) # Int  |-> (k + 1 ))
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
|--
  “ ((i - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i - 1 )) ”
.

Definition andrew_build_from_sorted_safety_wit_44 :=
forall (pts_l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pts: Z) (n: Z) (hull: Z) (pts_sorted: (@list Point)) (hull_cur: (@list Point)) (i: Z) (lower_n: Z) (k: Z) (retval: Z)  `(Inhabited Point) (PreH1 : (retval > 0)) (PreH2 : (retval = (point_cross_by_value ((point_x ((Znth ((k - 2 ) - 0 ) hull_cur inhabitant)))) ((point_y ((Znth ((k - 2 ) - 0 ) hull_cur inhabitant)))) ((point_x ((Znth ((k - 1 ) - 0 ) hull_cur inhabitant)))) ((point_y ((Znth ((k - 1 ) - 0 ) hull_cur inhabitant)))) ((point_x ((Znth i pts_sorted inhabitant)))) ((point_y ((Znth i pts_sorted inhabitant))))))) (PreH3 : (k > lower_n)) (PreH4 : (0 <= i)) (PreH5 : (i <= (n - 2 ))) (PreH6 : (2 <= lower_n)) (PreH7 : (lower_n <= k)) (PreH8 : (k < (2 * n ))) (PreH9 : (2 <= n)) (PreH10 : (n <= 50000)) (PreH11 : (((@Zlength Point) (pts_l)) = n)) (PreH12 : (((@Zlength Point) (pts_sorted)) = n)) (PreH13 : (points_in_bound pts_sorted )) (PreH14 : (point_permutation pts_l pts_sorted )) (PreH15 : (point_xy_sorted pts_sorted )) (PreH16 : (point_in_bound (Znth i pts_sorted inhabitant) )) (PreH17 : (andrew_upper_scan_inv pts_sorted hull_cur (i + 1 ) k lower_n )) (PreH18 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((lower_n - 1 )) (((@Zlength Point) (hull_cur))) (hull_cur)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (lower_n) (hull_cur))) ((i + 1 ))) X )),
  (PointArray.full pts n pts_sorted )
  **  ((&(((hull + (k * sizeof( "Point" ))))  # "Point" ->ₛ "x")) # Int  |-> (point_x ((Znth i pts_sorted inhabitant))))
  **  (PointArray.undef_seg hull (k + 1 ) (2 * n ) )
  **  ((&(((hull + (k * sizeof( "Point" ))))  # "Point" ->ₛ "y")) # Int  |-> (point_y ((Znth i pts_sorted inhabitant))))
  **  (PointArray.seg hull 0 k hull_cur )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "lower_n" ) )) # Int  |-> lower_n)
  **  ((( &( "k" ) )) # Int  |-> (k + 1 ))
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition andrew_build_from_sorted_safety_wit_45 :=
forall (pts_l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pts: Z) (n: Z) (hull: Z) (pts_sorted: (@list Point)) (hull_cur: (@list Point)) (i: Z) (lower_n: Z) (k: Z)  (PreH1 : (i < 0)) (PreH2 : (0 <= (i + 1 ))) (PreH3 : ((i + 1 ) <= (n - 1 ))) (PreH4 : (2 <= lower_n)) (PreH5 : (lower_n <= k)) (PreH6 : (k <= (2 * n ))) (PreH7 : (2 <= n)) (PreH8 : (n <= 50000)) (PreH9 : (((@Zlength Point) (pts_l)) = n)) (PreH10 : (((@Zlength Point) (pts_sorted)) = n)) (PreH11 : (points_in_bound pts_sorted )) (PreH12 : (point_permutation pts_l pts_sorted )) (PreH13 : (point_xy_sorted pts_sorted )) (PreH14 : (andrew_upper_scan_inv pts_sorted hull_cur (i + 1 ) k lower_n )) (PreH15 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((lower_n - 1 )) (((@Zlength Point) (hull_cur))) (hull_cur)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (lower_n) (hull_cur))) ((i + 1 ))) X )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "lower_n" ) )) # Int  |-> lower_n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  (PointArray.full pts n pts_sorted )
  **  (PointArray.seg hull 0 k hull_cur )
  **  (PointArray.undef_seg hull k (2 * n ) )
|--
  “ ((k - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k - 1 )) ”
.

Definition andrew_build_from_sorted_safety_wit_46 :=
forall (pts_l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pts: Z) (n: Z) (hull: Z) (pts_sorted: (@list Point)) (hull_cur: (@list Point)) (i: Z) (lower_n: Z) (k: Z)  (PreH1 : (i < 0)) (PreH2 : (0 <= (i + 1 ))) (PreH3 : ((i + 1 ) <= (n - 1 ))) (PreH4 : (2 <= lower_n)) (PreH5 : (lower_n <= k)) (PreH6 : (k <= (2 * n ))) (PreH7 : (2 <= n)) (PreH8 : (n <= 50000)) (PreH9 : (((@Zlength Point) (pts_l)) = n)) (PreH10 : (((@Zlength Point) (pts_sorted)) = n)) (PreH11 : (points_in_bound pts_sorted )) (PreH12 : (point_permutation pts_l pts_sorted )) (PreH13 : (point_xy_sorted pts_sorted )) (PreH14 : (andrew_upper_scan_inv pts_sorted hull_cur (i + 1 ) k lower_n )) (PreH15 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((lower_n - 1 )) (((@Zlength Point) (hull_cur))) (hull_cur)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (lower_n) (hull_cur))) ((i + 1 ))) X )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "lower_n" ) )) # Int  |-> lower_n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  (PointArray.full pts n pts_sorted )
  **  (PointArray.seg hull 0 k hull_cur )
  **  (PointArray.undef_seg hull k (2 * n ) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition andrew_build_from_sorted_entail_wit_1 :=
(
forall (pts_l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pts: Z) (n: Z) (hull: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 50000)) (PreH3 : (((@Zlength Point) (pts_l)) = n)) (PreH4 : (points_in_bound pts_l )) (PreH5 : (points_not_all_same pts_l )) (PreH6 : (point_xy_sorted pts_l )) (PreH7 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (empty_point_stack)) (andrew_monotone_chain_m (pts_l)) X )),
  (PointArray.full pts n pts_l )
  **  (PointArray.undef_full hull (2 * n ) )
|--
  EX (pts_sorted: (@list Point))  (lower: (@list Point)) ,
  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 0) ”
  &&  “ ((0 < 0) -> (1 <= 0)) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (((@Zlength Point) (pts_l)) = n) ”
  &&  “ (((@Zlength Point) (pts_sorted)) = n) ”
  &&  “ (points_in_bound pts_sorted ) ”
  &&  “ (point_permutation pts_l pts_sorted ) ”
  &&  “ (point_xy_sorted pts_sorted ) ”
  &&  “ (andrew_lower_scan_inv pts_sorted lower 0 0 ) ”
  &&  “ ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (lower)))) (andrew_lower_cont (pts_sorted) (0)) X ) ”
  &&  “ ((((@Zlength Point) (pts_sorted)) <= 0) -> ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((0 - 1 )) (((@Zlength Point) (lower))) (lower)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (0) (lower))) ((((@Zlength Point) (pts_sorted)) - 1 ))) X )) ”
  &&  (PointArray.full pts n pts_sorted )
  **  (PointArray.seg hull 0 0 lower )
  **  (PointArray.undef_seg hull 0 (2 * n ) )
) \/
(
forall (pts_l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (n: Z) (hull: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 50000)) (PreH3 : (((@Zlength Point) (pts_l)) = n)) (PreH4 : (points_in_bound pts_l )) (PreH5 : (points_not_all_same pts_l )) (PreH6 : (point_xy_sorted pts_l )) (PreH7 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (empty_point_stack)) (andrew_monotone_chain_m (pts_l)) X )),
  (PointArray.undef_full hull (2 * n ) )
|--
  “ ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) ((@nil Point))))) (andrew_lower_cont (pts_l) (0)) X ) ”
  &&  “ (andrew_lower_scan_inv pts_l (@nil Point) 0 0 ) ”
  &&  “ (point_permutation pts_l pts_l ) ”
  &&  (PointArray.undef_seg hull 0 (2 * n ) )
).

Definition andrew_build_from_sorted_entail_wit_1_split_goal_1 :=
forall (pts_l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (n: Z) (hull: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 50000)) (PreH3 : (((@Zlength Point) (pts_l)) = n)) (PreH4 : (points_in_bound pts_l )) (PreH5 : (points_not_all_same pts_l )) (PreH6 : (point_xy_sorted pts_l )) (PreH7 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (empty_point_stack)) (andrew_monotone_chain_m (pts_l)) X )),
  (PointArray.undef_full hull (2 * n ) )
|--
  “ ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) ((@nil Point))))) (andrew_lower_cont (pts_l) (0)) X ) ”
.

Definition andrew_build_from_sorted_entail_wit_1_split_goal_2 :=
forall (pts_l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (n: Z) (hull: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 50000)) (PreH3 : (((@Zlength Point) (pts_l)) = n)) (PreH4 : (points_in_bound pts_l )) (PreH5 : (points_not_all_same pts_l )) (PreH6 : (point_xy_sorted pts_l )) (PreH7 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (empty_point_stack)) (andrew_monotone_chain_m (pts_l)) X )),
  (PointArray.undef_full hull (2 * n ) )
|--
  “ (andrew_lower_scan_inv pts_l (@nil Point) 0 0 ) ”
.

Definition andrew_build_from_sorted_entail_wit_1_split_goal_3 :=
forall (pts_l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (n: Z) (hull: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 50000)) (PreH3 : (((@Zlength Point) (pts_l)) = n)) (PreH4 : (points_in_bound pts_l )) (PreH5 : (points_not_all_same pts_l )) (PreH6 : (point_xy_sorted pts_l )) (PreH7 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (empty_point_stack)) (andrew_monotone_chain_m (pts_l)) X )),
  (PointArray.undef_full hull (2 * n ) )
|--
  “ (point_permutation pts_l pts_l ) ”
.

Definition andrew_build_from_sorted_entail_wit_1_split_goal_spatial :=
forall (pts_l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (n: Z) (hull: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 50000)) (PreH3 : (((@Zlength Point) (pts_l)) = n)) (PreH4 : (points_in_bound pts_l )) (PreH5 : (points_not_all_same pts_l )) (PreH6 : (point_xy_sorted pts_l )) (PreH7 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (empty_point_stack)) (andrew_monotone_chain_m (pts_l)) X )),
  (PointArray.undef_full hull (2 * n ) )
|--
  (PointArray.undef_seg hull 0 (2 * n ) )
.

Definition andrew_build_from_sorted_entail_wit_2 :=
(
forall (pts_l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pts: Z) (n: Z) (hull: Z) (pts_sorted: (@list Point)) (lower: (@list Point)) (i: Z) (k: Z)  `(Inhabited Point) (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= k)) (PreH5 : (k <= i)) (PreH6 : ((0 < i) -> (1 <= k))) (PreH7 : (2 <= n)) (PreH8 : (n <= 50000)) (PreH9 : (((@Zlength Point) (pts_l)) = n)) (PreH10 : (((@Zlength Point) (pts_sorted)) = n)) (PreH11 : (points_in_bound pts_sorted )) (PreH12 : (point_permutation pts_l pts_sorted )) (PreH13 : (point_xy_sorted pts_sorted )) (PreH14 : (andrew_lower_scan_inv pts_sorted lower i k )) (PreH15 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (lower)))) (andrew_lower_cont (pts_sorted) (i)) X )) (PreH16 : ((((@Zlength Point) (pts_sorted)) <= i) -> ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((k - 1 )) (((@Zlength Point) (lower))) (lower)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (k) (lower))) ((((@Zlength Point) (pts_sorted)) - 1 ))) X ))),
  (PointArray.full pts n pts_sorted )
  **  (PointArray.seg hull 0 k lower )
  **  (PointArray.undef_seg hull k (2 * n ) )
|--
  EX (pts_sorted_2: (@list Point))  (lower_2: (@list Point)) ,
  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= i) ”
  &&  “ ((0 < i) -> (1 <= k)) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (((@Zlength Point) (pts_l)) = n) ”
  &&  “ (((@Zlength Point) (pts_sorted_2)) = n) ”
  &&  “ (points_in_bound pts_sorted_2 ) ”
  &&  “ (point_permutation pts_l pts_sorted_2 ) ”
  &&  “ (point_xy_sorted pts_sorted_2 ) ”
  &&  “ (point_in_bound (Znth i pts_sorted_2 inhabitant) ) ”
  &&  “ (andrew_lower_scan_inv pts_sorted_2 lower_2 i k ) ”
  &&  “ ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (lower_2)))) (andrew_lower_cont (pts_sorted_2) (i)) X ) ”
  &&  “ ((((@Zlength Point) (pts_sorted_2)) <= i) -> ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((k - 1 )) (((@Zlength Point) (lower_2))) (lower_2)))))) (andrew_upper_cont (pts_sorted_2) (((@sublist Point) (0) (k) (lower_2))) ((((@Zlength Point) (pts_sorted_2)) - 1 ))) X )) ”
  &&  (PointArray.full pts n pts_sorted_2 )
  **  (PointArray.seg hull 0 k lower_2 )
  **  (PointArray.undef_seg hull k (2 * n ) )
) \/
(
forall (pts_l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (n: Z) (pts_sorted: (@list Point)) (lower: (@list Point)) (i: Z) (k: Z)  `(Inhabited Point) (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= k)) (PreH5 : (k <= i)) (PreH6 : ((0 < i) -> (1 <= k))) (PreH7 : (2 <= n)) (PreH8 : (n <= 50000)) (PreH9 : (((@Zlength Point) (pts_l)) = n)) (PreH10 : (((@Zlength Point) (pts_sorted)) = n)) (PreH11 : (points_in_bound pts_sorted )) (PreH12 : (point_permutation pts_l pts_sorted )) (PreH13 : (point_xy_sorted pts_sorted )) (PreH14 : (andrew_lower_scan_inv pts_sorted lower i k )) (PreH15 : ((((@Zlength Point) (pts_sorted)) <= i) -> ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((k - 1 )) (((@Zlength Point) (lower))) (lower)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (k) (lower))) ((((@Zlength Point) (pts_sorted)) - 1 ))) X ))),
  TT && emp 
|--
  “ (point_in_bound (Znth i pts_sorted inhabitant) ) ”
  &&  emp
).

Definition andrew_build_from_sorted_entail_wit_2_split_goal_1 :=
forall (pts_l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (n: Z) (pts_sorted: (@list Point)) (lower: (@list Point)) (i: Z) (k: Z)  `(Inhabited Point) (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= k)) (PreH5 : (k <= i)) (PreH6 : ((0 < i) -> (1 <= k))) (PreH7 : (2 <= n)) (PreH8 : (n <= 50000)) (PreH9 : (((@Zlength Point) (pts_l)) = n)) (PreH10 : (((@Zlength Point) (pts_sorted)) = n)) (PreH11 : (points_in_bound pts_sorted )) (PreH12 : (point_permutation pts_l pts_sorted )) (PreH13 : (point_xy_sorted pts_sorted )) (PreH14 : (andrew_lower_scan_inv pts_sorted lower i k )) (PreH15 : ((((@Zlength Point) (pts_sorted)) <= i) -> ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((k - 1 )) (((@Zlength Point) (lower))) (lower)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (k) (lower))) ((((@Zlength Point) (pts_sorted)) - 1 ))) X ))),
  (point_in_bound (Znth i pts_sorted inhabitant) )
.

Definition andrew_build_from_sorted_entail_wit_3 :=
(
forall (pts_l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pts: Z) (n: Z) (hull: Z) (pts_sorted: (@list Point)) (lower: (@list Point)) (i: Z) (k: Z) (retval: Z)  `(Inhabited Point) (PreH1 : (retval <= 0)) (PreH2 : (retval = (point_cross_by_value ((point_x ((Znth ((k - 2 ) - 0 ) lower inhabitant)))) ((point_y ((Znth ((k - 2 ) - 0 ) lower inhabitant)))) ((point_x ((Znth ((k - 1 ) - 0 ) lower inhabitant)))) ((point_y ((Znth ((k - 1 ) - 0 ) lower inhabitant)))) ((point_x ((Znth i pts_sorted inhabitant)))) ((point_y ((Znth i pts_sorted inhabitant))))))) (PreH3 : (k >= 2)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (0 <= k)) (PreH7 : (k <= i)) (PreH8 : ((0 < i) -> (1 <= k))) (PreH9 : (2 <= n)) (PreH10 : (n <= 50000)) (PreH11 : (((@Zlength Point) (pts_l)) = n)) (PreH12 : (((@Zlength Point) (pts_sorted)) = n)) (PreH13 : (points_in_bound pts_sorted )) (PreH14 : (point_permutation pts_l pts_sorted )) (PreH15 : (point_xy_sorted pts_sorted )) (PreH16 : (point_in_bound (Znth i pts_sorted inhabitant) )) (PreH17 : (andrew_lower_scan_inv pts_sorted lower i k )) (PreH18 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (lower)))) (andrew_lower_cont (pts_sorted) (i)) X )) (PreH19 : ((((@Zlength Point) (pts_sorted)) <= i) -> ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((k - 1 )) (((@Zlength Point) (lower))) (lower)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (k) (lower))) ((((@Zlength Point) (pts_sorted)) - 1 ))) X ))),
  (PointArray.full pts n pts_sorted )
  **  (PointArray.seg hull 0 k lower )
  **  (PointArray.undef_seg hull k (2 * n ) )
|--
  EX (pts_sorted_2: (@list Point))  (lower_2: (@list Point)) ,
  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= (k - 1 )) ”
  &&  “ ((k - 1 ) <= i) ”
  &&  “ ((0 < i) -> (1 <= (k - 1 ))) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (((@Zlength Point) (pts_l)) = n) ”
  &&  “ (((@Zlength Point) (pts_sorted_2)) = n) ”
  &&  “ (points_in_bound pts_sorted_2 ) ”
  &&  “ (point_permutation pts_l pts_sorted_2 ) ”
  &&  “ (point_xy_sorted pts_sorted_2 ) ”
  &&  “ (point_in_bound (Znth i pts_sorted_2 inhabitant) ) ”
  &&  “ (andrew_lower_scan_inv pts_sorted_2 lower_2 i (k - 1 ) ) ”
  &&  “ ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (lower_2)))) (andrew_lower_cont (pts_sorted_2) (i)) X ) ”
  &&  “ ((((@Zlength Point) (pts_sorted_2)) <= i) -> ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) (((k - 1 ) - 1 )) (((@Zlength Point) (lower_2))) (lower_2)))))) (andrew_upper_cont (pts_sorted_2) (((@sublist Point) (0) ((k - 1 )) (lower_2))) ((((@Zlength Point) (pts_sorted_2)) - 1 ))) X )) ”
  &&  (PointArray.full pts n pts_sorted_2 )
  **  (PointArray.seg hull 0 (k - 1 ) lower_2 )
  **  (PointArray.undef_seg hull (k - 1 ) (2 * n ) )
) \/
(
forall (pts_l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (n: Z) (hull: Z) (pts_sorted: (@list Point)) (lower: (@list Point)) (i: Z) (k: Z) (retval: Z)  `(Inhabited Point) (PreH1 : (retval <= 0)) (PreH2 : (retval = (point_cross_by_value ((point_x ((Znth ((k - 2 ) - 0 ) lower inhabitant)))) ((point_y ((Znth ((k - 2 ) - 0 ) lower inhabitant)))) ((point_x ((Znth ((k - 1 ) - 0 ) lower inhabitant)))) ((point_y ((Znth ((k - 1 ) - 0 ) lower inhabitant)))) ((point_x ((Znth i pts_sorted inhabitant)))) ((point_y ((Znth i pts_sorted inhabitant))))))) (PreH3 : (k >= 2)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (0 <= k)) (PreH7 : (k <= i)) (PreH8 : ((0 < i) -> (1 <= k))) (PreH9 : (2 <= n)) (PreH10 : (n <= 50000)) (PreH11 : (((@Zlength Point) (pts_l)) = n)) (PreH12 : (((@Zlength Point) (pts_sorted)) = n)) (PreH13 : (points_in_bound pts_sorted )) (PreH14 : (point_permutation pts_l pts_sorted )) (PreH15 : (point_xy_sorted pts_sorted )) (PreH16 : (point_in_bound (Znth i pts_sorted inhabitant) )) (PreH17 : (andrew_lower_scan_inv pts_sorted lower i k )) (PreH18 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (lower)))) (andrew_lower_cont (pts_sorted) (i)) X )) (PreH19 : ((((@Zlength Point) (pts_sorted)) <= i) -> ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((k - 1 )) (((@Zlength Point) (lower))) (lower)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (k) (lower))) ((((@Zlength Point) (pts_sorted)) - 1 ))) X ))),
  (PointArray.seg hull 0 k lower )
  **  (PointArray.undef_seg hull k (2 * n ) )
|--
  EX (lower_2: (@list Point)) ,
  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= (k - 1 )) ”
  &&  “ ((k - 1 ) <= i) ”
  &&  “ ((0 < i) -> (1 <= (k - 1 ))) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (((@Zlength Point) (pts_l)) = n) ”
  &&  “ (((@Zlength Point) (pts_sorted)) = n) ”
  &&  “ (points_in_bound pts_sorted ) ”
  &&  “ (point_permutation pts_l pts_sorted ) ”
  &&  “ (point_xy_sorted pts_sorted ) ”
  &&  “ (point_in_bound (Znth i pts_sorted inhabitant) ) ”
  &&  “ (andrew_lower_scan_inv pts_sorted lower_2 i (k - 1 ) ) ”
  &&  “ ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (lower_2)))) (andrew_lower_cont (pts_sorted) (i)) X ) ”
  &&  “ ((((@Zlength Point) (pts_sorted)) <= i) -> ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) (((k - 1 ) - 1 )) (((@Zlength Point) (lower_2))) (lower_2)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) ((k - 1 )) (lower_2))) ((((@Zlength Point) (pts_sorted)) - 1 ))) X )) ”
  &&  (PointArray.seg hull 0 (k - 1 ) lower_2 )
  **  (PointArray.undef_seg hull (k - 1 ) (2 * n ) )
).

Definition andrew_build_from_sorted_entail_wit_4_1 :=
(
forall (pts_l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pts: Z) (n: Z) (hull: Z) (pts_sorted: (@list Point)) (lower: (@list Point)) (i: Z) (k: Z)  `(Inhabited Point) (PreH1 : (k < 2)) (PreH2 : (0 <= i)) (PreH3 : (i < n)) (PreH4 : (0 <= k)) (PreH5 : (k <= i)) (PreH6 : ((0 < i) -> (1 <= k))) (PreH7 : (2 <= n)) (PreH8 : (n <= 50000)) (PreH9 : (((@Zlength Point) (pts_l)) = n)) (PreH10 : (((@Zlength Point) (pts_sorted)) = n)) (PreH11 : (points_in_bound pts_sorted )) (PreH12 : (point_permutation pts_l pts_sorted )) (PreH13 : (point_xy_sorted pts_sorted )) (PreH14 : (point_in_bound (Znth i pts_sorted inhabitant) )) (PreH15 : (andrew_lower_scan_inv pts_sorted lower i k )) (PreH16 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (lower)))) (andrew_lower_cont (pts_sorted) (i)) X )) (PreH17 : ((((@Zlength Point) (pts_sorted)) <= i) -> ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((k - 1 )) (((@Zlength Point) (lower))) (lower)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (k) (lower))) ((((@Zlength Point) (pts_sorted)) - 1 ))) X ))),
  (PointArray.full pts n pts_sorted )
  **  ((&(((hull + (k * sizeof( "Point" ))))  # "Point" ->ₛ "x")) # Int  |-> (point_x ((Znth i pts_sorted inhabitant))))
  **  (PointArray.undef_seg hull (k + 1 ) (2 * n ) )
  **  ((&(((hull + (k * sizeof( "Point" ))))  # "Point" ->ₛ "y")) # Int  |-> (point_y ((Znth i pts_sorted inhabitant))))
  **  (PointArray.seg hull 0 k lower )
|--
  EX (pts_sorted_2: (@list Point))  (lower_2: (@list Point)) ,
  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= (k + 1 )) ”
  &&  “ ((k + 1 ) <= (i + 1 )) ”
  &&  “ ((0 < (i + 1 )) -> (1 <= (k + 1 ))) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (((@Zlength Point) (pts_l)) = n) ”
  &&  “ (((@Zlength Point) (pts_sorted_2)) = n) ”
  &&  “ (points_in_bound pts_sorted_2 ) ”
  &&  “ (point_permutation pts_l pts_sorted_2 ) ”
  &&  “ (point_xy_sorted pts_sorted_2 ) ”
  &&  “ (andrew_lower_scan_inv pts_sorted_2 lower_2 (i + 1 ) (k + 1 ) ) ”
  &&  “ ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (lower_2)))) (andrew_lower_cont (pts_sorted_2) ((i + 1 ))) X ) ”
  &&  “ ((((@Zlength Point) (pts_sorted_2)) <= (i + 1 )) -> ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) (((k + 1 ) - 1 )) (((@Zlength Point) (lower_2))) (lower_2)))))) (andrew_upper_cont (pts_sorted_2) (((@sublist Point) (0) ((k + 1 )) (lower_2))) ((((@Zlength Point) (pts_sorted_2)) - 1 ))) X )) ”
  &&  (PointArray.full pts n pts_sorted_2 )
  **  (PointArray.seg hull 0 (k + 1 ) lower_2 )
  **  (PointArray.undef_seg hull (k + 1 ) (2 * n ) )
) \/
(
forall (pts_l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (n: Z) (hull: Z) (pts_sorted: (@list Point)) (lower: (@list Point)) (i: Z) (k: Z)  `(Inhabited Point) (PreH1 : ((point_y ((Znth i pts_sorted inhabitant))) <= INT_MAX)) (PreH2 : ((point_x ((Znth i pts_sorted inhabitant))) <= INT_MAX)) (PreH3 : ((point_y ((Znth i pts_sorted inhabitant))) >= INT_MIN)) (PreH4 : ((point_x ((Znth i pts_sorted inhabitant))) >= INT_MIN)) (PreH5 : (k < 2)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= k)) (PreH9 : (k <= i)) (PreH10 : ((0 < i) -> (1 <= k))) (PreH11 : (2 <= n)) (PreH12 : (n <= 50000)) (PreH13 : (((@Zlength Point) (pts_l)) = n)) (PreH14 : (((@Zlength Point) (pts_sorted)) = n)) (PreH15 : (points_in_bound pts_sorted )) (PreH16 : (point_permutation pts_l pts_sorted )) (PreH17 : (point_xy_sorted pts_sorted )) (PreH18 : (point_in_bound (Znth i pts_sorted inhabitant) )) (PreH19 : (andrew_lower_scan_inv pts_sorted lower i k )) (PreH20 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (lower)))) (andrew_lower_cont (pts_sorted) (i)) X )) (PreH21 : ((((@Zlength Point) (pts_sorted)) <= i) -> ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((k - 1 )) (((@Zlength Point) (lower))) (lower)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (k) (lower))) ((((@Zlength Point) (pts_sorted)) - 1 ))) X ))),
  ((&(((hull + (k * sizeof( "Point" ))))  # "Point" ->ₛ "x")) # Int  |-> (point_x ((Znth i pts_sorted inhabitant))))
  **  (PointArray.undef_seg hull (k + 1 ) (2 * n ) )
  **  ((&(((hull + (k * sizeof( "Point" ))))  # "Point" ->ₛ "y")) # Int  |-> (point_y ((Znth i pts_sorted inhabitant))))
  **  (PointArray.seg hull 0 k lower )
|--
  EX (lower_2: (@list Point)) ,
  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= (k + 1 )) ”
  &&  “ ((k + 1 ) <= (i + 1 )) ”
  &&  “ ((0 < (i + 1 )) -> (1 <= (k + 1 ))) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (((@Zlength Point) (pts_l)) = n) ”
  &&  “ (((@Zlength Point) (pts_sorted)) = n) ”
  &&  “ (points_in_bound pts_sorted ) ”
  &&  “ (point_permutation pts_l pts_sorted ) ”
  &&  “ (point_xy_sorted pts_sorted ) ”
  &&  “ (andrew_lower_scan_inv pts_sorted lower_2 (i + 1 ) (k + 1 ) ) ”
  &&  “ ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (lower_2)))) (andrew_lower_cont (pts_sorted) ((i + 1 ))) X ) ”
  &&  “ ((((@Zlength Point) (pts_sorted)) <= (i + 1 )) -> ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) (((k + 1 ) - 1 )) (((@Zlength Point) (lower_2))) (lower_2)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) ((k + 1 )) (lower_2))) ((((@Zlength Point) (pts_sorted)) - 1 ))) X )) ”
  &&  (PointArray.seg hull 0 (k + 1 ) lower_2 )
  **  (PointArray.undef_seg hull (k + 1 ) (2 * n ) )
).

Definition andrew_build_from_sorted_entail_wit_4_2 :=
(
forall (pts_l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pts: Z) (n: Z) (hull: Z) (pts_sorted: (@list Point)) (lower: (@list Point)) (i: Z) (k: Z) (retval: Z)  `(Inhabited Point) (PreH1 : (retval > 0)) (PreH2 : (retval = (point_cross_by_value ((point_x ((Znth ((k - 2 ) - 0 ) lower inhabitant)))) ((point_y ((Znth ((k - 2 ) - 0 ) lower inhabitant)))) ((point_x ((Znth ((k - 1 ) - 0 ) lower inhabitant)))) ((point_y ((Znth ((k - 1 ) - 0 ) lower inhabitant)))) ((point_x ((Znth i pts_sorted inhabitant)))) ((point_y ((Znth i pts_sorted inhabitant))))))) (PreH3 : (k >= 2)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (0 <= k)) (PreH7 : (k <= i)) (PreH8 : ((0 < i) -> (1 <= k))) (PreH9 : (2 <= n)) (PreH10 : (n <= 50000)) (PreH11 : (((@Zlength Point) (pts_l)) = n)) (PreH12 : (((@Zlength Point) (pts_sorted)) = n)) (PreH13 : (points_in_bound pts_sorted )) (PreH14 : (point_permutation pts_l pts_sorted )) (PreH15 : (point_xy_sorted pts_sorted )) (PreH16 : (point_in_bound (Znth i pts_sorted inhabitant) )) (PreH17 : (andrew_lower_scan_inv pts_sorted lower i k )) (PreH18 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (lower)))) (andrew_lower_cont (pts_sorted) (i)) X )) (PreH19 : ((((@Zlength Point) (pts_sorted)) <= i) -> ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((k - 1 )) (((@Zlength Point) (lower))) (lower)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (k) (lower))) ((((@Zlength Point) (pts_sorted)) - 1 ))) X ))),
  (PointArray.full pts n pts_sorted )
  **  ((&(((hull + (k * sizeof( "Point" ))))  # "Point" ->ₛ "x")) # Int  |-> (point_x ((Znth i pts_sorted inhabitant))))
  **  (PointArray.undef_seg hull (k + 1 ) (2 * n ) )
  **  ((&(((hull + (k * sizeof( "Point" ))))  # "Point" ->ₛ "y")) # Int  |-> (point_y ((Znth i pts_sorted inhabitant))))
  **  (PointArray.seg hull 0 k lower )
|--
  EX (pts_sorted_2: (@list Point))  (lower_2: (@list Point)) ,
  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= (k + 1 )) ”
  &&  “ ((k + 1 ) <= (i + 1 )) ”
  &&  “ ((0 < (i + 1 )) -> (1 <= (k + 1 ))) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (((@Zlength Point) (pts_l)) = n) ”
  &&  “ (((@Zlength Point) (pts_sorted_2)) = n) ”
  &&  “ (points_in_bound pts_sorted_2 ) ”
  &&  “ (point_permutation pts_l pts_sorted_2 ) ”
  &&  “ (point_xy_sorted pts_sorted_2 ) ”
  &&  “ (andrew_lower_scan_inv pts_sorted_2 lower_2 (i + 1 ) (k + 1 ) ) ”
  &&  “ ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (lower_2)))) (andrew_lower_cont (pts_sorted_2) ((i + 1 ))) X ) ”
  &&  “ ((((@Zlength Point) (pts_sorted_2)) <= (i + 1 )) -> ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) (((k + 1 ) - 1 )) (((@Zlength Point) (lower_2))) (lower_2)))))) (andrew_upper_cont (pts_sorted_2) (((@sublist Point) (0) ((k + 1 )) (lower_2))) ((((@Zlength Point) (pts_sorted_2)) - 1 ))) X )) ”
  &&  (PointArray.full pts n pts_sorted_2 )
  **  (PointArray.seg hull 0 (k + 1 ) lower_2 )
  **  (PointArray.undef_seg hull (k + 1 ) (2 * n ) )
) \/
(
forall (pts_l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (n: Z) (hull: Z) (pts_sorted: (@list Point)) (lower: (@list Point)) (i: Z) (k: Z) (retval: Z)  `(Inhabited Point) (PreH1 : ((point_y ((Znth i pts_sorted inhabitant))) <= INT_MAX)) (PreH2 : ((point_x ((Znth i pts_sorted inhabitant))) <= INT_MAX)) (PreH3 : ((point_y ((Znth i pts_sorted inhabitant))) >= INT_MIN)) (PreH4 : ((point_x ((Znth i pts_sorted inhabitant))) >= INT_MIN)) (PreH5 : (retval > 0)) (PreH6 : (retval = (point_cross_by_value ((point_x ((Znth ((k - 2 ) - 0 ) lower inhabitant)))) ((point_y ((Znth ((k - 2 ) - 0 ) lower inhabitant)))) ((point_x ((Znth ((k - 1 ) - 0 ) lower inhabitant)))) ((point_y ((Znth ((k - 1 ) - 0 ) lower inhabitant)))) ((point_x ((Znth i pts_sorted inhabitant)))) ((point_y ((Znth i pts_sorted inhabitant))))))) (PreH7 : (k >= 2)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= k)) (PreH11 : (k <= i)) (PreH12 : ((0 < i) -> (1 <= k))) (PreH13 : (2 <= n)) (PreH14 : (n <= 50000)) (PreH15 : (((@Zlength Point) (pts_l)) = n)) (PreH16 : (((@Zlength Point) (pts_sorted)) = n)) (PreH17 : (points_in_bound pts_sorted )) (PreH18 : (point_permutation pts_l pts_sorted )) (PreH19 : (point_xy_sorted pts_sorted )) (PreH20 : (point_in_bound (Znth i pts_sorted inhabitant) )) (PreH21 : (andrew_lower_scan_inv pts_sorted lower i k )) (PreH22 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (lower)))) (andrew_lower_cont (pts_sorted) (i)) X )) (PreH23 : ((((@Zlength Point) (pts_sorted)) <= i) -> ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((k - 1 )) (((@Zlength Point) (lower))) (lower)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (k) (lower))) ((((@Zlength Point) (pts_sorted)) - 1 ))) X ))),
  ((&(((hull + (k * sizeof( "Point" ))))  # "Point" ->ₛ "x")) # Int  |-> (point_x ((Znth i pts_sorted inhabitant))))
  **  (PointArray.undef_seg hull (k + 1 ) (2 * n ) )
  **  ((&(((hull + (k * sizeof( "Point" ))))  # "Point" ->ₛ "y")) # Int  |-> (point_y ((Znth i pts_sorted inhabitant))))
  **  (PointArray.seg hull 0 k lower )
|--
  EX (lower_2: (@list Point)) ,
  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= (k + 1 )) ”
  &&  “ ((k + 1 ) <= (i + 1 )) ”
  &&  “ ((0 < (i + 1 )) -> (1 <= (k + 1 ))) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (((@Zlength Point) (pts_l)) = n) ”
  &&  “ (((@Zlength Point) (pts_sorted)) = n) ”
  &&  “ (points_in_bound pts_sorted ) ”
  &&  “ (point_permutation pts_l pts_sorted ) ”
  &&  “ (point_xy_sorted pts_sorted ) ”
  &&  “ (andrew_lower_scan_inv pts_sorted lower_2 (i + 1 ) (k + 1 ) ) ”
  &&  “ ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (lower_2)))) (andrew_lower_cont (pts_sorted) ((i + 1 ))) X ) ”
  &&  “ ((((@Zlength Point) (pts_sorted)) <= (i + 1 )) -> ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) (((k + 1 ) - 1 )) (((@Zlength Point) (lower_2))) (lower_2)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) ((k + 1 )) (lower_2))) ((((@Zlength Point) (pts_sorted)) - 1 ))) X )) ”
  &&  (PointArray.seg hull 0 (k + 1 ) lower_2 )
  **  (PointArray.undef_seg hull (k + 1 ) (2 * n ) )
).

Definition andrew_build_from_sorted_entail_wit_5 :=
(
forall (pts_l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pts: Z) (n: Z) (hull: Z) (pts_sorted: (@list Point)) (lower: (@list Point)) (i: Z) (k: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= k)) (PreH5 : (k <= i)) (PreH6 : ((0 < i) -> (1 <= k))) (PreH7 : (2 <= n)) (PreH8 : (n <= 50000)) (PreH9 : (((@Zlength Point) (pts_l)) = n)) (PreH10 : (((@Zlength Point) (pts_sorted)) = n)) (PreH11 : (points_in_bound pts_sorted )) (PreH12 : (point_permutation pts_l pts_sorted )) (PreH13 : (point_xy_sorted pts_sorted )) (PreH14 : (andrew_lower_scan_inv pts_sorted lower i k )) (PreH15 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (lower)))) (andrew_lower_cont (pts_sorted) (i)) X )) (PreH16 : ((((@Zlength Point) (pts_sorted)) <= i) -> ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((k - 1 )) (((@Zlength Point) (lower))) (lower)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (k) (lower))) ((((@Zlength Point) (pts_sorted)) - 1 ))) X ))),
  (PointArray.full pts n pts_sorted )
  **  (PointArray.seg hull 0 k lower )
  **  (PointArray.undef_seg hull k (2 * n ) )
|--
  EX (pts_sorted_2: (@list Point))  (hull_cur: (@list Point)) ,
  “ (0 <= ((n - 2 ) + 1 )) ”
  &&  “ (((n - 2 ) + 1 ) <= (n - 1 )) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= k) ”
  &&  “ (k <= (2 * n )) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (((@Zlength Point) (pts_l)) = n) ”
  &&  “ (((@Zlength Point) (pts_sorted_2)) = n) ”
  &&  “ (points_in_bound pts_sorted_2 ) ”
  &&  “ (point_permutation pts_l pts_sorted_2 ) ”
  &&  “ (point_xy_sorted pts_sorted_2 ) ”
  &&  “ (andrew_upper_scan_inv pts_sorted_2 hull_cur ((n - 2 ) + 1 ) k k ) ”
  &&  “ ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((k - 1 )) (((@Zlength Point) (hull_cur))) (hull_cur)))))) (andrew_upper_cont (pts_sorted_2) (((@sublist Point) (0) (k) (hull_cur))) (((n - 2 ) + 1 ))) X ) ”
  &&  (PointArray.full pts n pts_sorted_2 )
  **  (PointArray.seg hull 0 k hull_cur )
  **  (PointArray.undef_seg hull k (2 * n ) )
) \/
(
forall (pts_l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (n: Z) (pts_sorted: (@list Point)) (lower: (@list Point)) (i: Z) (k: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= k)) (PreH5 : (k <= i)) (PreH6 : ((0 < i) -> (1 <= k))) (PreH7 : (2 <= n)) (PreH8 : (n <= 50000)) (PreH9 : (((@Zlength Point) (pts_l)) = n)) (PreH10 : (((@Zlength Point) (pts_sorted)) = n)) (PreH11 : (points_in_bound pts_sorted )) (PreH12 : (point_permutation pts_l pts_sorted )) (PreH13 : (point_xy_sorted pts_sorted )) (PreH14 : (andrew_lower_scan_inv pts_sorted lower i k )) (PreH15 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (lower)))) (andrew_lower_cont (pts_sorted) (i)) X )) (PreH16 : ((((@Zlength Point) (pts_sorted)) <= i) -> ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((k - 1 )) (((@Zlength Point) (lower))) (lower)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (k) (lower))) ((((@Zlength Point) (pts_sorted)) - 1 ))) X ))),
  TT && emp 
|--
  “ ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((k - 1 )) (((@Zlength Point) (lower))) (lower)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (k) (lower))) (((n - 2 ) + 1 ))) X ) ”
  &&  “ (andrew_upper_scan_inv pts_sorted lower ((n - 2 ) + 1 ) k k ) ”
  &&  “ (2 <= k) ”
  &&  emp
).

Definition andrew_build_from_sorted_entail_wit_5_split_goal_1 :=
forall (pts_l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (n: Z) (pts_sorted: (@list Point)) (lower: (@list Point)) (i: Z) (k: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= k)) (PreH5 : (k <= i)) (PreH6 : ((0 < i) -> (1 <= k))) (PreH7 : (2 <= n)) (PreH8 : (n <= 50000)) (PreH9 : (((@Zlength Point) (pts_l)) = n)) (PreH10 : (((@Zlength Point) (pts_sorted)) = n)) (PreH11 : (points_in_bound pts_sorted )) (PreH12 : (point_permutation pts_l pts_sorted )) (PreH13 : (point_xy_sorted pts_sorted )) (PreH14 : (andrew_lower_scan_inv pts_sorted lower i k )) (PreH15 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (lower)))) (andrew_lower_cont (pts_sorted) (i)) X )) (PreH16 : ((((@Zlength Point) (pts_sorted)) <= i) -> ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((k - 1 )) (((@Zlength Point) (lower))) (lower)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (k) (lower))) ((((@Zlength Point) (pts_sorted)) - 1 ))) X ))),
  ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((k - 1 )) (((@Zlength Point) (lower))) (lower)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (k) (lower))) (((n - 2 ) + 1 ))) X )
.

Definition andrew_build_from_sorted_entail_wit_5_split_goal_2 :=
forall (pts_l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (n: Z) (pts_sorted: (@list Point)) (lower: (@list Point)) (i: Z) (k: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= k)) (PreH5 : (k <= i)) (PreH6 : ((0 < i) -> (1 <= k))) (PreH7 : (2 <= n)) (PreH8 : (n <= 50000)) (PreH9 : (((@Zlength Point) (pts_l)) = n)) (PreH10 : (((@Zlength Point) (pts_sorted)) = n)) (PreH11 : (points_in_bound pts_sorted )) (PreH12 : (point_permutation pts_l pts_sorted )) (PreH13 : (point_xy_sorted pts_sorted )) (PreH14 : (andrew_lower_scan_inv pts_sorted lower i k )) (PreH15 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (lower)))) (andrew_lower_cont (pts_sorted) (i)) X )) (PreH16 : ((((@Zlength Point) (pts_sorted)) <= i) -> ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((k - 1 )) (((@Zlength Point) (lower))) (lower)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (k) (lower))) ((((@Zlength Point) (pts_sorted)) - 1 ))) X ))),
  (andrew_upper_scan_inv pts_sorted lower ((n - 2 ) + 1 ) k k )
.

Definition andrew_build_from_sorted_entail_wit_5_split_goal_3 :=
forall (pts_l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (n: Z) (pts_sorted: (@list Point)) (lower: (@list Point)) (i: Z) (k: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= k)) (PreH5 : (k <= i)) (PreH6 : ((0 < i) -> (1 <= k))) (PreH7 : (2 <= n)) (PreH8 : (n <= 50000)) (PreH9 : (((@Zlength Point) (pts_l)) = n)) (PreH10 : (((@Zlength Point) (pts_sorted)) = n)) (PreH11 : (points_in_bound pts_sorted )) (PreH12 : (point_permutation pts_l pts_sorted )) (PreH13 : (point_xy_sorted pts_sorted )) (PreH14 : (andrew_lower_scan_inv pts_sorted lower i k )) (PreH15 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (lower)))) (andrew_lower_cont (pts_sorted) (i)) X )) (PreH16 : ((((@Zlength Point) (pts_sorted)) <= i) -> ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((k - 1 )) (((@Zlength Point) (lower))) (lower)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (k) (lower))) ((((@Zlength Point) (pts_sorted)) - 1 ))) X ))),
  (2 <= k)
.

Definition andrew_build_from_sorted_entail_wit_6 :=
(
forall (pts_l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pts: Z) (n: Z) (hull: Z) (pts_sorted: (@list Point)) (hull_cur: (@list Point)) (i: Z) (lower_n: Z) (k: Z)  `(Inhabited Point) (PreH1 : (i >= 0)) (PreH2 : (0 <= (i + 1 ))) (PreH3 : ((i + 1 ) <= (n - 1 ))) (PreH4 : (2 <= lower_n)) (PreH5 : (lower_n <= k)) (PreH6 : (k <= (2 * n ))) (PreH7 : (2 <= n)) (PreH8 : (n <= 50000)) (PreH9 : (((@Zlength Point) (pts_l)) = n)) (PreH10 : (((@Zlength Point) (pts_sorted)) = n)) (PreH11 : (points_in_bound pts_sorted )) (PreH12 : (point_permutation pts_l pts_sorted )) (PreH13 : (point_xy_sorted pts_sorted )) (PreH14 : (andrew_upper_scan_inv pts_sorted hull_cur (i + 1 ) k lower_n )) (PreH15 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((lower_n - 1 )) (((@Zlength Point) (hull_cur))) (hull_cur)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (lower_n) (hull_cur))) ((i + 1 ))) X )),
  (PointArray.full pts n pts_sorted )
  **  (PointArray.seg hull 0 k hull_cur )
  **  (PointArray.undef_seg hull k (2 * n ) )
|--
  EX (pts_sorted_2: (@list Point))  (hull_cur_2: (@list Point)) ,
  “ (0 <= i) ”
  &&  “ (i <= (n - 2 )) ”
  &&  “ (2 <= lower_n) ”
  &&  “ (lower_n <= k) ”
  &&  “ (k < (2 * n )) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (((@Zlength Point) (pts_l)) = n) ”
  &&  “ (((@Zlength Point) (pts_sorted_2)) = n) ”
  &&  “ (points_in_bound pts_sorted_2 ) ”
  &&  “ (point_permutation pts_l pts_sorted_2 ) ”
  &&  “ (point_xy_sorted pts_sorted_2 ) ”
  &&  “ (point_in_bound (Znth i pts_sorted_2 inhabitant) ) ”
  &&  “ (andrew_upper_scan_inv pts_sorted_2 hull_cur_2 (i + 1 ) k lower_n ) ”
  &&  “ ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((lower_n - 1 )) (((@Zlength Point) (hull_cur_2))) (hull_cur_2)))))) (andrew_upper_cont (pts_sorted_2) (((@sublist Point) (0) (lower_n) (hull_cur_2))) ((i + 1 ))) X ) ”
  &&  (PointArray.full pts n pts_sorted_2 )
  **  (PointArray.seg hull 0 k hull_cur_2 )
  **  (PointArray.undef_seg hull k (2 * n ) )
) \/
(
forall (pts_l: (@list Point)) (n: Z) (pts_sorted: (@list Point)) (hull_cur: (@list Point)) (i: Z) (lower_n: Z) (k: Z)  `(Inhabited Point) (PreH1 : (i >= 0)) (PreH2 : (0 <= (i + 1 ))) (PreH3 : ((i + 1 ) <= (n - 1 ))) (PreH4 : (2 <= lower_n)) (PreH5 : (lower_n <= k)) (PreH6 : (k <= (2 * n ))) (PreH7 : (2 <= n)) (PreH8 : (n <= 50000)) (PreH9 : (((@Zlength Point) (pts_l)) = n)) (PreH10 : (((@Zlength Point) (pts_sorted)) = n)) (PreH11 : (points_in_bound pts_sorted )) (PreH12 : (point_permutation pts_l pts_sorted )) (PreH13 : (point_xy_sorted pts_sorted )) (PreH14 : (andrew_upper_scan_inv pts_sorted hull_cur (i + 1 ) k lower_n )),
  TT && emp 
|--
  “ (point_in_bound (Znth i pts_sorted inhabitant) ) ”
  &&  “ (k < (2 * n )) ”
  &&  emp
).

Definition andrew_build_from_sorted_entail_wit_6_split_goal_1 :=
forall (pts_l: (@list Point)) (n: Z) (pts_sorted: (@list Point)) (hull_cur: (@list Point)) (i: Z) (lower_n: Z) (k: Z)  `(Inhabited Point) (PreH1 : (i >= 0)) (PreH2 : (0 <= (i + 1 ))) (PreH3 : ((i + 1 ) <= (n - 1 ))) (PreH4 : (2 <= lower_n)) (PreH5 : (lower_n <= k)) (PreH6 : (k <= (2 * n ))) (PreH7 : (2 <= n)) (PreH8 : (n <= 50000)) (PreH9 : (((@Zlength Point) (pts_l)) = n)) (PreH10 : (((@Zlength Point) (pts_sorted)) = n)) (PreH11 : (points_in_bound pts_sorted )) (PreH12 : (point_permutation pts_l pts_sorted )) (PreH13 : (point_xy_sorted pts_sorted )) (PreH14 : (andrew_upper_scan_inv pts_sorted hull_cur (i + 1 ) k lower_n )),
  (point_in_bound (Znth i pts_sorted inhabitant) )
.

Definition andrew_build_from_sorted_entail_wit_6_split_goal_2 :=
forall (pts_l: (@list Point)) (n: Z) (pts_sorted: (@list Point)) (hull_cur: (@list Point)) (i: Z) (lower_n: Z) (k: Z)  (PreH1 : (i >= 0)) (PreH2 : (0 <= (i + 1 ))) (PreH3 : ((i + 1 ) <= (n - 1 ))) (PreH4 : (2 <= lower_n)) (PreH5 : (lower_n <= k)) (PreH6 : (k <= (2 * n ))) (PreH7 : (2 <= n)) (PreH8 : (n <= 50000)) (PreH9 : (((@Zlength Point) (pts_l)) = n)) (PreH10 : (((@Zlength Point) (pts_sorted)) = n)) (PreH11 : (points_in_bound pts_sorted )) (PreH12 : (point_permutation pts_l pts_sorted )) (PreH13 : (point_xy_sorted pts_sorted )) (PreH14 : (andrew_upper_scan_inv pts_sorted hull_cur (i + 1 ) k lower_n )),
  (k < (2 * n ))
.

Definition andrew_build_from_sorted_entail_wit_7 :=
(
forall (pts_l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pts: Z) (n: Z) (hull: Z) (pts_sorted: (@list Point)) (hull_cur: (@list Point)) (i: Z) (lower_n: Z) (k: Z) (retval: Z)  `(Inhabited Point) (PreH1 : (retval <= 0)) (PreH2 : (retval = (point_cross_by_value ((point_x ((Znth ((k - 2 ) - 0 ) hull_cur inhabitant)))) ((point_y ((Znth ((k - 2 ) - 0 ) hull_cur inhabitant)))) ((point_x ((Znth ((k - 1 ) - 0 ) hull_cur inhabitant)))) ((point_y ((Znth ((k - 1 ) - 0 ) hull_cur inhabitant)))) ((point_x ((Znth i pts_sorted inhabitant)))) ((point_y ((Znth i pts_sorted inhabitant))))))) (PreH3 : (k > lower_n)) (PreH4 : (0 <= i)) (PreH5 : (i <= (n - 2 ))) (PreH6 : (2 <= lower_n)) (PreH7 : (lower_n <= k)) (PreH8 : (k < (2 * n ))) (PreH9 : (2 <= n)) (PreH10 : (n <= 50000)) (PreH11 : (((@Zlength Point) (pts_l)) = n)) (PreH12 : (((@Zlength Point) (pts_sorted)) = n)) (PreH13 : (points_in_bound pts_sorted )) (PreH14 : (point_permutation pts_l pts_sorted )) (PreH15 : (point_xy_sorted pts_sorted )) (PreH16 : (point_in_bound (Znth i pts_sorted inhabitant) )) (PreH17 : (andrew_upper_scan_inv pts_sorted hull_cur (i + 1 ) k lower_n )) (PreH18 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((lower_n - 1 )) (((@Zlength Point) (hull_cur))) (hull_cur)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (lower_n) (hull_cur))) ((i + 1 ))) X )),
  (PointArray.full pts n pts_sorted )
  **  (PointArray.seg hull 0 k hull_cur )
  **  (PointArray.undef_seg hull k (2 * n ) )
|--
  EX (pts_sorted_2: (@list Point))  (hull_cur_2: (@list Point)) ,
  “ (0 <= i) ”
  &&  “ (i <= (n - 2 )) ”
  &&  “ (2 <= lower_n) ”
  &&  “ (lower_n <= (k - 1 )) ”
  &&  “ ((k - 1 ) < (2 * n )) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (((@Zlength Point) (pts_l)) = n) ”
  &&  “ (((@Zlength Point) (pts_sorted_2)) = n) ”
  &&  “ (points_in_bound pts_sorted_2 ) ”
  &&  “ (point_permutation pts_l pts_sorted_2 ) ”
  &&  “ (point_xy_sorted pts_sorted_2 ) ”
  &&  “ (point_in_bound (Znth i pts_sorted_2 inhabitant) ) ”
  &&  “ (andrew_upper_scan_inv pts_sorted_2 hull_cur_2 (i + 1 ) (k - 1 ) lower_n ) ”
  &&  “ ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((lower_n - 1 )) (((@Zlength Point) (hull_cur_2))) (hull_cur_2)))))) (andrew_upper_cont (pts_sorted_2) (((@sublist Point) (0) (lower_n) (hull_cur_2))) ((i + 1 ))) X ) ”
  &&  (PointArray.full pts n pts_sorted_2 )
  **  (PointArray.seg hull 0 (k - 1 ) hull_cur_2 )
  **  (PointArray.undef_seg hull (k - 1 ) (2 * n ) )
) \/
(
forall (pts_l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (n: Z) (hull: Z) (pts_sorted: (@list Point)) (hull_cur: (@list Point)) (i: Z) (lower_n: Z) (k: Z) (retval: Z)  `(Inhabited Point) (PreH1 : (retval <= 0)) (PreH2 : (retval = (point_cross_by_value ((point_x ((Znth ((k - 2 ) - 0 ) hull_cur inhabitant)))) ((point_y ((Znth ((k - 2 ) - 0 ) hull_cur inhabitant)))) ((point_x ((Znth ((k - 1 ) - 0 ) hull_cur inhabitant)))) ((point_y ((Znth ((k - 1 ) - 0 ) hull_cur inhabitant)))) ((point_x ((Znth i pts_sorted inhabitant)))) ((point_y ((Znth i pts_sorted inhabitant))))))) (PreH3 : (k > lower_n)) (PreH4 : (0 <= i)) (PreH5 : (i <= (n - 2 ))) (PreH6 : (2 <= lower_n)) (PreH7 : (lower_n <= k)) (PreH8 : (k < (2 * n ))) (PreH9 : (2 <= n)) (PreH10 : (n <= 50000)) (PreH11 : (((@Zlength Point) (pts_l)) = n)) (PreH12 : (((@Zlength Point) (pts_sorted)) = n)) (PreH13 : (points_in_bound pts_sorted )) (PreH14 : (point_permutation pts_l pts_sorted )) (PreH15 : (point_xy_sorted pts_sorted )) (PreH16 : (point_in_bound (Znth i pts_sorted inhabitant) )) (PreH17 : (andrew_upper_scan_inv pts_sorted hull_cur (i + 1 ) k lower_n )) (PreH18 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((lower_n - 1 )) (((@Zlength Point) (hull_cur))) (hull_cur)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (lower_n) (hull_cur))) ((i + 1 ))) X )),
  (PointArray.seg hull 0 k hull_cur )
  **  (PointArray.undef_seg hull k (2 * n ) )
|--
  EX (hull_cur_2: (@list Point)) ,
  “ (0 <= i) ”
  &&  “ (i <= (n - 2 )) ”
  &&  “ (2 <= lower_n) ”
  &&  “ (lower_n <= (k - 1 )) ”
  &&  “ ((k - 1 ) < (2 * n )) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (((@Zlength Point) (pts_l)) = n) ”
  &&  “ (((@Zlength Point) (pts_sorted)) = n) ”
  &&  “ (points_in_bound pts_sorted ) ”
  &&  “ (point_permutation pts_l pts_sorted ) ”
  &&  “ (point_xy_sorted pts_sorted ) ”
  &&  “ (point_in_bound (Znth i pts_sorted inhabitant) ) ”
  &&  “ (andrew_upper_scan_inv pts_sorted hull_cur_2 (i + 1 ) (k - 1 ) lower_n ) ”
  &&  “ ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((lower_n - 1 )) (((@Zlength Point) (hull_cur_2))) (hull_cur_2)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (lower_n) (hull_cur_2))) ((i + 1 ))) X ) ”
  &&  (PointArray.seg hull 0 (k - 1 ) hull_cur_2 )
  **  (PointArray.undef_seg hull (k - 1 ) (2 * n ) )
).

Definition andrew_build_from_sorted_entail_wit_8_1 :=
(
forall (pts_l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pts: Z) (n: Z) (hull: Z) (pts_sorted: (@list Point)) (hull_cur: (@list Point)) (i: Z) (lower_n: Z) (k: Z)  `(Inhabited Point) (PreH1 : (k <= lower_n)) (PreH2 : (0 <= i)) (PreH3 : (i <= (n - 2 ))) (PreH4 : (2 <= lower_n)) (PreH5 : (lower_n <= k)) (PreH6 : (k < (2 * n ))) (PreH7 : (2 <= n)) (PreH8 : (n <= 50000)) (PreH9 : (((@Zlength Point) (pts_l)) = n)) (PreH10 : (((@Zlength Point) (pts_sorted)) = n)) (PreH11 : (points_in_bound pts_sorted )) (PreH12 : (point_permutation pts_l pts_sorted )) (PreH13 : (point_xy_sorted pts_sorted )) (PreH14 : (point_in_bound (Znth i pts_sorted inhabitant) )) (PreH15 : (andrew_upper_scan_inv pts_sorted hull_cur (i + 1 ) k lower_n )) (PreH16 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((lower_n - 1 )) (((@Zlength Point) (hull_cur))) (hull_cur)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (lower_n) (hull_cur))) ((i + 1 ))) X )),
  (PointArray.full pts n pts_sorted )
  **  ((&(((hull + (k * sizeof( "Point" ))))  # "Point" ->ₛ "x")) # Int  |-> (point_x ((Znth i pts_sorted inhabitant))))
  **  (PointArray.undef_seg hull (k + 1 ) (2 * n ) )
  **  ((&(((hull + (k * sizeof( "Point" ))))  # "Point" ->ₛ "y")) # Int  |-> (point_y ((Znth i pts_sorted inhabitant))))
  **  (PointArray.seg hull 0 k hull_cur )
|--
  EX (pts_sorted_2: (@list Point))  (hull_cur_2: (@list Point)) ,
  “ (0 <= ((i - 1 ) + 1 )) ”
  &&  “ (((i - 1 ) + 1 ) <= (n - 1 )) ”
  &&  “ (2 <= lower_n) ”
  &&  “ (lower_n <= (k + 1 )) ”
  &&  “ ((k + 1 ) <= (2 * n )) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (((@Zlength Point) (pts_l)) = n) ”
  &&  “ (((@Zlength Point) (pts_sorted_2)) = n) ”
  &&  “ (points_in_bound pts_sorted_2 ) ”
  &&  “ (point_permutation pts_l pts_sorted_2 ) ”
  &&  “ (point_xy_sorted pts_sorted_2 ) ”
  &&  “ (andrew_upper_scan_inv pts_sorted_2 hull_cur_2 ((i - 1 ) + 1 ) (k + 1 ) lower_n ) ”
  &&  “ ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((lower_n - 1 )) (((@Zlength Point) (hull_cur_2))) (hull_cur_2)))))) (andrew_upper_cont (pts_sorted_2) (((@sublist Point) (0) (lower_n) (hull_cur_2))) (((i - 1 ) + 1 ))) X ) ”
  &&  (PointArray.full pts n pts_sorted_2 )
  **  (PointArray.seg hull 0 (k + 1 ) hull_cur_2 )
  **  (PointArray.undef_seg hull (k + 1 ) (2 * n ) )
) \/
(
forall (pts_l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (n: Z) (hull: Z) (pts_sorted: (@list Point)) (hull_cur: (@list Point)) (i: Z) (lower_n: Z) (k: Z)  `(Inhabited Point) (PreH1 : ((point_y ((Znth i pts_sorted inhabitant))) <= INT_MAX)) (PreH2 : ((point_x ((Znth i pts_sorted inhabitant))) <= INT_MAX)) (PreH3 : ((point_y ((Znth i pts_sorted inhabitant))) >= INT_MIN)) (PreH4 : ((point_x ((Znth i pts_sorted inhabitant))) >= INT_MIN)) (PreH5 : (k <= lower_n)) (PreH6 : (0 <= i)) (PreH7 : (i <= (n - 2 ))) (PreH8 : (2 <= lower_n)) (PreH9 : (lower_n <= k)) (PreH10 : (k < (2 * n ))) (PreH11 : (2 <= n)) (PreH12 : (n <= 50000)) (PreH13 : (((@Zlength Point) (pts_l)) = n)) (PreH14 : (((@Zlength Point) (pts_sorted)) = n)) (PreH15 : (points_in_bound pts_sorted )) (PreH16 : (point_permutation pts_l pts_sorted )) (PreH17 : (point_xy_sorted pts_sorted )) (PreH18 : (point_in_bound (Znth i pts_sorted inhabitant) )) (PreH19 : (andrew_upper_scan_inv pts_sorted hull_cur (i + 1 ) k lower_n )) (PreH20 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((lower_n - 1 )) (((@Zlength Point) (hull_cur))) (hull_cur)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (lower_n) (hull_cur))) ((i + 1 ))) X )),
  ((&(((hull + (k * sizeof( "Point" ))))  # "Point" ->ₛ "x")) # Int  |-> (point_x ((Znth i pts_sorted inhabitant))))
  **  (PointArray.undef_seg hull (k + 1 ) (2 * n ) )
  **  ((&(((hull + (k * sizeof( "Point" ))))  # "Point" ->ₛ "y")) # Int  |-> (point_y ((Znth i pts_sorted inhabitant))))
  **  (PointArray.seg hull 0 k hull_cur )
|--
  EX (hull_cur_2: (@list Point)) ,
  “ (0 <= ((i - 1 ) + 1 )) ”
  &&  “ (((i - 1 ) + 1 ) <= (n - 1 )) ”
  &&  “ (2 <= lower_n) ”
  &&  “ (lower_n <= (k + 1 )) ”
  &&  “ ((k + 1 ) <= (2 * n )) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (((@Zlength Point) (pts_l)) = n) ”
  &&  “ (((@Zlength Point) (pts_sorted)) = n) ”
  &&  “ (points_in_bound pts_sorted ) ”
  &&  “ (point_permutation pts_l pts_sorted ) ”
  &&  “ (point_xy_sorted pts_sorted ) ”
  &&  “ (andrew_upper_scan_inv pts_sorted hull_cur_2 ((i - 1 ) + 1 ) (k + 1 ) lower_n ) ”
  &&  “ ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((lower_n - 1 )) (((@Zlength Point) (hull_cur_2))) (hull_cur_2)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (lower_n) (hull_cur_2))) (((i - 1 ) + 1 ))) X ) ”
  &&  (PointArray.seg hull 0 (k + 1 ) hull_cur_2 )
  **  (PointArray.undef_seg hull (k + 1 ) (2 * n ) )
).

Definition andrew_build_from_sorted_entail_wit_8_2 :=
(
forall (pts_l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pts: Z) (n: Z) (hull: Z) (pts_sorted: (@list Point)) (hull_cur: (@list Point)) (i: Z) (lower_n: Z) (k: Z) (retval: Z)  `(Inhabited Point) (PreH1 : (retval > 0)) (PreH2 : (retval = (point_cross_by_value ((point_x ((Znth ((k - 2 ) - 0 ) hull_cur inhabitant)))) ((point_y ((Znth ((k - 2 ) - 0 ) hull_cur inhabitant)))) ((point_x ((Znth ((k - 1 ) - 0 ) hull_cur inhabitant)))) ((point_y ((Znth ((k - 1 ) - 0 ) hull_cur inhabitant)))) ((point_x ((Znth i pts_sorted inhabitant)))) ((point_y ((Znth i pts_sorted inhabitant))))))) (PreH3 : (k > lower_n)) (PreH4 : (0 <= i)) (PreH5 : (i <= (n - 2 ))) (PreH6 : (2 <= lower_n)) (PreH7 : (lower_n <= k)) (PreH8 : (k < (2 * n ))) (PreH9 : (2 <= n)) (PreH10 : (n <= 50000)) (PreH11 : (((@Zlength Point) (pts_l)) = n)) (PreH12 : (((@Zlength Point) (pts_sorted)) = n)) (PreH13 : (points_in_bound pts_sorted )) (PreH14 : (point_permutation pts_l pts_sorted )) (PreH15 : (point_xy_sorted pts_sorted )) (PreH16 : (point_in_bound (Znth i pts_sorted inhabitant) )) (PreH17 : (andrew_upper_scan_inv pts_sorted hull_cur (i + 1 ) k lower_n )) (PreH18 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((lower_n - 1 )) (((@Zlength Point) (hull_cur))) (hull_cur)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (lower_n) (hull_cur))) ((i + 1 ))) X )),
  (PointArray.full pts n pts_sorted )
  **  ((&(((hull + (k * sizeof( "Point" ))))  # "Point" ->ₛ "x")) # Int  |-> (point_x ((Znth i pts_sorted inhabitant))))
  **  (PointArray.undef_seg hull (k + 1 ) (2 * n ) )
  **  ((&(((hull + (k * sizeof( "Point" ))))  # "Point" ->ₛ "y")) # Int  |-> (point_y ((Znth i pts_sorted inhabitant))))
  **  (PointArray.seg hull 0 k hull_cur )
|--
  EX (pts_sorted_2: (@list Point))  (hull_cur_2: (@list Point)) ,
  “ (0 <= ((i - 1 ) + 1 )) ”
  &&  “ (((i - 1 ) + 1 ) <= (n - 1 )) ”
  &&  “ (2 <= lower_n) ”
  &&  “ (lower_n <= (k + 1 )) ”
  &&  “ ((k + 1 ) <= (2 * n )) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (((@Zlength Point) (pts_l)) = n) ”
  &&  “ (((@Zlength Point) (pts_sorted_2)) = n) ”
  &&  “ (points_in_bound pts_sorted_2 ) ”
  &&  “ (point_permutation pts_l pts_sorted_2 ) ”
  &&  “ (point_xy_sorted pts_sorted_2 ) ”
  &&  “ (andrew_upper_scan_inv pts_sorted_2 hull_cur_2 ((i - 1 ) + 1 ) (k + 1 ) lower_n ) ”
  &&  “ ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((lower_n - 1 )) (((@Zlength Point) (hull_cur_2))) (hull_cur_2)))))) (andrew_upper_cont (pts_sorted_2) (((@sublist Point) (0) (lower_n) (hull_cur_2))) (((i - 1 ) + 1 ))) X ) ”
  &&  (PointArray.full pts n pts_sorted_2 )
  **  (PointArray.seg hull 0 (k + 1 ) hull_cur_2 )
  **  (PointArray.undef_seg hull (k + 1 ) (2 * n ) )
) \/
(
forall (pts_l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (n: Z) (hull: Z) (pts_sorted: (@list Point)) (hull_cur: (@list Point)) (i: Z) (lower_n: Z) (k: Z) (retval: Z)  `(Inhabited Point) (PreH1 : ((point_y ((Znth i pts_sorted inhabitant))) <= INT_MAX)) (PreH2 : ((point_x ((Znth i pts_sorted inhabitant))) <= INT_MAX)) (PreH3 : ((point_y ((Znth i pts_sorted inhabitant))) >= INT_MIN)) (PreH4 : ((point_x ((Znth i pts_sorted inhabitant))) >= INT_MIN)) (PreH5 : (retval > 0)) (PreH6 : (retval = (point_cross_by_value ((point_x ((Znth ((k - 2 ) - 0 ) hull_cur inhabitant)))) ((point_y ((Znth ((k - 2 ) - 0 ) hull_cur inhabitant)))) ((point_x ((Znth ((k - 1 ) - 0 ) hull_cur inhabitant)))) ((point_y ((Znth ((k - 1 ) - 0 ) hull_cur inhabitant)))) ((point_x ((Znth i pts_sorted inhabitant)))) ((point_y ((Znth i pts_sorted inhabitant))))))) (PreH7 : (k > lower_n)) (PreH8 : (0 <= i)) (PreH9 : (i <= (n - 2 ))) (PreH10 : (2 <= lower_n)) (PreH11 : (lower_n <= k)) (PreH12 : (k < (2 * n ))) (PreH13 : (2 <= n)) (PreH14 : (n <= 50000)) (PreH15 : (((@Zlength Point) (pts_l)) = n)) (PreH16 : (((@Zlength Point) (pts_sorted)) = n)) (PreH17 : (points_in_bound pts_sorted )) (PreH18 : (point_permutation pts_l pts_sorted )) (PreH19 : (point_xy_sorted pts_sorted )) (PreH20 : (point_in_bound (Znth i pts_sorted inhabitant) )) (PreH21 : (andrew_upper_scan_inv pts_sorted hull_cur (i + 1 ) k lower_n )) (PreH22 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((lower_n - 1 )) (((@Zlength Point) (hull_cur))) (hull_cur)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (lower_n) (hull_cur))) ((i + 1 ))) X )),
  ((&(((hull + (k * sizeof( "Point" ))))  # "Point" ->ₛ "x")) # Int  |-> (point_x ((Znth i pts_sorted inhabitant))))
  **  (PointArray.undef_seg hull (k + 1 ) (2 * n ) )
  **  ((&(((hull + (k * sizeof( "Point" ))))  # "Point" ->ₛ "y")) # Int  |-> (point_y ((Znth i pts_sorted inhabitant))))
  **  (PointArray.seg hull 0 k hull_cur )
|--
  EX (hull_cur_2: (@list Point)) ,
  “ (0 <= ((i - 1 ) + 1 )) ”
  &&  “ (((i - 1 ) + 1 ) <= (n - 1 )) ”
  &&  “ (2 <= lower_n) ”
  &&  “ (lower_n <= (k + 1 )) ”
  &&  “ ((k + 1 ) <= (2 * n )) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (((@Zlength Point) (pts_l)) = n) ”
  &&  “ (((@Zlength Point) (pts_sorted)) = n) ”
  &&  “ (points_in_bound pts_sorted ) ”
  &&  “ (point_permutation pts_l pts_sorted ) ”
  &&  “ (point_xy_sorted pts_sorted ) ”
  &&  “ (andrew_upper_scan_inv pts_sorted hull_cur_2 ((i - 1 ) + 1 ) (k + 1 ) lower_n ) ”
  &&  “ ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((lower_n - 1 )) (((@Zlength Point) (hull_cur_2))) (hull_cur_2)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (lower_n) (hull_cur_2))) (((i - 1 ) + 1 ))) X ) ”
  &&  (PointArray.seg hull 0 (k + 1 ) hull_cur_2 )
  **  (PointArray.undef_seg hull (k + 1 ) (2 * n ) )
).

Definition andrew_build_from_sorted_entail_wit_9 :=
(
forall (pts_l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pts: Z) (n: Z) (hull: Z) (pts_sorted: (@list Point)) (hull_cur: (@list Point)) (i: Z) (lower_n: Z) (k: Z)  (PreH1 : (i < 0)) (PreH2 : (0 <= (i + 1 ))) (PreH3 : ((i + 1 ) <= (n - 1 ))) (PreH4 : (2 <= lower_n)) (PreH5 : (lower_n <= k)) (PreH6 : (k <= (2 * n ))) (PreH7 : (2 <= n)) (PreH8 : (n <= 50000)) (PreH9 : (((@Zlength Point) (pts_l)) = n)) (PreH10 : (((@Zlength Point) (pts_sorted)) = n)) (PreH11 : (points_in_bound pts_sorted )) (PreH12 : (point_permutation pts_l pts_sorted )) (PreH13 : (point_xy_sorted pts_sorted )) (PreH14 : (andrew_upper_scan_inv pts_sorted hull_cur (i + 1 ) k lower_n )) (PreH15 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((lower_n - 1 )) (((@Zlength Point) (hull_cur))) (hull_cur)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (lower_n) (hull_cur))) ((i + 1 ))) X )),
  (PointArray.full pts n pts_sorted )
  **  (PointArray.seg hull 0 k hull_cur )
  **  (PointArray.undef_seg hull k (2 * n ) )
|--
  EX (pts_sorted_2: (@list Point))  (hull_out: (@list Point)) ,
  “ (2 <= (k - 1 )) ”
  &&  “ ((k - 1 ) <= (2 * n )) ”
  &&  “ (((@Zlength Point) (pts_l)) = n) ”
  &&  “ (((@Zlength Point) (pts_sorted_2)) = n) ”
  &&  “ (((@Zlength Point) (hull_out)) = (k - 1 )) ”
  &&  “ (points_in_bound pts_sorted_2 ) ”
  &&  “ (point_permutation pts_l pts_sorted_2 ) ”
  &&  “ (point_xy_sorted pts_sorted_2 ) ”
  &&  “ ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (hull_out)))) ((@Monad.ret ( StateRelMonad.M  (@list Point)) _ unit) (tt)) X ) ”
  &&  (PointArray.full pts n pts_sorted_2 )
  **  (PointArray.seg hull 0 (k - 1 ) hull_out )
  **  (PointArray.undef_seg hull (k - 1 ) (2 * n ) )
) \/
(
forall (pts_l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (n: Z) (hull: Z) (pts_sorted: (@list Point)) (hull_cur: (@list Point)) (i: Z) (lower_n: Z) (k: Z)  (PreH1 : (i < 0)) (PreH2 : (0 <= (i + 1 ))) (PreH3 : ((i + 1 ) <= (n - 1 ))) (PreH4 : (2 <= lower_n)) (PreH5 : (lower_n <= k)) (PreH6 : (k <= (2 * n ))) (PreH7 : (2 <= n)) (PreH8 : (n <= 50000)) (PreH9 : (((@Zlength Point) (pts_l)) = n)) (PreH10 : (((@Zlength Point) (pts_sorted)) = n)) (PreH11 : (points_in_bound pts_sorted )) (PreH12 : (point_permutation pts_l pts_sorted )) (PreH13 : (point_xy_sorted pts_sorted )) (PreH14 : (andrew_upper_scan_inv pts_sorted hull_cur (i + 1 ) k lower_n )) (PreH15 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((lower_n - 1 )) (((@Zlength Point) (hull_cur))) (hull_cur)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (lower_n) (hull_cur))) ((i + 1 ))) X )),
  (PointArray.seg hull 0 k hull_cur )
  **  (PointArray.undef_seg hull k (2 * n ) )
|--
  EX (hull_out: (@list Point)) ,
  “ (2 <= (k - 1 )) ”
  &&  “ ((k - 1 ) <= (2 * n )) ”
  &&  “ (((@Zlength Point) (pts_l)) = n) ”
  &&  “ (((@Zlength Point) (pts_sorted)) = n) ”
  &&  “ (((@Zlength Point) (hull_out)) = (k - 1 )) ”
  &&  “ (points_in_bound pts_sorted ) ”
  &&  “ (point_permutation pts_l pts_sorted ) ”
  &&  “ (point_xy_sorted pts_sorted ) ”
  &&  “ ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (hull_out)))) ((@Monad.ret ( StateRelMonad.M  (@list Point)) _ unit) (tt)) X ) ”
  &&  (PointArray.seg hull 0 (k - 1 ) hull_out )
  **  (PointArray.undef_seg hull (k - 1 ) (2 * n ) )
).

Definition andrew_build_from_sorted_return_wit_1 :=
forall (pts_l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pts: Z) (n: Z) (hull: Z) (pts_sorted: (@list Point)) (hull_out: (@list Point)) (k: Z)  (PreH1 : (2 <= k)) (PreH2 : (k <= (2 * n ))) (PreH3 : (((@Zlength Point) (pts_l)) = n)) (PreH4 : (((@Zlength Point) (pts_sorted)) = n)) (PreH5 : (((@Zlength Point) (hull_out)) = k)) (PreH6 : (points_in_bound pts_sorted )) (PreH7 : (point_permutation pts_l pts_sorted )) (PreH8 : (point_xy_sorted pts_sorted )) (PreH9 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (hull_out)))) ((@Monad.ret ( StateRelMonad.M  (@list Point)) _ unit) (tt)) X )),
  (PointArray.full pts n pts_sorted )
  **  (PointArray.seg hull 0 k hull_out )
  **  (PointArray.undef_seg hull k (2 * n ) )
|--
  EX (pts_out: (@list Point))  (hull_out_2: (@list Point)) ,
  “ (((@Zlength Point) (pts_out)) = n) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= (2 * n )) ”
  &&  “ (((@Zlength Point) (hull_out_2)) = k) ”
  &&  “ (points_in_bound pts_out ) ”
  &&  “ (point_permutation pts_l pts_out ) ”
  &&  “ (point_xy_sorted pts_out ) ”
  &&  “ ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (hull_out_2)))) ((@Monad.ret ( StateRelMonad.M  (@list Point)) _ unit) (tt)) X ) ”
  &&  (PointArray.full pts n pts_out )
  **  (PointArray.seg hull 0 k hull_out_2 )
  **  (PointArray.undef_seg hull k (2 * n ) )
.

Definition andrew_build_from_sorted_partial_solve_wit_1 :=
forall (pts_l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pts: Z) (n: Z) (hull: Z) (pts_sorted: (@list Point)) (lower: (@list Point)) (i: Z) (k: Z)  `(Inhabited Point) (PreH1 : (k >= 2)) (PreH2 : (0 <= i)) (PreH3 : (i < n)) (PreH4 : (0 <= k)) (PreH5 : (k <= i)) (PreH6 : ((0 < i) -> (1 <= k))) (PreH7 : (2 <= n)) (PreH8 : (n <= 50000)) (PreH9 : (((@Zlength Point) (pts_l)) = n)) (PreH10 : (((@Zlength Point) (pts_sorted)) = n)) (PreH11 : (points_in_bound pts_sorted )) (PreH12 : (point_permutation pts_l pts_sorted )) (PreH13 : (point_xy_sorted pts_sorted )) (PreH14 : (point_in_bound (Znth i pts_sorted inhabitant) )) (PreH15 : (andrew_lower_scan_inv pts_sorted lower i k )) (PreH16 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (lower)))) (andrew_lower_cont (pts_sorted) (i)) X )) (PreH17 : ((((@Zlength Point) (pts_sorted)) <= i) -> ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((k - 1 )) (((@Zlength Point) (lower))) (lower)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (k) (lower))) ((((@Zlength Point) (pts_sorted)) - 1 ))) X ))),
  (PointArray.full pts n pts_sorted )
  **  (PointArray.seg hull 0 k lower )
  **  (PointArray.undef_seg hull k (2 * n ) )
|--
  “ (k >= 2) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= i) ”
  &&  “ ((0 < i) -> (1 <= k)) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (((@Zlength Point) (pts_l)) = n) ”
  &&  “ (((@Zlength Point) (pts_sorted)) = n) ”
  &&  “ (points_in_bound pts_sorted ) ”
  &&  “ (point_permutation pts_l pts_sorted ) ”
  &&  “ (point_xy_sorted pts_sorted ) ”
  &&  “ (point_in_bound (Znth i pts_sorted inhabitant) ) ”
  &&  “ (andrew_lower_scan_inv pts_sorted lower i k ) ”
  &&  “ ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (lower)))) (andrew_lower_cont (pts_sorted) (i)) X ) ”
  &&  “ ((((@Zlength Point) (pts_sorted)) <= i) -> ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((k - 1 )) (((@Zlength Point) (lower))) (lower)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (k) (lower))) ((((@Zlength Point) (pts_sorted)) - 1 ))) X )) ”
  &&  ((&(((hull + ((k - 2 ) * sizeof( "Point" ))))  # "Point" ->ₛ "x")) # Int  |-> (point_x ((Znth ((k - 2 ) - 0 ) lower inhabitant))))
  **  (PointArray.missing_i hull (k - 2 ) 0 k lower )
  **  ((&(((hull + ((k - 2 ) * sizeof( "Point" ))))  # "Point" ->ₛ "y")) # Int  |-> (point_y ((Znth ((k - 2 ) - 0 ) lower inhabitant))))
  **  (PointArray.full pts n pts_sorted )
  **  (PointArray.undef_seg hull k (2 * n ) )
.

Definition andrew_build_from_sorted_partial_solve_wit_2 :=
forall (pts_l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pts: Z) (n: Z) (hull: Z) (pts_sorted: (@list Point)) (lower: (@list Point)) (i: Z) (k: Z)  `(Inhabited Point) (PreH1 : (k >= 2)) (PreH2 : (0 <= i)) (PreH3 : (i < n)) (PreH4 : (0 <= k)) (PreH5 : (k <= i)) (PreH6 : ((0 < i) -> (1 <= k))) (PreH7 : (2 <= n)) (PreH8 : (n <= 50000)) (PreH9 : (((@Zlength Point) (pts_l)) = n)) (PreH10 : (((@Zlength Point) (pts_sorted)) = n)) (PreH11 : (points_in_bound pts_sorted )) (PreH12 : (point_permutation pts_l pts_sorted )) (PreH13 : (point_xy_sorted pts_sorted )) (PreH14 : (point_in_bound (Znth i pts_sorted inhabitant) )) (PreH15 : (andrew_lower_scan_inv pts_sorted lower i k )) (PreH16 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (lower)))) (andrew_lower_cont (pts_sorted) (i)) X )) (PreH17 : ((((@Zlength Point) (pts_sorted)) <= i) -> ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((k - 1 )) (((@Zlength Point) (lower))) (lower)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (k) (lower))) ((((@Zlength Point) (pts_sorted)) - 1 ))) X ))),
  (PointArray.seg hull 0 k lower )
  **  (PointArray.full pts n pts_sorted )
  **  (PointArray.undef_seg hull k (2 * n ) )
|--
  “ (k >= 2) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= i) ”
  &&  “ ((0 < i) -> (1 <= k)) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (((@Zlength Point) (pts_l)) = n) ”
  &&  “ (((@Zlength Point) (pts_sorted)) = n) ”
  &&  “ (points_in_bound pts_sorted ) ”
  &&  “ (point_permutation pts_l pts_sorted ) ”
  &&  “ (point_xy_sorted pts_sorted ) ”
  &&  “ (point_in_bound (Znth i pts_sorted inhabitant) ) ”
  &&  “ (andrew_lower_scan_inv pts_sorted lower i k ) ”
  &&  “ ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (lower)))) (andrew_lower_cont (pts_sorted) (i)) X ) ”
  &&  “ ((((@Zlength Point) (pts_sorted)) <= i) -> ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((k - 1 )) (((@Zlength Point) (lower))) (lower)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (k) (lower))) ((((@Zlength Point) (pts_sorted)) - 1 ))) X )) ”
  &&  ((&(((hull + ((k - 2 ) * sizeof( "Point" ))))  # "Point" ->ₛ "y")) # Int  |-> (point_y ((Znth ((k - 2 ) - 0 ) lower inhabitant))))
  **  (PointArray.missing_i hull (k - 2 ) 0 k lower )
  **  ((&(((hull + ((k - 2 ) * sizeof( "Point" ))))  # "Point" ->ₛ "x")) # Int  |-> (point_x ((Znth ((k - 2 ) - 0 ) lower inhabitant))))
  **  (PointArray.full pts n pts_sorted )
  **  (PointArray.undef_seg hull k (2 * n ) )
.

Definition andrew_build_from_sorted_partial_solve_wit_3 :=
forall (pts_l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pts: Z) (n: Z) (hull: Z) (pts_sorted: (@list Point)) (lower: (@list Point)) (i: Z) (k: Z)  `(Inhabited Point) (PreH1 : (k >= 2)) (PreH2 : (0 <= i)) (PreH3 : (i < n)) (PreH4 : (0 <= k)) (PreH5 : (k <= i)) (PreH6 : ((0 < i) -> (1 <= k))) (PreH7 : (2 <= n)) (PreH8 : (n <= 50000)) (PreH9 : (((@Zlength Point) (pts_l)) = n)) (PreH10 : (((@Zlength Point) (pts_sorted)) = n)) (PreH11 : (points_in_bound pts_sorted )) (PreH12 : (point_permutation pts_l pts_sorted )) (PreH13 : (point_xy_sorted pts_sorted )) (PreH14 : (point_in_bound (Znth i pts_sorted inhabitant) )) (PreH15 : (andrew_lower_scan_inv pts_sorted lower i k )) (PreH16 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (lower)))) (andrew_lower_cont (pts_sorted) (i)) X )) (PreH17 : ((((@Zlength Point) (pts_sorted)) <= i) -> ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((k - 1 )) (((@Zlength Point) (lower))) (lower)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (k) (lower))) ((((@Zlength Point) (pts_sorted)) - 1 ))) X ))),
  (PointArray.seg hull 0 k lower )
  **  (PointArray.full pts n pts_sorted )
  **  (PointArray.undef_seg hull k (2 * n ) )
|--
  “ (k >= 2) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= i) ”
  &&  “ ((0 < i) -> (1 <= k)) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (((@Zlength Point) (pts_l)) = n) ”
  &&  “ (((@Zlength Point) (pts_sorted)) = n) ”
  &&  “ (points_in_bound pts_sorted ) ”
  &&  “ (point_permutation pts_l pts_sorted ) ”
  &&  “ (point_xy_sorted pts_sorted ) ”
  &&  “ (point_in_bound (Znth i pts_sorted inhabitant) ) ”
  &&  “ (andrew_lower_scan_inv pts_sorted lower i k ) ”
  &&  “ ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (lower)))) (andrew_lower_cont (pts_sorted) (i)) X ) ”
  &&  “ ((((@Zlength Point) (pts_sorted)) <= i) -> ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((k - 1 )) (((@Zlength Point) (lower))) (lower)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (k) (lower))) ((((@Zlength Point) (pts_sorted)) - 1 ))) X )) ”
  &&  ((&(((hull + ((k - 1 ) * sizeof( "Point" ))))  # "Point" ->ₛ "x")) # Int  |-> (point_x ((Znth ((k - 1 ) - 0 ) lower inhabitant))))
  **  (PointArray.missing_i hull (k - 1 ) 0 k lower )
  **  ((&(((hull + ((k - 1 ) * sizeof( "Point" ))))  # "Point" ->ₛ "y")) # Int  |-> (point_y ((Znth ((k - 1 ) - 0 ) lower inhabitant))))
  **  (PointArray.full pts n pts_sorted )
  **  (PointArray.undef_seg hull k (2 * n ) )
.

Definition andrew_build_from_sorted_partial_solve_wit_4 :=
forall (pts_l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pts: Z) (n: Z) (hull: Z) (pts_sorted: (@list Point)) (lower: (@list Point)) (i: Z) (k: Z)  `(Inhabited Point) (PreH1 : (k >= 2)) (PreH2 : (0 <= i)) (PreH3 : (i < n)) (PreH4 : (0 <= k)) (PreH5 : (k <= i)) (PreH6 : ((0 < i) -> (1 <= k))) (PreH7 : (2 <= n)) (PreH8 : (n <= 50000)) (PreH9 : (((@Zlength Point) (pts_l)) = n)) (PreH10 : (((@Zlength Point) (pts_sorted)) = n)) (PreH11 : (points_in_bound pts_sorted )) (PreH12 : (point_permutation pts_l pts_sorted )) (PreH13 : (point_xy_sorted pts_sorted )) (PreH14 : (point_in_bound (Znth i pts_sorted inhabitant) )) (PreH15 : (andrew_lower_scan_inv pts_sorted lower i k )) (PreH16 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (lower)))) (andrew_lower_cont (pts_sorted) (i)) X )) (PreH17 : ((((@Zlength Point) (pts_sorted)) <= i) -> ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((k - 1 )) (((@Zlength Point) (lower))) (lower)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (k) (lower))) ((((@Zlength Point) (pts_sorted)) - 1 ))) X ))),
  (PointArray.seg hull 0 k lower )
  **  (PointArray.full pts n pts_sorted )
  **  (PointArray.undef_seg hull k (2 * n ) )
|--
  “ (k >= 2) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= i) ”
  &&  “ ((0 < i) -> (1 <= k)) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (((@Zlength Point) (pts_l)) = n) ”
  &&  “ (((@Zlength Point) (pts_sorted)) = n) ”
  &&  “ (points_in_bound pts_sorted ) ”
  &&  “ (point_permutation pts_l pts_sorted ) ”
  &&  “ (point_xy_sorted pts_sorted ) ”
  &&  “ (point_in_bound (Znth i pts_sorted inhabitant) ) ”
  &&  “ (andrew_lower_scan_inv pts_sorted lower i k ) ”
  &&  “ ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (lower)))) (andrew_lower_cont (pts_sorted) (i)) X ) ”
  &&  “ ((((@Zlength Point) (pts_sorted)) <= i) -> ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((k - 1 )) (((@Zlength Point) (lower))) (lower)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (k) (lower))) ((((@Zlength Point) (pts_sorted)) - 1 ))) X )) ”
  &&  ((&(((hull + ((k - 1 ) * sizeof( "Point" ))))  # "Point" ->ₛ "y")) # Int  |-> (point_y ((Znth ((k - 1 ) - 0 ) lower inhabitant))))
  **  (PointArray.missing_i hull (k - 1 ) 0 k lower )
  **  ((&(((hull + ((k - 1 ) * sizeof( "Point" ))))  # "Point" ->ₛ "x")) # Int  |-> (point_x ((Znth ((k - 1 ) - 0 ) lower inhabitant))))
  **  (PointArray.full pts n pts_sorted )
  **  (PointArray.undef_seg hull k (2 * n ) )
.

Definition andrew_build_from_sorted_partial_solve_wit_5 :=
forall (pts_l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pts: Z) (n: Z) (hull: Z) (pts_sorted: (@list Point)) (lower: (@list Point)) (i: Z) (k: Z)  `(Inhabited Point) (PreH1 : (k >= 2)) (PreH2 : (0 <= i)) (PreH3 : (i < n)) (PreH4 : (0 <= k)) (PreH5 : (k <= i)) (PreH6 : ((0 < i) -> (1 <= k))) (PreH7 : (2 <= n)) (PreH8 : (n <= 50000)) (PreH9 : (((@Zlength Point) (pts_l)) = n)) (PreH10 : (((@Zlength Point) (pts_sorted)) = n)) (PreH11 : (points_in_bound pts_sorted )) (PreH12 : (point_permutation pts_l pts_sorted )) (PreH13 : (point_xy_sorted pts_sorted )) (PreH14 : (point_in_bound (Znth i pts_sorted inhabitant) )) (PreH15 : (andrew_lower_scan_inv pts_sorted lower i k )) (PreH16 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (lower)))) (andrew_lower_cont (pts_sorted) (i)) X )) (PreH17 : ((((@Zlength Point) (pts_sorted)) <= i) -> ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((k - 1 )) (((@Zlength Point) (lower))) (lower)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (k) (lower))) ((((@Zlength Point) (pts_sorted)) - 1 ))) X ))),
  (PointArray.seg hull 0 k lower )
  **  (PointArray.full pts n pts_sorted )
  **  (PointArray.undef_seg hull k (2 * n ) )
|--
  “ (k >= 2) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= i) ”
  &&  “ ((0 < i) -> (1 <= k)) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (((@Zlength Point) (pts_l)) = n) ”
  &&  “ (((@Zlength Point) (pts_sorted)) = n) ”
  &&  “ (points_in_bound pts_sorted ) ”
  &&  “ (point_permutation pts_l pts_sorted ) ”
  &&  “ (point_xy_sorted pts_sorted ) ”
  &&  “ (point_in_bound (Znth i pts_sorted inhabitant) ) ”
  &&  “ (andrew_lower_scan_inv pts_sorted lower i k ) ”
  &&  “ ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (lower)))) (andrew_lower_cont (pts_sorted) (i)) X ) ”
  &&  “ ((((@Zlength Point) (pts_sorted)) <= i) -> ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((k - 1 )) (((@Zlength Point) (lower))) (lower)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (k) (lower))) ((((@Zlength Point) (pts_sorted)) - 1 ))) X )) ”
  &&  ((&(((pts + (i * sizeof( "Point" ))))  # "Point" ->ₛ "x")) # Int  |-> (point_x ((Znth i pts_sorted inhabitant))))
  **  (PointArray.missing_i pts i 0 n pts_sorted )
  **  ((&(((pts + (i * sizeof( "Point" ))))  # "Point" ->ₛ "y")) # Int  |-> (point_y ((Znth i pts_sorted inhabitant))))
  **  (PointArray.seg hull 0 k lower )
  **  (PointArray.undef_seg hull k (2 * n ) )
.

Definition andrew_build_from_sorted_partial_solve_wit_6 :=
forall (pts_l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pts: Z) (n: Z) (hull: Z) (pts_sorted: (@list Point)) (lower: (@list Point)) (i: Z) (k: Z)  `(Inhabited Point) (PreH1 : (k >= 2)) (PreH2 : (0 <= i)) (PreH3 : (i < n)) (PreH4 : (0 <= k)) (PreH5 : (k <= i)) (PreH6 : ((0 < i) -> (1 <= k))) (PreH7 : (2 <= n)) (PreH8 : (n <= 50000)) (PreH9 : (((@Zlength Point) (pts_l)) = n)) (PreH10 : (((@Zlength Point) (pts_sorted)) = n)) (PreH11 : (points_in_bound pts_sorted )) (PreH12 : (point_permutation pts_l pts_sorted )) (PreH13 : (point_xy_sorted pts_sorted )) (PreH14 : (point_in_bound (Znth i pts_sorted inhabitant) )) (PreH15 : (andrew_lower_scan_inv pts_sorted lower i k )) (PreH16 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (lower)))) (andrew_lower_cont (pts_sorted) (i)) X )) (PreH17 : ((((@Zlength Point) (pts_sorted)) <= i) -> ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((k - 1 )) (((@Zlength Point) (lower))) (lower)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (k) (lower))) ((((@Zlength Point) (pts_sorted)) - 1 ))) X ))),
  (PointArray.full pts n pts_sorted )
  **  (PointArray.seg hull 0 k lower )
  **  (PointArray.undef_seg hull k (2 * n ) )
|--
  “ (k >= 2) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= i) ”
  &&  “ ((0 < i) -> (1 <= k)) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (((@Zlength Point) (pts_l)) = n) ”
  &&  “ (((@Zlength Point) (pts_sorted)) = n) ”
  &&  “ (points_in_bound pts_sorted ) ”
  &&  “ (point_permutation pts_l pts_sorted ) ”
  &&  “ (point_xy_sorted pts_sorted ) ”
  &&  “ (point_in_bound (Znth i pts_sorted inhabitant) ) ”
  &&  “ (andrew_lower_scan_inv pts_sorted lower i k ) ”
  &&  “ ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (lower)))) (andrew_lower_cont (pts_sorted) (i)) X ) ”
  &&  “ ((((@Zlength Point) (pts_sorted)) <= i) -> ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((k - 1 )) (((@Zlength Point) (lower))) (lower)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (k) (lower))) ((((@Zlength Point) (pts_sorted)) - 1 ))) X )) ”
  &&  ((&(((pts + (i * sizeof( "Point" ))))  # "Point" ->ₛ "y")) # Int  |-> (point_y ((Znth i pts_sorted inhabitant))))
  **  (PointArray.missing_i pts i 0 n pts_sorted )
  **  ((&(((pts + (i * sizeof( "Point" ))))  # "Point" ->ₛ "x")) # Int  |-> (point_x ((Znth i pts_sorted inhabitant))))
  **  (PointArray.seg hull 0 k lower )
  **  (PointArray.undef_seg hull k (2 * n ) )
.

Definition andrew_build_from_sorted_partial_solve_wit_7_pure :=
(
forall (pts_l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pts: Z) (n: Z) (hull: Z) (pts_sorted: (@list Point)) (lower: (@list Point)) (i: Z) (k: Z)  `(Inhabited Point) (PreH1 : (k >= 2)) (PreH2 : (0 <= i)) (PreH3 : (i < n)) (PreH4 : (0 <= k)) (PreH5 : (k <= i)) (PreH6 : ((0 < i) -> (1 <= k))) (PreH7 : (2 <= n)) (PreH8 : (n <= 50000)) (PreH9 : (((@Zlength Point) (pts_l)) = n)) (PreH10 : (((@Zlength Point) (pts_sorted)) = n)) (PreH11 : (points_in_bound pts_sorted )) (PreH12 : (point_permutation pts_l pts_sorted )) (PreH13 : (point_xy_sorted pts_sorted )) (PreH14 : (point_in_bound (Znth i pts_sorted inhabitant) )) (PreH15 : (andrew_lower_scan_inv pts_sorted lower i k )) (PreH16 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (lower)))) (andrew_lower_cont (pts_sorted) (i)) X )) (PreH17 : ((((@Zlength Point) (pts_sorted)) <= i) -> ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((k - 1 )) (((@Zlength Point) (lower))) (lower)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (k) (lower))) ((((@Zlength Point) (pts_sorted)) - 1 ))) X ))),
  (PointArray.full pts n pts_sorted )
  **  (PointArray.seg hull 0 k lower )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  (PointArray.undef_seg hull k (2 * n ) )
|--
  “ ((point_y ((Znth i pts_sorted inhabitant))) <= point_bound) ”
  &&  “ ((-point_bound) <= (point_y ((Znth i pts_sorted inhabitant)))) ”
  &&  “ ((point_x ((Znth i pts_sorted inhabitant))) <= point_bound) ”
  &&  “ ((-point_bound) <= (point_x ((Znth i pts_sorted inhabitant)))) ”
  &&  “ ((point_y ((Znth ((k - 1 ) - 0 ) lower inhabitant))) <= point_bound) ”
  &&  “ ((-point_bound) <= (point_y ((Znth ((k - 1 ) - 0 ) lower inhabitant)))) ”
  &&  “ ((point_x ((Znth ((k - 1 ) - 0 ) lower inhabitant))) <= point_bound) ”
  &&  “ ((-point_bound) <= (point_x ((Znth ((k - 1 ) - 0 ) lower inhabitant)))) ”
  &&  “ ((point_y ((Znth ((k - 2 ) - 0 ) lower inhabitant))) <= point_bound) ”
  &&  “ ((-point_bound) <= (point_y ((Znth ((k - 2 ) - 0 ) lower inhabitant)))) ”
  &&  “ ((point_x ((Znth ((k - 2 ) - 0 ) lower inhabitant))) <= point_bound) ”
  &&  “ ((-point_bound) <= (point_x ((Znth ((k - 2 ) - 0 ) lower inhabitant)))) ”
) \/
(
forall (pts_l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pts: Z) (n: Z) (hull: Z) (pts_sorted: (@list Point)) (lower: (@list Point)) (i: Z) (k: Z)  `(Inhabited Point) (PreH1 : (k <= INT_MAX)) (PreH2 : (n <= INT_MAX)) (PreH3 : (i <= INT_MAX)) (PreH4 : (k >= INT_MIN)) (PreH5 : (n >= INT_MIN)) (PreH6 : (i >= INT_MIN)) (PreH7 : (k >= 2)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= k)) (PreH11 : (k <= i)) (PreH12 : ((0 < i) -> (1 <= k))) (PreH13 : (2 <= n)) (PreH14 : (n <= 50000)) (PreH15 : (((@Zlength Point) (pts_l)) = n)) (PreH16 : (((@Zlength Point) (pts_sorted)) = n)) (PreH17 : (points_in_bound pts_sorted )) (PreH18 : (point_permutation pts_l pts_sorted )) (PreH19 : (point_xy_sorted pts_sorted )) (PreH20 : (point_in_bound (Znth i pts_sorted inhabitant) )) (PreH21 : (andrew_lower_scan_inv pts_sorted lower i k )) (PreH22 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (lower)))) (andrew_lower_cont (pts_sorted) (i)) X )) (PreH23 : ((((@Zlength Point) (pts_sorted)) <= i) -> ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((k - 1 )) (((@Zlength Point) (lower))) (lower)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (k) (lower))) ((((@Zlength Point) (pts_sorted)) - 1 ))) X ))),
  (PointArray.full pts n pts_sorted )
  **  (PointArray.seg hull 0 k lower )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  (PointArray.undef_seg hull k (2 * n ) )
|--
  “ ((-point_bound) <= (point_x ((Znth ((k - 2 ) - 0 ) lower inhabitant)))) ”
  &&  “ ((point_x ((Znth ((k - 2 ) - 0 ) lower inhabitant))) <= point_bound) ”
  &&  “ ((-point_bound) <= (point_y ((Znth ((k - 2 ) - 0 ) lower inhabitant)))) ”
  &&  “ ((point_y ((Znth ((k - 2 ) - 0 ) lower inhabitant))) <= point_bound) ”
  &&  “ ((-point_bound) <= (point_x ((Znth ((k - 1 ) - 0 ) lower inhabitant)))) ”
  &&  “ ((point_x ((Znth ((k - 1 ) - 0 ) lower inhabitant))) <= point_bound) ”
  &&  “ ((-point_bound) <= (point_y ((Znth ((k - 1 ) - 0 ) lower inhabitant)))) ”
  &&  “ ((point_y ((Znth ((k - 1 ) - 0 ) lower inhabitant))) <= point_bound) ”
  &&  “ ((-point_bound) <= (point_x ((Znth i pts_sorted inhabitant)))) ”
  &&  “ ((point_x ((Znth i pts_sorted inhabitant))) <= point_bound) ”
  &&  “ ((-point_bound) <= (point_y ((Znth i pts_sorted inhabitant)))) ”
  &&  “ ((point_y ((Znth i pts_sorted inhabitant))) <= point_bound) ”
).

Definition andrew_build_from_sorted_partial_solve_wit_7_pure_split_goal_1 :=
forall (pts_l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pts: Z) (n: Z) (hull: Z) (pts_sorted: (@list Point)) (lower: (@list Point)) (i: Z) (k: Z)  `(Inhabited Point) (PreH1 : (k <= INT_MAX)) (PreH2 : (n <= INT_MAX)) (PreH3 : (i <= INT_MAX)) (PreH4 : (k >= INT_MIN)) (PreH5 : (n >= INT_MIN)) (PreH6 : (i >= INT_MIN)) (PreH7 : (k >= 2)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= k)) (PreH11 : (k <= i)) (PreH12 : ((0 < i) -> (1 <= k))) (PreH13 : (2 <= n)) (PreH14 : (n <= 50000)) (PreH15 : (((@Zlength Point) (pts_l)) = n)) (PreH16 : (((@Zlength Point) (pts_sorted)) = n)) (PreH17 : (points_in_bound pts_sorted )) (PreH18 : (point_permutation pts_l pts_sorted )) (PreH19 : (point_xy_sorted pts_sorted )) (PreH20 : (point_in_bound (Znth i pts_sorted inhabitant) )) (PreH21 : (andrew_lower_scan_inv pts_sorted lower i k )) (PreH22 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (lower)))) (andrew_lower_cont (pts_sorted) (i)) X )) (PreH23 : ((((@Zlength Point) (pts_sorted)) <= i) -> ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((k - 1 )) (((@Zlength Point) (lower))) (lower)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (k) (lower))) ((((@Zlength Point) (pts_sorted)) - 1 ))) X ))),
  (PointArray.full pts n pts_sorted )
  **  (PointArray.seg hull 0 k lower )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  (PointArray.undef_seg hull k (2 * n ) )
|--
  “ ((-point_bound) <= (point_x ((Znth ((k - 2 ) - 0 ) lower inhabitant)))) ”
.

Definition andrew_build_from_sorted_partial_solve_wit_7_pure_split_goal_2 :=
forall (pts_l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pts: Z) (n: Z) (hull: Z) (pts_sorted: (@list Point)) (lower: (@list Point)) (i: Z) (k: Z)  `(Inhabited Point) (PreH1 : (k <= INT_MAX)) (PreH2 : (n <= INT_MAX)) (PreH3 : (i <= INT_MAX)) (PreH4 : (k >= INT_MIN)) (PreH5 : (n >= INT_MIN)) (PreH6 : (i >= INT_MIN)) (PreH7 : (k >= 2)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= k)) (PreH11 : (k <= i)) (PreH12 : ((0 < i) -> (1 <= k))) (PreH13 : (2 <= n)) (PreH14 : (n <= 50000)) (PreH15 : (((@Zlength Point) (pts_l)) = n)) (PreH16 : (((@Zlength Point) (pts_sorted)) = n)) (PreH17 : (points_in_bound pts_sorted )) (PreH18 : (point_permutation pts_l pts_sorted )) (PreH19 : (point_xy_sorted pts_sorted )) (PreH20 : (point_in_bound (Znth i pts_sorted inhabitant) )) (PreH21 : (andrew_lower_scan_inv pts_sorted lower i k )) (PreH22 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (lower)))) (andrew_lower_cont (pts_sorted) (i)) X )) (PreH23 : ((((@Zlength Point) (pts_sorted)) <= i) -> ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((k - 1 )) (((@Zlength Point) (lower))) (lower)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (k) (lower))) ((((@Zlength Point) (pts_sorted)) - 1 ))) X ))),
  (PointArray.full pts n pts_sorted )
  **  (PointArray.seg hull 0 k lower )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  (PointArray.undef_seg hull k (2 * n ) )
|--
  “ ((point_x ((Znth ((k - 2 ) - 0 ) lower inhabitant))) <= point_bound) ”
.

Definition andrew_build_from_sorted_partial_solve_wit_7_pure_split_goal_3 :=
forall (pts_l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pts: Z) (n: Z) (hull: Z) (pts_sorted: (@list Point)) (lower: (@list Point)) (i: Z) (k: Z)  `(Inhabited Point) (PreH1 : (k <= INT_MAX)) (PreH2 : (n <= INT_MAX)) (PreH3 : (i <= INT_MAX)) (PreH4 : (k >= INT_MIN)) (PreH5 : (n >= INT_MIN)) (PreH6 : (i >= INT_MIN)) (PreH7 : (k >= 2)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= k)) (PreH11 : (k <= i)) (PreH12 : ((0 < i) -> (1 <= k))) (PreH13 : (2 <= n)) (PreH14 : (n <= 50000)) (PreH15 : (((@Zlength Point) (pts_l)) = n)) (PreH16 : (((@Zlength Point) (pts_sorted)) = n)) (PreH17 : (points_in_bound pts_sorted )) (PreH18 : (point_permutation pts_l pts_sorted )) (PreH19 : (point_xy_sorted pts_sorted )) (PreH20 : (point_in_bound (Znth i pts_sorted inhabitant) )) (PreH21 : (andrew_lower_scan_inv pts_sorted lower i k )) (PreH22 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (lower)))) (andrew_lower_cont (pts_sorted) (i)) X )) (PreH23 : ((((@Zlength Point) (pts_sorted)) <= i) -> ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((k - 1 )) (((@Zlength Point) (lower))) (lower)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (k) (lower))) ((((@Zlength Point) (pts_sorted)) - 1 ))) X ))),
  (PointArray.full pts n pts_sorted )
  **  (PointArray.seg hull 0 k lower )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  (PointArray.undef_seg hull k (2 * n ) )
|--
  “ ((-point_bound) <= (point_y ((Znth ((k - 2 ) - 0 ) lower inhabitant)))) ”
.

Definition andrew_build_from_sorted_partial_solve_wit_7_pure_split_goal_4 :=
forall (pts_l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pts: Z) (n: Z) (hull: Z) (pts_sorted: (@list Point)) (lower: (@list Point)) (i: Z) (k: Z)  `(Inhabited Point) (PreH1 : (k <= INT_MAX)) (PreH2 : (n <= INT_MAX)) (PreH3 : (i <= INT_MAX)) (PreH4 : (k >= INT_MIN)) (PreH5 : (n >= INT_MIN)) (PreH6 : (i >= INT_MIN)) (PreH7 : (k >= 2)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= k)) (PreH11 : (k <= i)) (PreH12 : ((0 < i) -> (1 <= k))) (PreH13 : (2 <= n)) (PreH14 : (n <= 50000)) (PreH15 : (((@Zlength Point) (pts_l)) = n)) (PreH16 : (((@Zlength Point) (pts_sorted)) = n)) (PreH17 : (points_in_bound pts_sorted )) (PreH18 : (point_permutation pts_l pts_sorted )) (PreH19 : (point_xy_sorted pts_sorted )) (PreH20 : (point_in_bound (Znth i pts_sorted inhabitant) )) (PreH21 : (andrew_lower_scan_inv pts_sorted lower i k )) (PreH22 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (lower)))) (andrew_lower_cont (pts_sorted) (i)) X )) (PreH23 : ((((@Zlength Point) (pts_sorted)) <= i) -> ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((k - 1 )) (((@Zlength Point) (lower))) (lower)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (k) (lower))) ((((@Zlength Point) (pts_sorted)) - 1 ))) X ))),
  (PointArray.full pts n pts_sorted )
  **  (PointArray.seg hull 0 k lower )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  (PointArray.undef_seg hull k (2 * n ) )
|--
  “ ((point_y ((Znth ((k - 2 ) - 0 ) lower inhabitant))) <= point_bound) ”
.

Definition andrew_build_from_sorted_partial_solve_wit_7_pure_split_goal_5 :=
forall (pts_l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pts: Z) (n: Z) (hull: Z) (pts_sorted: (@list Point)) (lower: (@list Point)) (i: Z) (k: Z)  `(Inhabited Point) (PreH1 : (k <= INT_MAX)) (PreH2 : (n <= INT_MAX)) (PreH3 : (i <= INT_MAX)) (PreH4 : (k >= INT_MIN)) (PreH5 : (n >= INT_MIN)) (PreH6 : (i >= INT_MIN)) (PreH7 : (k >= 2)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= k)) (PreH11 : (k <= i)) (PreH12 : ((0 < i) -> (1 <= k))) (PreH13 : (2 <= n)) (PreH14 : (n <= 50000)) (PreH15 : (((@Zlength Point) (pts_l)) = n)) (PreH16 : (((@Zlength Point) (pts_sorted)) = n)) (PreH17 : (points_in_bound pts_sorted )) (PreH18 : (point_permutation pts_l pts_sorted )) (PreH19 : (point_xy_sorted pts_sorted )) (PreH20 : (point_in_bound (Znth i pts_sorted inhabitant) )) (PreH21 : (andrew_lower_scan_inv pts_sorted lower i k )) (PreH22 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (lower)))) (andrew_lower_cont (pts_sorted) (i)) X )) (PreH23 : ((((@Zlength Point) (pts_sorted)) <= i) -> ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((k - 1 )) (((@Zlength Point) (lower))) (lower)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (k) (lower))) ((((@Zlength Point) (pts_sorted)) - 1 ))) X ))),
  (PointArray.full pts n pts_sorted )
  **  (PointArray.seg hull 0 k lower )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  (PointArray.undef_seg hull k (2 * n ) )
|--
  “ ((-point_bound) <= (point_x ((Znth ((k - 1 ) - 0 ) lower inhabitant)))) ”
.

Definition andrew_build_from_sorted_partial_solve_wit_7_pure_split_goal_6 :=
forall (pts_l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pts: Z) (n: Z) (hull: Z) (pts_sorted: (@list Point)) (lower: (@list Point)) (i: Z) (k: Z)  `(Inhabited Point) (PreH1 : (k <= INT_MAX)) (PreH2 : (n <= INT_MAX)) (PreH3 : (i <= INT_MAX)) (PreH4 : (k >= INT_MIN)) (PreH5 : (n >= INT_MIN)) (PreH6 : (i >= INT_MIN)) (PreH7 : (k >= 2)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= k)) (PreH11 : (k <= i)) (PreH12 : ((0 < i) -> (1 <= k))) (PreH13 : (2 <= n)) (PreH14 : (n <= 50000)) (PreH15 : (((@Zlength Point) (pts_l)) = n)) (PreH16 : (((@Zlength Point) (pts_sorted)) = n)) (PreH17 : (points_in_bound pts_sorted )) (PreH18 : (point_permutation pts_l pts_sorted )) (PreH19 : (point_xy_sorted pts_sorted )) (PreH20 : (point_in_bound (Znth i pts_sorted inhabitant) )) (PreH21 : (andrew_lower_scan_inv pts_sorted lower i k )) (PreH22 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (lower)))) (andrew_lower_cont (pts_sorted) (i)) X )) (PreH23 : ((((@Zlength Point) (pts_sorted)) <= i) -> ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((k - 1 )) (((@Zlength Point) (lower))) (lower)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (k) (lower))) ((((@Zlength Point) (pts_sorted)) - 1 ))) X ))),
  (PointArray.full pts n pts_sorted )
  **  (PointArray.seg hull 0 k lower )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  (PointArray.undef_seg hull k (2 * n ) )
|--
  “ ((point_x ((Znth ((k - 1 ) - 0 ) lower inhabitant))) <= point_bound) ”
.

Definition andrew_build_from_sorted_partial_solve_wit_7_pure_split_goal_7 :=
forall (pts_l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pts: Z) (n: Z) (hull: Z) (pts_sorted: (@list Point)) (lower: (@list Point)) (i: Z) (k: Z)  `(Inhabited Point) (PreH1 : (k <= INT_MAX)) (PreH2 : (n <= INT_MAX)) (PreH3 : (i <= INT_MAX)) (PreH4 : (k >= INT_MIN)) (PreH5 : (n >= INT_MIN)) (PreH6 : (i >= INT_MIN)) (PreH7 : (k >= 2)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= k)) (PreH11 : (k <= i)) (PreH12 : ((0 < i) -> (1 <= k))) (PreH13 : (2 <= n)) (PreH14 : (n <= 50000)) (PreH15 : (((@Zlength Point) (pts_l)) = n)) (PreH16 : (((@Zlength Point) (pts_sorted)) = n)) (PreH17 : (points_in_bound pts_sorted )) (PreH18 : (point_permutation pts_l pts_sorted )) (PreH19 : (point_xy_sorted pts_sorted )) (PreH20 : (point_in_bound (Znth i pts_sorted inhabitant) )) (PreH21 : (andrew_lower_scan_inv pts_sorted lower i k )) (PreH22 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (lower)))) (andrew_lower_cont (pts_sorted) (i)) X )) (PreH23 : ((((@Zlength Point) (pts_sorted)) <= i) -> ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((k - 1 )) (((@Zlength Point) (lower))) (lower)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (k) (lower))) ((((@Zlength Point) (pts_sorted)) - 1 ))) X ))),
  (PointArray.full pts n pts_sorted )
  **  (PointArray.seg hull 0 k lower )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  (PointArray.undef_seg hull k (2 * n ) )
|--
  “ ((-point_bound) <= (point_y ((Znth ((k - 1 ) - 0 ) lower inhabitant)))) ”
.

Definition andrew_build_from_sorted_partial_solve_wit_7_pure_split_goal_8 :=
forall (pts_l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pts: Z) (n: Z) (hull: Z) (pts_sorted: (@list Point)) (lower: (@list Point)) (i: Z) (k: Z)  `(Inhabited Point) (PreH1 : (k <= INT_MAX)) (PreH2 : (n <= INT_MAX)) (PreH3 : (i <= INT_MAX)) (PreH4 : (k >= INT_MIN)) (PreH5 : (n >= INT_MIN)) (PreH6 : (i >= INT_MIN)) (PreH7 : (k >= 2)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= k)) (PreH11 : (k <= i)) (PreH12 : ((0 < i) -> (1 <= k))) (PreH13 : (2 <= n)) (PreH14 : (n <= 50000)) (PreH15 : (((@Zlength Point) (pts_l)) = n)) (PreH16 : (((@Zlength Point) (pts_sorted)) = n)) (PreH17 : (points_in_bound pts_sorted )) (PreH18 : (point_permutation pts_l pts_sorted )) (PreH19 : (point_xy_sorted pts_sorted )) (PreH20 : (point_in_bound (Znth i pts_sorted inhabitant) )) (PreH21 : (andrew_lower_scan_inv pts_sorted lower i k )) (PreH22 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (lower)))) (andrew_lower_cont (pts_sorted) (i)) X )) (PreH23 : ((((@Zlength Point) (pts_sorted)) <= i) -> ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((k - 1 )) (((@Zlength Point) (lower))) (lower)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (k) (lower))) ((((@Zlength Point) (pts_sorted)) - 1 ))) X ))),
  (PointArray.full pts n pts_sorted )
  **  (PointArray.seg hull 0 k lower )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  (PointArray.undef_seg hull k (2 * n ) )
|--
  “ ((point_y ((Znth ((k - 1 ) - 0 ) lower inhabitant))) <= point_bound) ”
.

Definition andrew_build_from_sorted_partial_solve_wit_7_pure_split_goal_9 :=
forall (pts_l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pts: Z) (n: Z) (hull: Z) (pts_sorted: (@list Point)) (lower: (@list Point)) (i: Z) (k: Z)  `(Inhabited Point) (PreH1 : (k <= INT_MAX)) (PreH2 : (n <= INT_MAX)) (PreH3 : (i <= INT_MAX)) (PreH4 : (k >= INT_MIN)) (PreH5 : (n >= INT_MIN)) (PreH6 : (i >= INT_MIN)) (PreH7 : (k >= 2)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= k)) (PreH11 : (k <= i)) (PreH12 : ((0 < i) -> (1 <= k))) (PreH13 : (2 <= n)) (PreH14 : (n <= 50000)) (PreH15 : (((@Zlength Point) (pts_l)) = n)) (PreH16 : (((@Zlength Point) (pts_sorted)) = n)) (PreH17 : (points_in_bound pts_sorted )) (PreH18 : (point_permutation pts_l pts_sorted )) (PreH19 : (point_xy_sorted pts_sorted )) (PreH20 : (point_in_bound (Znth i pts_sorted inhabitant) )) (PreH21 : (andrew_lower_scan_inv pts_sorted lower i k )) (PreH22 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (lower)))) (andrew_lower_cont (pts_sorted) (i)) X )) (PreH23 : ((((@Zlength Point) (pts_sorted)) <= i) -> ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((k - 1 )) (((@Zlength Point) (lower))) (lower)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (k) (lower))) ((((@Zlength Point) (pts_sorted)) - 1 ))) X ))),
  (PointArray.full pts n pts_sorted )
  **  (PointArray.seg hull 0 k lower )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  (PointArray.undef_seg hull k (2 * n ) )
|--
  “ ((-point_bound) <= (point_x ((Znth i pts_sorted inhabitant)))) ”
.

Definition andrew_build_from_sorted_partial_solve_wit_7_pure_split_goal_10 :=
forall (pts_l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pts: Z) (n: Z) (hull: Z) (pts_sorted: (@list Point)) (lower: (@list Point)) (i: Z) (k: Z)  `(Inhabited Point) (PreH1 : (k <= INT_MAX)) (PreH2 : (n <= INT_MAX)) (PreH3 : (i <= INT_MAX)) (PreH4 : (k >= INT_MIN)) (PreH5 : (n >= INT_MIN)) (PreH6 : (i >= INT_MIN)) (PreH7 : (k >= 2)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= k)) (PreH11 : (k <= i)) (PreH12 : ((0 < i) -> (1 <= k))) (PreH13 : (2 <= n)) (PreH14 : (n <= 50000)) (PreH15 : (((@Zlength Point) (pts_l)) = n)) (PreH16 : (((@Zlength Point) (pts_sorted)) = n)) (PreH17 : (points_in_bound pts_sorted )) (PreH18 : (point_permutation pts_l pts_sorted )) (PreH19 : (point_xy_sorted pts_sorted )) (PreH20 : (point_in_bound (Znth i pts_sorted inhabitant) )) (PreH21 : (andrew_lower_scan_inv pts_sorted lower i k )) (PreH22 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (lower)))) (andrew_lower_cont (pts_sorted) (i)) X )) (PreH23 : ((((@Zlength Point) (pts_sorted)) <= i) -> ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((k - 1 )) (((@Zlength Point) (lower))) (lower)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (k) (lower))) ((((@Zlength Point) (pts_sorted)) - 1 ))) X ))),
  (PointArray.full pts n pts_sorted )
  **  (PointArray.seg hull 0 k lower )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  (PointArray.undef_seg hull k (2 * n ) )
|--
  “ ((point_x ((Znth i pts_sorted inhabitant))) <= point_bound) ”
.

Definition andrew_build_from_sorted_partial_solve_wit_7_pure_split_goal_11 :=
forall (pts_l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pts: Z) (n: Z) (hull: Z) (pts_sorted: (@list Point)) (lower: (@list Point)) (i: Z) (k: Z)  `(Inhabited Point) (PreH1 : (k <= INT_MAX)) (PreH2 : (n <= INT_MAX)) (PreH3 : (i <= INT_MAX)) (PreH4 : (k >= INT_MIN)) (PreH5 : (n >= INT_MIN)) (PreH6 : (i >= INT_MIN)) (PreH7 : (k >= 2)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= k)) (PreH11 : (k <= i)) (PreH12 : ((0 < i) -> (1 <= k))) (PreH13 : (2 <= n)) (PreH14 : (n <= 50000)) (PreH15 : (((@Zlength Point) (pts_l)) = n)) (PreH16 : (((@Zlength Point) (pts_sorted)) = n)) (PreH17 : (points_in_bound pts_sorted )) (PreH18 : (point_permutation pts_l pts_sorted )) (PreH19 : (point_xy_sorted pts_sorted )) (PreH20 : (point_in_bound (Znth i pts_sorted inhabitant) )) (PreH21 : (andrew_lower_scan_inv pts_sorted lower i k )) (PreH22 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (lower)))) (andrew_lower_cont (pts_sorted) (i)) X )) (PreH23 : ((((@Zlength Point) (pts_sorted)) <= i) -> ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((k - 1 )) (((@Zlength Point) (lower))) (lower)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (k) (lower))) ((((@Zlength Point) (pts_sorted)) - 1 ))) X ))),
  (PointArray.full pts n pts_sorted )
  **  (PointArray.seg hull 0 k lower )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  (PointArray.undef_seg hull k (2 * n ) )
|--
  “ ((-point_bound) <= (point_y ((Znth i pts_sorted inhabitant)))) ”
.

Definition andrew_build_from_sorted_partial_solve_wit_7_pure_split_goal_12 :=
forall (pts_l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pts: Z) (n: Z) (hull: Z) (pts_sorted: (@list Point)) (lower: (@list Point)) (i: Z) (k: Z)  `(Inhabited Point) (PreH1 : (k <= INT_MAX)) (PreH2 : (n <= INT_MAX)) (PreH3 : (i <= INT_MAX)) (PreH4 : (k >= INT_MIN)) (PreH5 : (n >= INT_MIN)) (PreH6 : (i >= INT_MIN)) (PreH7 : (k >= 2)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= k)) (PreH11 : (k <= i)) (PreH12 : ((0 < i) -> (1 <= k))) (PreH13 : (2 <= n)) (PreH14 : (n <= 50000)) (PreH15 : (((@Zlength Point) (pts_l)) = n)) (PreH16 : (((@Zlength Point) (pts_sorted)) = n)) (PreH17 : (points_in_bound pts_sorted )) (PreH18 : (point_permutation pts_l pts_sorted )) (PreH19 : (point_xy_sorted pts_sorted )) (PreH20 : (point_in_bound (Znth i pts_sorted inhabitant) )) (PreH21 : (andrew_lower_scan_inv pts_sorted lower i k )) (PreH22 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (lower)))) (andrew_lower_cont (pts_sorted) (i)) X )) (PreH23 : ((((@Zlength Point) (pts_sorted)) <= i) -> ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((k - 1 )) (((@Zlength Point) (lower))) (lower)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (k) (lower))) ((((@Zlength Point) (pts_sorted)) - 1 ))) X ))),
  (PointArray.full pts n pts_sorted )
  **  (PointArray.seg hull 0 k lower )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  (PointArray.undef_seg hull k (2 * n ) )
|--
  “ ((point_y ((Znth i pts_sorted inhabitant))) <= point_bound) ”
.

Definition andrew_build_from_sorted_partial_solve_wit_7_aux :=
forall (pts_l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pts: Z) (n: Z) (hull: Z) (pts_sorted: (@list Point)) (lower: (@list Point)) (i: Z) (k: Z)  `(Inhabited Point) (PreH1 : (k >= 2)) (PreH2 : (0 <= i)) (PreH3 : (i < n)) (PreH4 : (0 <= k)) (PreH5 : (k <= i)) (PreH6 : ((0 < i) -> (1 <= k))) (PreH7 : (2 <= n)) (PreH8 : (n <= 50000)) (PreH9 : (((@Zlength Point) (pts_l)) = n)) (PreH10 : (((@Zlength Point) (pts_sorted)) = n)) (PreH11 : (points_in_bound pts_sorted )) (PreH12 : (point_permutation pts_l pts_sorted )) (PreH13 : (point_xy_sorted pts_sorted )) (PreH14 : (point_in_bound (Znth i pts_sorted inhabitant) )) (PreH15 : (andrew_lower_scan_inv pts_sorted lower i k )) (PreH16 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (lower)))) (andrew_lower_cont (pts_sorted) (i)) X )) (PreH17 : ((((@Zlength Point) (pts_sorted)) <= i) -> ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((k - 1 )) (((@Zlength Point) (lower))) (lower)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (k) (lower))) ((((@Zlength Point) (pts_sorted)) - 1 ))) X ))),
  (PointArray.full pts n pts_sorted )
  **  (PointArray.seg hull 0 k lower )
  **  (PointArray.undef_seg hull k (2 * n ) )
|--
  “ ((-point_bound) <= (point_x ((Znth ((k - 2 ) - 0 ) lower inhabitant)))) ”
  &&  “ ((point_x ((Znth ((k - 2 ) - 0 ) lower inhabitant))) <= point_bound) ”
  &&  “ ((-point_bound) <= (point_y ((Znth ((k - 2 ) - 0 ) lower inhabitant)))) ”
  &&  “ ((point_y ((Znth ((k - 2 ) - 0 ) lower inhabitant))) <= point_bound) ”
  &&  “ ((-point_bound) <= (point_x ((Znth ((k - 1 ) - 0 ) lower inhabitant)))) ”
  &&  “ ((point_x ((Znth ((k - 1 ) - 0 ) lower inhabitant))) <= point_bound) ”
  &&  “ ((-point_bound) <= (point_y ((Znth ((k - 1 ) - 0 ) lower inhabitant)))) ”
  &&  “ ((point_y ((Znth ((k - 1 ) - 0 ) lower inhabitant))) <= point_bound) ”
  &&  “ ((-point_bound) <= (point_x ((Znth i pts_sorted inhabitant)))) ”
  &&  “ ((point_x ((Znth i pts_sorted inhabitant))) <= point_bound) ”
  &&  “ ((-point_bound) <= (point_y ((Znth i pts_sorted inhabitant)))) ”
  &&  “ ((point_y ((Znth i pts_sorted inhabitant))) <= point_bound) ”
  &&  “ (k >= 2) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= i) ”
  &&  “ ((0 < i) -> (1 <= k)) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (((@Zlength Point) (pts_l)) = n) ”
  &&  “ (((@Zlength Point) (pts_sorted)) = n) ”
  &&  “ (points_in_bound pts_sorted ) ”
  &&  “ (point_permutation pts_l pts_sorted ) ”
  &&  “ (point_xy_sorted pts_sorted ) ”
  &&  “ (point_in_bound (Znth i pts_sorted inhabitant) ) ”
  &&  “ (andrew_lower_scan_inv pts_sorted lower i k ) ”
  &&  “ ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (lower)))) (andrew_lower_cont (pts_sorted) (i)) X ) ”
  &&  “ ((((@Zlength Point) (pts_sorted)) <= i) -> ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((k - 1 )) (((@Zlength Point) (lower))) (lower)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (k) (lower))) ((((@Zlength Point) (pts_sorted)) - 1 ))) X )) ”
  &&  (PointArray.full pts n pts_sorted )
  **  (PointArray.seg hull 0 k lower )
  **  (PointArray.undef_seg hull k (2 * n ) )
.

Definition andrew_build_from_sorted_partial_solve_wit_7 := andrew_build_from_sorted_partial_solve_wit_7_pure -> andrew_build_from_sorted_partial_solve_wit_7_aux.

Definition andrew_build_from_sorted_partial_solve_wit_8 :=
forall (pts_l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pts: Z) (n: Z) (hull: Z) (pts_sorted: (@list Point)) (lower: (@list Point)) (i: Z) (k: Z)  `(Inhabited Point) (PreH1 : (k < 2)) (PreH2 : (0 <= i)) (PreH3 : (i < n)) (PreH4 : (0 <= k)) (PreH5 : (k <= i)) (PreH6 : ((0 < i) -> (1 <= k))) (PreH7 : (2 <= n)) (PreH8 : (n <= 50000)) (PreH9 : (((@Zlength Point) (pts_l)) = n)) (PreH10 : (((@Zlength Point) (pts_sorted)) = n)) (PreH11 : (points_in_bound pts_sorted )) (PreH12 : (point_permutation pts_l pts_sorted )) (PreH13 : (point_xy_sorted pts_sorted )) (PreH14 : (point_in_bound (Znth i pts_sorted inhabitant) )) (PreH15 : (andrew_lower_scan_inv pts_sorted lower i k )) (PreH16 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (lower)))) (andrew_lower_cont (pts_sorted) (i)) X )) (PreH17 : ((((@Zlength Point) (pts_sorted)) <= i) -> ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((k - 1 )) (((@Zlength Point) (lower))) (lower)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (k) (lower))) ((((@Zlength Point) (pts_sorted)) - 1 ))) X ))),
  (PointArray.full pts n pts_sorted )
  **  (PointArray.seg hull 0 k lower )
  **  (PointArray.undef_seg hull k (2 * n ) )
|--
  “ (k < 2) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= i) ”
  &&  “ ((0 < i) -> (1 <= k)) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (((@Zlength Point) (pts_l)) = n) ”
  &&  “ (((@Zlength Point) (pts_sorted)) = n) ”
  &&  “ (points_in_bound pts_sorted ) ”
  &&  “ (point_permutation pts_l pts_sorted ) ”
  &&  “ (point_xy_sorted pts_sorted ) ”
  &&  “ (point_in_bound (Znth i pts_sorted inhabitant) ) ”
  &&  “ (andrew_lower_scan_inv pts_sorted lower i k ) ”
  &&  “ ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (lower)))) (andrew_lower_cont (pts_sorted) (i)) X ) ”
  &&  “ ((((@Zlength Point) (pts_sorted)) <= i) -> ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((k - 1 )) (((@Zlength Point) (lower))) (lower)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (k) (lower))) ((((@Zlength Point) (pts_sorted)) - 1 ))) X )) ”
  &&  ((&(((pts + (i * sizeof( "Point" ))))  # "Point" ->ₛ "x")) # Int  |-> (point_x ((Znth i pts_sorted inhabitant))))
  **  (PointArray.missing_i pts i 0 n pts_sorted )
  **  ((&(((pts + (i * sizeof( "Point" ))))  # "Point" ->ₛ "y")) # Int  |-> (point_y ((Znth i pts_sorted inhabitant))))
  **  (PointArray.seg hull 0 k lower )
  **  (PointArray.undef_seg hull k (2 * n ) )
.

Definition andrew_build_from_sorted_partial_solve_wit_9 :=
forall (pts_l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pts: Z) (n: Z) (hull: Z) (pts_sorted: (@list Point)) (lower: (@list Point)) (i: Z) (k: Z)  `(Inhabited Point) (PreH1 : (k < 2)) (PreH2 : (0 <= i)) (PreH3 : (i < n)) (PreH4 : (0 <= k)) (PreH5 : (k <= i)) (PreH6 : ((0 < i) -> (1 <= k))) (PreH7 : (2 <= n)) (PreH8 : (n <= 50000)) (PreH9 : (((@Zlength Point) (pts_l)) = n)) (PreH10 : (((@Zlength Point) (pts_sorted)) = n)) (PreH11 : (points_in_bound pts_sorted )) (PreH12 : (point_permutation pts_l pts_sorted )) (PreH13 : (point_xy_sorted pts_sorted )) (PreH14 : (point_in_bound (Znth i pts_sorted inhabitant) )) (PreH15 : (andrew_lower_scan_inv pts_sorted lower i k )) (PreH16 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (lower)))) (andrew_lower_cont (pts_sorted) (i)) X )) (PreH17 : ((((@Zlength Point) (pts_sorted)) <= i) -> ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((k - 1 )) (((@Zlength Point) (lower))) (lower)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (k) (lower))) ((((@Zlength Point) (pts_sorted)) - 1 ))) X ))),
  (PointArray.full pts n pts_sorted )
  **  (PointArray.seg hull 0 k lower )
  **  (PointArray.undef_seg hull k (2 * n ) )
|--
  “ (k < 2) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= i) ”
  &&  “ ((0 < i) -> (1 <= k)) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (((@Zlength Point) (pts_l)) = n) ”
  &&  “ (((@Zlength Point) (pts_sorted)) = n) ”
  &&  “ (points_in_bound pts_sorted ) ”
  &&  “ (point_permutation pts_l pts_sorted ) ”
  &&  “ (point_xy_sorted pts_sorted ) ”
  &&  “ (point_in_bound (Znth i pts_sorted inhabitant) ) ”
  &&  “ (andrew_lower_scan_inv pts_sorted lower i k ) ”
  &&  “ ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (lower)))) (andrew_lower_cont (pts_sorted) (i)) X ) ”
  &&  “ ((((@Zlength Point) (pts_sorted)) <= i) -> ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((k - 1 )) (((@Zlength Point) (lower))) (lower)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (k) (lower))) ((((@Zlength Point) (pts_sorted)) - 1 ))) X )) ”
  &&  ((&(((hull + (k * sizeof( "Point" ))))  # "Point" ->ₛ "x")) # Int  |->_)
  **  (PointArray.undef_seg hull (k + 1 ) (2 * n ) )
  **  ((&(((hull + (k * sizeof( "Point" ))))  # "Point" ->ₛ "y")) # Int  |->_)
  **  (PointArray.full pts n pts_sorted )
  **  (PointArray.seg hull 0 k lower )
.

Definition andrew_build_from_sorted_partial_solve_wit_10 :=
forall (pts_l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pts: Z) (n: Z) (hull: Z) (pts_sorted: (@list Point)) (lower: (@list Point)) (i: Z) (k: Z) (retval: Z)  `(Inhabited Point) (PreH1 : (retval > 0)) (PreH2 : (retval = (point_cross_by_value ((point_x ((Znth ((k - 2 ) - 0 ) lower inhabitant)))) ((point_y ((Znth ((k - 2 ) - 0 ) lower inhabitant)))) ((point_x ((Znth ((k - 1 ) - 0 ) lower inhabitant)))) ((point_y ((Znth ((k - 1 ) - 0 ) lower inhabitant)))) ((point_x ((Znth i pts_sorted inhabitant)))) ((point_y ((Znth i pts_sorted inhabitant))))))) (PreH3 : (k >= 2)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (0 <= k)) (PreH7 : (k <= i)) (PreH8 : ((0 < i) -> (1 <= k))) (PreH9 : (2 <= n)) (PreH10 : (n <= 50000)) (PreH11 : (((@Zlength Point) (pts_l)) = n)) (PreH12 : (((@Zlength Point) (pts_sorted)) = n)) (PreH13 : (points_in_bound pts_sorted )) (PreH14 : (point_permutation pts_l pts_sorted )) (PreH15 : (point_xy_sorted pts_sorted )) (PreH16 : (point_in_bound (Znth i pts_sorted inhabitant) )) (PreH17 : (andrew_lower_scan_inv pts_sorted lower i k )) (PreH18 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (lower)))) (andrew_lower_cont (pts_sorted) (i)) X )) (PreH19 : ((((@Zlength Point) (pts_sorted)) <= i) -> ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((k - 1 )) (((@Zlength Point) (lower))) (lower)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (k) (lower))) ((((@Zlength Point) (pts_sorted)) - 1 ))) X ))),
  (PointArray.full pts n pts_sorted )
  **  (PointArray.seg hull 0 k lower )
  **  (PointArray.undef_seg hull k (2 * n ) )
|--
  “ (retval > 0) ”
  &&  “ (retval = (point_cross_by_value ((point_x ((Znth ((k - 2 ) - 0 ) lower inhabitant)))) ((point_y ((Znth ((k - 2 ) - 0 ) lower inhabitant)))) ((point_x ((Znth ((k - 1 ) - 0 ) lower inhabitant)))) ((point_y ((Znth ((k - 1 ) - 0 ) lower inhabitant)))) ((point_x ((Znth i pts_sorted inhabitant)))) ((point_y ((Znth i pts_sorted inhabitant)))))) ”
  &&  “ (k >= 2) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= i) ”
  &&  “ ((0 < i) -> (1 <= k)) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (((@Zlength Point) (pts_l)) = n) ”
  &&  “ (((@Zlength Point) (pts_sorted)) = n) ”
  &&  “ (points_in_bound pts_sorted ) ”
  &&  “ (point_permutation pts_l pts_sorted ) ”
  &&  “ (point_xy_sorted pts_sorted ) ”
  &&  “ (point_in_bound (Znth i pts_sorted inhabitant) ) ”
  &&  “ (andrew_lower_scan_inv pts_sorted lower i k ) ”
  &&  “ ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (lower)))) (andrew_lower_cont (pts_sorted) (i)) X ) ”
  &&  “ ((((@Zlength Point) (pts_sorted)) <= i) -> ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((k - 1 )) (((@Zlength Point) (lower))) (lower)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (k) (lower))) ((((@Zlength Point) (pts_sorted)) - 1 ))) X )) ”
  &&  ((&(((pts + (i * sizeof( "Point" ))))  # "Point" ->ₛ "x")) # Int  |-> (point_x ((Znth i pts_sorted inhabitant))))
  **  (PointArray.missing_i pts i 0 n pts_sorted )
  **  ((&(((pts + (i * sizeof( "Point" ))))  # "Point" ->ₛ "y")) # Int  |-> (point_y ((Znth i pts_sorted inhabitant))))
  **  (PointArray.seg hull 0 k lower )
  **  (PointArray.undef_seg hull k (2 * n ) )
.

Definition andrew_build_from_sorted_partial_solve_wit_11 :=
forall (pts_l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pts: Z) (n: Z) (hull: Z) (pts_sorted: (@list Point)) (lower: (@list Point)) (i: Z) (k: Z) (retval: Z)  `(Inhabited Point) (PreH1 : (retval > 0)) (PreH2 : (retval = (point_cross_by_value ((point_x ((Znth ((k - 2 ) - 0 ) lower inhabitant)))) ((point_y ((Znth ((k - 2 ) - 0 ) lower inhabitant)))) ((point_x ((Znth ((k - 1 ) - 0 ) lower inhabitant)))) ((point_y ((Znth ((k - 1 ) - 0 ) lower inhabitant)))) ((point_x ((Znth i pts_sorted inhabitant)))) ((point_y ((Znth i pts_sorted inhabitant))))))) (PreH3 : (k >= 2)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (0 <= k)) (PreH7 : (k <= i)) (PreH8 : ((0 < i) -> (1 <= k))) (PreH9 : (2 <= n)) (PreH10 : (n <= 50000)) (PreH11 : (((@Zlength Point) (pts_l)) = n)) (PreH12 : (((@Zlength Point) (pts_sorted)) = n)) (PreH13 : (points_in_bound pts_sorted )) (PreH14 : (point_permutation pts_l pts_sorted )) (PreH15 : (point_xy_sorted pts_sorted )) (PreH16 : (point_in_bound (Znth i pts_sorted inhabitant) )) (PreH17 : (andrew_lower_scan_inv pts_sorted lower i k )) (PreH18 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (lower)))) (andrew_lower_cont (pts_sorted) (i)) X )) (PreH19 : ((((@Zlength Point) (pts_sorted)) <= i) -> ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((k - 1 )) (((@Zlength Point) (lower))) (lower)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (k) (lower))) ((((@Zlength Point) (pts_sorted)) - 1 ))) X ))),
  (PointArray.full pts n pts_sorted )
  **  (PointArray.seg hull 0 k lower )
  **  (PointArray.undef_seg hull k (2 * n ) )
|--
  “ (retval > 0) ”
  &&  “ (retval = (point_cross_by_value ((point_x ((Znth ((k - 2 ) - 0 ) lower inhabitant)))) ((point_y ((Znth ((k - 2 ) - 0 ) lower inhabitant)))) ((point_x ((Znth ((k - 1 ) - 0 ) lower inhabitant)))) ((point_y ((Znth ((k - 1 ) - 0 ) lower inhabitant)))) ((point_x ((Znth i pts_sorted inhabitant)))) ((point_y ((Znth i pts_sorted inhabitant)))))) ”
  &&  “ (k >= 2) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= i) ”
  &&  “ ((0 < i) -> (1 <= k)) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (((@Zlength Point) (pts_l)) = n) ”
  &&  “ (((@Zlength Point) (pts_sorted)) = n) ”
  &&  “ (points_in_bound pts_sorted ) ”
  &&  “ (point_permutation pts_l pts_sorted ) ”
  &&  “ (point_xy_sorted pts_sorted ) ”
  &&  “ (point_in_bound (Znth i pts_sorted inhabitant) ) ”
  &&  “ (andrew_lower_scan_inv pts_sorted lower i k ) ”
  &&  “ ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (lower)))) (andrew_lower_cont (pts_sorted) (i)) X ) ”
  &&  “ ((((@Zlength Point) (pts_sorted)) <= i) -> ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((k - 1 )) (((@Zlength Point) (lower))) (lower)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (k) (lower))) ((((@Zlength Point) (pts_sorted)) - 1 ))) X )) ”
  &&  ((&(((hull + (k * sizeof( "Point" ))))  # "Point" ->ₛ "x")) # Int  |->_)
  **  (PointArray.undef_seg hull (k + 1 ) (2 * n ) )
  **  ((&(((hull + (k * sizeof( "Point" ))))  # "Point" ->ₛ "y")) # Int  |->_)
  **  (PointArray.full pts n pts_sorted )
  **  (PointArray.seg hull 0 k lower )
.

Definition andrew_build_from_sorted_partial_solve_wit_12 :=
forall (pts_l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pts: Z) (n: Z) (hull: Z) (pts_sorted: (@list Point)) (lower: (@list Point)) (i: Z) (k: Z)  `(Inhabited Point) (PreH1 : (k < 2)) (PreH2 : (0 <= i)) (PreH3 : (i < n)) (PreH4 : (0 <= k)) (PreH5 : (k <= i)) (PreH6 : ((0 < i) -> (1 <= k))) (PreH7 : (2 <= n)) (PreH8 : (n <= 50000)) (PreH9 : (((@Zlength Point) (pts_l)) = n)) (PreH10 : (((@Zlength Point) (pts_sorted)) = n)) (PreH11 : (points_in_bound pts_sorted )) (PreH12 : (point_permutation pts_l pts_sorted )) (PreH13 : (point_xy_sorted pts_sorted )) (PreH14 : (point_in_bound (Znth i pts_sorted inhabitant) )) (PreH15 : (andrew_lower_scan_inv pts_sorted lower i k )) (PreH16 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (lower)))) (andrew_lower_cont (pts_sorted) (i)) X )) (PreH17 : ((((@Zlength Point) (pts_sorted)) <= i) -> ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((k - 1 )) (((@Zlength Point) (lower))) (lower)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (k) (lower))) ((((@Zlength Point) (pts_sorted)) - 1 ))) X ))),
  ((&(((hull + (k * sizeof( "Point" ))))  # "Point" ->ₛ "x")) # Int  |-> (point_x ((Znth i pts_sorted inhabitant))))
  **  (PointArray.undef_seg hull (k + 1 ) (2 * n ) )
  **  ((&(((hull + (k * sizeof( "Point" ))))  # "Point" ->ₛ "y")) # Int  |->_)
  **  (PointArray.full pts n pts_sorted )
  **  (PointArray.seg hull 0 k lower )
|--
  “ (k < 2) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= i) ”
  &&  “ ((0 < i) -> (1 <= k)) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (((@Zlength Point) (pts_l)) = n) ”
  &&  “ (((@Zlength Point) (pts_sorted)) = n) ”
  &&  “ (points_in_bound pts_sorted ) ”
  &&  “ (point_permutation pts_l pts_sorted ) ”
  &&  “ (point_xy_sorted pts_sorted ) ”
  &&  “ (point_in_bound (Znth i pts_sorted inhabitant) ) ”
  &&  “ (andrew_lower_scan_inv pts_sorted lower i k ) ”
  &&  “ ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (lower)))) (andrew_lower_cont (pts_sorted) (i)) X ) ”
  &&  “ ((((@Zlength Point) (pts_sorted)) <= i) -> ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((k - 1 )) (((@Zlength Point) (lower))) (lower)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (k) (lower))) ((((@Zlength Point) (pts_sorted)) - 1 ))) X )) ”
  &&  ((&(((pts + (i * sizeof( "Point" ))))  # "Point" ->ₛ "y")) # Int  |-> (point_y ((Znth i pts_sorted inhabitant))))
  **  (PointArray.missing_i pts i 0 n pts_sorted )
  **  ((&(((pts + (i * sizeof( "Point" ))))  # "Point" ->ₛ "x")) # Int  |-> (point_x ((Znth i pts_sorted inhabitant))))
  **  ((&(((hull + (k * sizeof( "Point" ))))  # "Point" ->ₛ "x")) # Int  |-> (point_x ((Znth i pts_sorted inhabitant))))
  **  (PointArray.undef_seg hull (k + 1 ) (2 * n ) )
  **  ((&(((hull + (k * sizeof( "Point" ))))  # "Point" ->ₛ "y")) # Int  |->_)
  **  (PointArray.seg hull 0 k lower )
.

Definition andrew_build_from_sorted_partial_solve_wit_13 :=
forall (pts_l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pts: Z) (n: Z) (hull: Z) (pts_sorted: (@list Point)) (lower: (@list Point)) (i: Z) (k: Z) (retval: Z)  `(Inhabited Point) (PreH1 : (retval > 0)) (PreH2 : (retval = (point_cross_by_value ((point_x ((Znth ((k - 2 ) - 0 ) lower inhabitant)))) ((point_y ((Znth ((k - 2 ) - 0 ) lower inhabitant)))) ((point_x ((Znth ((k - 1 ) - 0 ) lower inhabitant)))) ((point_y ((Znth ((k - 1 ) - 0 ) lower inhabitant)))) ((point_x ((Znth i pts_sorted inhabitant)))) ((point_y ((Znth i pts_sorted inhabitant))))))) (PreH3 : (k >= 2)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (0 <= k)) (PreH7 : (k <= i)) (PreH8 : ((0 < i) -> (1 <= k))) (PreH9 : (2 <= n)) (PreH10 : (n <= 50000)) (PreH11 : (((@Zlength Point) (pts_l)) = n)) (PreH12 : (((@Zlength Point) (pts_sorted)) = n)) (PreH13 : (points_in_bound pts_sorted )) (PreH14 : (point_permutation pts_l pts_sorted )) (PreH15 : (point_xy_sorted pts_sorted )) (PreH16 : (point_in_bound (Znth i pts_sorted inhabitant) )) (PreH17 : (andrew_lower_scan_inv pts_sorted lower i k )) (PreH18 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (lower)))) (andrew_lower_cont (pts_sorted) (i)) X )) (PreH19 : ((((@Zlength Point) (pts_sorted)) <= i) -> ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((k - 1 )) (((@Zlength Point) (lower))) (lower)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (k) (lower))) ((((@Zlength Point) (pts_sorted)) - 1 ))) X ))),
  ((&(((hull + (k * sizeof( "Point" ))))  # "Point" ->ₛ "x")) # Int  |-> (point_x ((Znth i pts_sorted inhabitant))))
  **  (PointArray.undef_seg hull (k + 1 ) (2 * n ) )
  **  ((&(((hull + (k * sizeof( "Point" ))))  # "Point" ->ₛ "y")) # Int  |->_)
  **  (PointArray.full pts n pts_sorted )
  **  (PointArray.seg hull 0 k lower )
|--
  “ (retval > 0) ”
  &&  “ (retval = (point_cross_by_value ((point_x ((Znth ((k - 2 ) - 0 ) lower inhabitant)))) ((point_y ((Znth ((k - 2 ) - 0 ) lower inhabitant)))) ((point_x ((Znth ((k - 1 ) - 0 ) lower inhabitant)))) ((point_y ((Znth ((k - 1 ) - 0 ) lower inhabitant)))) ((point_x ((Znth i pts_sorted inhabitant)))) ((point_y ((Znth i pts_sorted inhabitant)))))) ”
  &&  “ (k >= 2) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= i) ”
  &&  “ ((0 < i) -> (1 <= k)) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (((@Zlength Point) (pts_l)) = n) ”
  &&  “ (((@Zlength Point) (pts_sorted)) = n) ”
  &&  “ (points_in_bound pts_sorted ) ”
  &&  “ (point_permutation pts_l pts_sorted ) ”
  &&  “ (point_xy_sorted pts_sorted ) ”
  &&  “ (point_in_bound (Znth i pts_sorted inhabitant) ) ”
  &&  “ (andrew_lower_scan_inv pts_sorted lower i k ) ”
  &&  “ ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (lower)))) (andrew_lower_cont (pts_sorted) (i)) X ) ”
  &&  “ ((((@Zlength Point) (pts_sorted)) <= i) -> ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((k - 1 )) (((@Zlength Point) (lower))) (lower)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (k) (lower))) ((((@Zlength Point) (pts_sorted)) - 1 ))) X )) ”
  &&  ((&(((pts + (i * sizeof( "Point" ))))  # "Point" ->ₛ "y")) # Int  |-> (point_y ((Znth i pts_sorted inhabitant))))
  **  (PointArray.missing_i pts i 0 n pts_sorted )
  **  ((&(((pts + (i * sizeof( "Point" ))))  # "Point" ->ₛ "x")) # Int  |-> (point_x ((Znth i pts_sorted inhabitant))))
  **  ((&(((hull + (k * sizeof( "Point" ))))  # "Point" ->ₛ "x")) # Int  |-> (point_x ((Znth i pts_sorted inhabitant))))
  **  (PointArray.undef_seg hull (k + 1 ) (2 * n ) )
  **  ((&(((hull + (k * sizeof( "Point" ))))  # "Point" ->ₛ "y")) # Int  |->_)
  **  (PointArray.seg hull 0 k lower )
.

Definition andrew_build_from_sorted_partial_solve_wit_14 :=
forall (pts_l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pts: Z) (n: Z) (hull: Z) (pts_sorted: (@list Point)) (hull_cur: (@list Point)) (i: Z) (lower_n: Z) (k: Z)  `(Inhabited Point) (PreH1 : (k > lower_n)) (PreH2 : (0 <= i)) (PreH3 : (i <= (n - 2 ))) (PreH4 : (2 <= lower_n)) (PreH5 : (lower_n <= k)) (PreH6 : (k < (2 * n ))) (PreH7 : (2 <= n)) (PreH8 : (n <= 50000)) (PreH9 : (((@Zlength Point) (pts_l)) = n)) (PreH10 : (((@Zlength Point) (pts_sorted)) = n)) (PreH11 : (points_in_bound pts_sorted )) (PreH12 : (point_permutation pts_l pts_sorted )) (PreH13 : (point_xy_sorted pts_sorted )) (PreH14 : (point_in_bound (Znth i pts_sorted inhabitant) )) (PreH15 : (andrew_upper_scan_inv pts_sorted hull_cur (i + 1 ) k lower_n )) (PreH16 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((lower_n - 1 )) (((@Zlength Point) (hull_cur))) (hull_cur)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (lower_n) (hull_cur))) ((i + 1 ))) X )),
  (PointArray.full pts n pts_sorted )
  **  (PointArray.seg hull 0 k hull_cur )
  **  (PointArray.undef_seg hull k (2 * n ) )
|--
  “ (k > lower_n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= (n - 2 )) ”
  &&  “ (2 <= lower_n) ”
  &&  “ (lower_n <= k) ”
  &&  “ (k < (2 * n )) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (((@Zlength Point) (pts_l)) = n) ”
  &&  “ (((@Zlength Point) (pts_sorted)) = n) ”
  &&  “ (points_in_bound pts_sorted ) ”
  &&  “ (point_permutation pts_l pts_sorted ) ”
  &&  “ (point_xy_sorted pts_sorted ) ”
  &&  “ (point_in_bound (Znth i pts_sorted inhabitant) ) ”
  &&  “ (andrew_upper_scan_inv pts_sorted hull_cur (i + 1 ) k lower_n ) ”
  &&  “ ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((lower_n - 1 )) (((@Zlength Point) (hull_cur))) (hull_cur)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (lower_n) (hull_cur))) ((i + 1 ))) X ) ”
  &&  ((&(((hull + ((k - 2 ) * sizeof( "Point" ))))  # "Point" ->ₛ "x")) # Int  |-> (point_x ((Znth ((k - 2 ) - 0 ) hull_cur inhabitant))))
  **  (PointArray.missing_i hull (k - 2 ) 0 k hull_cur )
  **  ((&(((hull + ((k - 2 ) * sizeof( "Point" ))))  # "Point" ->ₛ "y")) # Int  |-> (point_y ((Znth ((k - 2 ) - 0 ) hull_cur inhabitant))))
  **  (PointArray.full pts n pts_sorted )
  **  (PointArray.undef_seg hull k (2 * n ) )
.

Definition andrew_build_from_sorted_partial_solve_wit_15 :=
forall (pts_l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pts: Z) (n: Z) (hull: Z) (pts_sorted: (@list Point)) (hull_cur: (@list Point)) (i: Z) (lower_n: Z) (k: Z)  `(Inhabited Point) (PreH1 : (k > lower_n)) (PreH2 : (0 <= i)) (PreH3 : (i <= (n - 2 ))) (PreH4 : (2 <= lower_n)) (PreH5 : (lower_n <= k)) (PreH6 : (k < (2 * n ))) (PreH7 : (2 <= n)) (PreH8 : (n <= 50000)) (PreH9 : (((@Zlength Point) (pts_l)) = n)) (PreH10 : (((@Zlength Point) (pts_sorted)) = n)) (PreH11 : (points_in_bound pts_sorted )) (PreH12 : (point_permutation pts_l pts_sorted )) (PreH13 : (point_xy_sorted pts_sorted )) (PreH14 : (point_in_bound (Znth i pts_sorted inhabitant) )) (PreH15 : (andrew_upper_scan_inv pts_sorted hull_cur (i + 1 ) k lower_n )) (PreH16 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((lower_n - 1 )) (((@Zlength Point) (hull_cur))) (hull_cur)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (lower_n) (hull_cur))) ((i + 1 ))) X )),
  (PointArray.seg hull 0 k hull_cur )
  **  (PointArray.full pts n pts_sorted )
  **  (PointArray.undef_seg hull k (2 * n ) )
|--
  “ (k > lower_n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= (n - 2 )) ”
  &&  “ (2 <= lower_n) ”
  &&  “ (lower_n <= k) ”
  &&  “ (k < (2 * n )) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (((@Zlength Point) (pts_l)) = n) ”
  &&  “ (((@Zlength Point) (pts_sorted)) = n) ”
  &&  “ (points_in_bound pts_sorted ) ”
  &&  “ (point_permutation pts_l pts_sorted ) ”
  &&  “ (point_xy_sorted pts_sorted ) ”
  &&  “ (point_in_bound (Znth i pts_sorted inhabitant) ) ”
  &&  “ (andrew_upper_scan_inv pts_sorted hull_cur (i + 1 ) k lower_n ) ”
  &&  “ ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((lower_n - 1 )) (((@Zlength Point) (hull_cur))) (hull_cur)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (lower_n) (hull_cur))) ((i + 1 ))) X ) ”
  &&  ((&(((hull + ((k - 2 ) * sizeof( "Point" ))))  # "Point" ->ₛ "y")) # Int  |-> (point_y ((Znth ((k - 2 ) - 0 ) hull_cur inhabitant))))
  **  (PointArray.missing_i hull (k - 2 ) 0 k hull_cur )
  **  ((&(((hull + ((k - 2 ) * sizeof( "Point" ))))  # "Point" ->ₛ "x")) # Int  |-> (point_x ((Znth ((k - 2 ) - 0 ) hull_cur inhabitant))))
  **  (PointArray.full pts n pts_sorted )
  **  (PointArray.undef_seg hull k (2 * n ) )
.

Definition andrew_build_from_sorted_partial_solve_wit_16 :=
forall (pts_l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pts: Z) (n: Z) (hull: Z) (pts_sorted: (@list Point)) (hull_cur: (@list Point)) (i: Z) (lower_n: Z) (k: Z)  `(Inhabited Point) (PreH1 : (k > lower_n)) (PreH2 : (0 <= i)) (PreH3 : (i <= (n - 2 ))) (PreH4 : (2 <= lower_n)) (PreH5 : (lower_n <= k)) (PreH6 : (k < (2 * n ))) (PreH7 : (2 <= n)) (PreH8 : (n <= 50000)) (PreH9 : (((@Zlength Point) (pts_l)) = n)) (PreH10 : (((@Zlength Point) (pts_sorted)) = n)) (PreH11 : (points_in_bound pts_sorted )) (PreH12 : (point_permutation pts_l pts_sorted )) (PreH13 : (point_xy_sorted pts_sorted )) (PreH14 : (point_in_bound (Znth i pts_sorted inhabitant) )) (PreH15 : (andrew_upper_scan_inv pts_sorted hull_cur (i + 1 ) k lower_n )) (PreH16 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((lower_n - 1 )) (((@Zlength Point) (hull_cur))) (hull_cur)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (lower_n) (hull_cur))) ((i + 1 ))) X )),
  (PointArray.seg hull 0 k hull_cur )
  **  (PointArray.full pts n pts_sorted )
  **  (PointArray.undef_seg hull k (2 * n ) )
|--
  “ (k > lower_n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= (n - 2 )) ”
  &&  “ (2 <= lower_n) ”
  &&  “ (lower_n <= k) ”
  &&  “ (k < (2 * n )) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (((@Zlength Point) (pts_l)) = n) ”
  &&  “ (((@Zlength Point) (pts_sorted)) = n) ”
  &&  “ (points_in_bound pts_sorted ) ”
  &&  “ (point_permutation pts_l pts_sorted ) ”
  &&  “ (point_xy_sorted pts_sorted ) ”
  &&  “ (point_in_bound (Znth i pts_sorted inhabitant) ) ”
  &&  “ (andrew_upper_scan_inv pts_sorted hull_cur (i + 1 ) k lower_n ) ”
  &&  “ ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((lower_n - 1 )) (((@Zlength Point) (hull_cur))) (hull_cur)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (lower_n) (hull_cur))) ((i + 1 ))) X ) ”
  &&  ((&(((hull + ((k - 1 ) * sizeof( "Point" ))))  # "Point" ->ₛ "x")) # Int  |-> (point_x ((Znth ((k - 1 ) - 0 ) hull_cur inhabitant))))
  **  (PointArray.missing_i hull (k - 1 ) 0 k hull_cur )
  **  ((&(((hull + ((k - 1 ) * sizeof( "Point" ))))  # "Point" ->ₛ "y")) # Int  |-> (point_y ((Znth ((k - 1 ) - 0 ) hull_cur inhabitant))))
  **  (PointArray.full pts n pts_sorted )
  **  (PointArray.undef_seg hull k (2 * n ) )
.

Definition andrew_build_from_sorted_partial_solve_wit_17 :=
forall (pts_l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pts: Z) (n: Z) (hull: Z) (pts_sorted: (@list Point)) (hull_cur: (@list Point)) (i: Z) (lower_n: Z) (k: Z)  `(Inhabited Point) (PreH1 : (k > lower_n)) (PreH2 : (0 <= i)) (PreH3 : (i <= (n - 2 ))) (PreH4 : (2 <= lower_n)) (PreH5 : (lower_n <= k)) (PreH6 : (k < (2 * n ))) (PreH7 : (2 <= n)) (PreH8 : (n <= 50000)) (PreH9 : (((@Zlength Point) (pts_l)) = n)) (PreH10 : (((@Zlength Point) (pts_sorted)) = n)) (PreH11 : (points_in_bound pts_sorted )) (PreH12 : (point_permutation pts_l pts_sorted )) (PreH13 : (point_xy_sorted pts_sorted )) (PreH14 : (point_in_bound (Znth i pts_sorted inhabitant) )) (PreH15 : (andrew_upper_scan_inv pts_sorted hull_cur (i + 1 ) k lower_n )) (PreH16 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((lower_n - 1 )) (((@Zlength Point) (hull_cur))) (hull_cur)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (lower_n) (hull_cur))) ((i + 1 ))) X )),
  (PointArray.seg hull 0 k hull_cur )
  **  (PointArray.full pts n pts_sorted )
  **  (PointArray.undef_seg hull k (2 * n ) )
|--
  “ (k > lower_n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= (n - 2 )) ”
  &&  “ (2 <= lower_n) ”
  &&  “ (lower_n <= k) ”
  &&  “ (k < (2 * n )) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (((@Zlength Point) (pts_l)) = n) ”
  &&  “ (((@Zlength Point) (pts_sorted)) = n) ”
  &&  “ (points_in_bound pts_sorted ) ”
  &&  “ (point_permutation pts_l pts_sorted ) ”
  &&  “ (point_xy_sorted pts_sorted ) ”
  &&  “ (point_in_bound (Znth i pts_sorted inhabitant) ) ”
  &&  “ (andrew_upper_scan_inv pts_sorted hull_cur (i + 1 ) k lower_n ) ”
  &&  “ ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((lower_n - 1 )) (((@Zlength Point) (hull_cur))) (hull_cur)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (lower_n) (hull_cur))) ((i + 1 ))) X ) ”
  &&  ((&(((hull + ((k - 1 ) * sizeof( "Point" ))))  # "Point" ->ₛ "y")) # Int  |-> (point_y ((Znth ((k - 1 ) - 0 ) hull_cur inhabitant))))
  **  (PointArray.missing_i hull (k - 1 ) 0 k hull_cur )
  **  ((&(((hull + ((k - 1 ) * sizeof( "Point" ))))  # "Point" ->ₛ "x")) # Int  |-> (point_x ((Znth ((k - 1 ) - 0 ) hull_cur inhabitant))))
  **  (PointArray.full pts n pts_sorted )
  **  (PointArray.undef_seg hull k (2 * n ) )
.

Definition andrew_build_from_sorted_partial_solve_wit_18 :=
forall (pts_l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pts: Z) (n: Z) (hull: Z) (pts_sorted: (@list Point)) (hull_cur: (@list Point)) (i: Z) (lower_n: Z) (k: Z)  `(Inhabited Point) (PreH1 : (k > lower_n)) (PreH2 : (0 <= i)) (PreH3 : (i <= (n - 2 ))) (PreH4 : (2 <= lower_n)) (PreH5 : (lower_n <= k)) (PreH6 : (k < (2 * n ))) (PreH7 : (2 <= n)) (PreH8 : (n <= 50000)) (PreH9 : (((@Zlength Point) (pts_l)) = n)) (PreH10 : (((@Zlength Point) (pts_sorted)) = n)) (PreH11 : (points_in_bound pts_sorted )) (PreH12 : (point_permutation pts_l pts_sorted )) (PreH13 : (point_xy_sorted pts_sorted )) (PreH14 : (point_in_bound (Znth i pts_sorted inhabitant) )) (PreH15 : (andrew_upper_scan_inv pts_sorted hull_cur (i + 1 ) k lower_n )) (PreH16 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((lower_n - 1 )) (((@Zlength Point) (hull_cur))) (hull_cur)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (lower_n) (hull_cur))) ((i + 1 ))) X )),
  (PointArray.seg hull 0 k hull_cur )
  **  (PointArray.full pts n pts_sorted )
  **  (PointArray.undef_seg hull k (2 * n ) )
|--
  “ (k > lower_n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= (n - 2 )) ”
  &&  “ (2 <= lower_n) ”
  &&  “ (lower_n <= k) ”
  &&  “ (k < (2 * n )) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (((@Zlength Point) (pts_l)) = n) ”
  &&  “ (((@Zlength Point) (pts_sorted)) = n) ”
  &&  “ (points_in_bound pts_sorted ) ”
  &&  “ (point_permutation pts_l pts_sorted ) ”
  &&  “ (point_xy_sorted pts_sorted ) ”
  &&  “ (point_in_bound (Znth i pts_sorted inhabitant) ) ”
  &&  “ (andrew_upper_scan_inv pts_sorted hull_cur (i + 1 ) k lower_n ) ”
  &&  “ ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((lower_n - 1 )) (((@Zlength Point) (hull_cur))) (hull_cur)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (lower_n) (hull_cur))) ((i + 1 ))) X ) ”
  &&  ((&(((pts + (i * sizeof( "Point" ))))  # "Point" ->ₛ "x")) # Int  |-> (point_x ((Znth i pts_sorted inhabitant))))
  **  (PointArray.missing_i pts i 0 n pts_sorted )
  **  ((&(((pts + (i * sizeof( "Point" ))))  # "Point" ->ₛ "y")) # Int  |-> (point_y ((Znth i pts_sorted inhabitant))))
  **  (PointArray.seg hull 0 k hull_cur )
  **  (PointArray.undef_seg hull k (2 * n ) )
.

Definition andrew_build_from_sorted_partial_solve_wit_19 :=
forall (pts_l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pts: Z) (n: Z) (hull: Z) (pts_sorted: (@list Point)) (hull_cur: (@list Point)) (i: Z) (lower_n: Z) (k: Z)  `(Inhabited Point) (PreH1 : (k > lower_n)) (PreH2 : (0 <= i)) (PreH3 : (i <= (n - 2 ))) (PreH4 : (2 <= lower_n)) (PreH5 : (lower_n <= k)) (PreH6 : (k < (2 * n ))) (PreH7 : (2 <= n)) (PreH8 : (n <= 50000)) (PreH9 : (((@Zlength Point) (pts_l)) = n)) (PreH10 : (((@Zlength Point) (pts_sorted)) = n)) (PreH11 : (points_in_bound pts_sorted )) (PreH12 : (point_permutation pts_l pts_sorted )) (PreH13 : (point_xy_sorted pts_sorted )) (PreH14 : (point_in_bound (Znth i pts_sorted inhabitant) )) (PreH15 : (andrew_upper_scan_inv pts_sorted hull_cur (i + 1 ) k lower_n )) (PreH16 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((lower_n - 1 )) (((@Zlength Point) (hull_cur))) (hull_cur)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (lower_n) (hull_cur))) ((i + 1 ))) X )),
  (PointArray.full pts n pts_sorted )
  **  (PointArray.seg hull 0 k hull_cur )
  **  (PointArray.undef_seg hull k (2 * n ) )
|--
  “ (k > lower_n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= (n - 2 )) ”
  &&  “ (2 <= lower_n) ”
  &&  “ (lower_n <= k) ”
  &&  “ (k < (2 * n )) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (((@Zlength Point) (pts_l)) = n) ”
  &&  “ (((@Zlength Point) (pts_sorted)) = n) ”
  &&  “ (points_in_bound pts_sorted ) ”
  &&  “ (point_permutation pts_l pts_sorted ) ”
  &&  “ (point_xy_sorted pts_sorted ) ”
  &&  “ (point_in_bound (Znth i pts_sorted inhabitant) ) ”
  &&  “ (andrew_upper_scan_inv pts_sorted hull_cur (i + 1 ) k lower_n ) ”
  &&  “ ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((lower_n - 1 )) (((@Zlength Point) (hull_cur))) (hull_cur)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (lower_n) (hull_cur))) ((i + 1 ))) X ) ”
  &&  ((&(((pts + (i * sizeof( "Point" ))))  # "Point" ->ₛ "y")) # Int  |-> (point_y ((Znth i pts_sorted inhabitant))))
  **  (PointArray.missing_i pts i 0 n pts_sorted )
  **  ((&(((pts + (i * sizeof( "Point" ))))  # "Point" ->ₛ "x")) # Int  |-> (point_x ((Znth i pts_sorted inhabitant))))
  **  (PointArray.seg hull 0 k hull_cur )
  **  (PointArray.undef_seg hull k (2 * n ) )
.

Definition andrew_build_from_sorted_partial_solve_wit_20_pure :=
(
forall (pts_l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pts: Z) (n: Z) (hull: Z) (pts_sorted: (@list Point)) (hull_cur: (@list Point)) (i: Z) (lower_n: Z) (k: Z)  `(Inhabited Point) (PreH1 : (k > lower_n)) (PreH2 : (0 <= i)) (PreH3 : (i <= (n - 2 ))) (PreH4 : (2 <= lower_n)) (PreH5 : (lower_n <= k)) (PreH6 : (k < (2 * n ))) (PreH7 : (2 <= n)) (PreH8 : (n <= 50000)) (PreH9 : (((@Zlength Point) (pts_l)) = n)) (PreH10 : (((@Zlength Point) (pts_sorted)) = n)) (PreH11 : (points_in_bound pts_sorted )) (PreH12 : (point_permutation pts_l pts_sorted )) (PreH13 : (point_xy_sorted pts_sorted )) (PreH14 : (point_in_bound (Znth i pts_sorted inhabitant) )) (PreH15 : (andrew_upper_scan_inv pts_sorted hull_cur (i + 1 ) k lower_n )) (PreH16 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((lower_n - 1 )) (((@Zlength Point) (hull_cur))) (hull_cur)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (lower_n) (hull_cur))) ((i + 1 ))) X )),
  (PointArray.full pts n pts_sorted )
  **  (PointArray.seg hull 0 k hull_cur )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "lower_n" ) )) # Int  |-> lower_n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  (PointArray.undef_seg hull k (2 * n ) )
|--
  “ ((point_y ((Znth i pts_sorted inhabitant))) <= point_bound) ”
  &&  “ ((-point_bound) <= (point_y ((Znth i pts_sorted inhabitant)))) ”
  &&  “ ((point_x ((Znth i pts_sorted inhabitant))) <= point_bound) ”
  &&  “ ((-point_bound) <= (point_x ((Znth i pts_sorted inhabitant)))) ”
  &&  “ ((point_y ((Znth ((k - 1 ) - 0 ) hull_cur inhabitant))) <= point_bound) ”
  &&  “ ((-point_bound) <= (point_y ((Znth ((k - 1 ) - 0 ) hull_cur inhabitant)))) ”
  &&  “ ((point_x ((Znth ((k - 1 ) - 0 ) hull_cur inhabitant))) <= point_bound) ”
  &&  “ ((-point_bound) <= (point_x ((Znth ((k - 1 ) - 0 ) hull_cur inhabitant)))) ”
  &&  “ ((point_y ((Znth ((k - 2 ) - 0 ) hull_cur inhabitant))) <= point_bound) ”
  &&  “ ((-point_bound) <= (point_y ((Znth ((k - 2 ) - 0 ) hull_cur inhabitant)))) ”
  &&  “ ((point_x ((Znth ((k - 2 ) - 0 ) hull_cur inhabitant))) <= point_bound) ”
  &&  “ ((-point_bound) <= (point_x ((Znth ((k - 2 ) - 0 ) hull_cur inhabitant)))) ”
) \/
(
forall (pts_l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pts: Z) (n: Z) (hull: Z) (pts_sorted: (@list Point)) (hull_cur: (@list Point)) (i: Z) (lower_n: Z) (k: Z)  `(Inhabited Point) (PreH1 : (k <= INT_MAX)) (PreH2 : (lower_n <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : (k >= INT_MIN)) (PreH6 : (lower_n >= INT_MIN)) (PreH7 : (n >= INT_MIN)) (PreH8 : (i >= INT_MIN)) (PreH9 : (k > lower_n)) (PreH10 : (0 <= i)) (PreH11 : (i <= (n - 2 ))) (PreH12 : (2 <= lower_n)) (PreH13 : (lower_n <= k)) (PreH14 : (k < (2 * n ))) (PreH15 : (2 <= n)) (PreH16 : (n <= 50000)) (PreH17 : (((@Zlength Point) (pts_l)) = n)) (PreH18 : (((@Zlength Point) (pts_sorted)) = n)) (PreH19 : (points_in_bound pts_sorted )) (PreH20 : (point_permutation pts_l pts_sorted )) (PreH21 : (point_xy_sorted pts_sorted )) (PreH22 : (point_in_bound (Znth i pts_sorted inhabitant) )) (PreH23 : (andrew_upper_scan_inv pts_sorted hull_cur (i + 1 ) k lower_n )) (PreH24 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((lower_n - 1 )) (((@Zlength Point) (hull_cur))) (hull_cur)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (lower_n) (hull_cur))) ((i + 1 ))) X )),
  (PointArray.full pts n pts_sorted )
  **  (PointArray.seg hull 0 k hull_cur )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "lower_n" ) )) # Int  |-> lower_n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  (PointArray.undef_seg hull k (2 * n ) )
|--
  “ ((-point_bound) <= (point_x ((Znth ((k - 2 ) - 0 ) hull_cur inhabitant)))) ”
  &&  “ ((point_x ((Znth ((k - 2 ) - 0 ) hull_cur inhabitant))) <= point_bound) ”
  &&  “ ((-point_bound) <= (point_y ((Znth ((k - 2 ) - 0 ) hull_cur inhabitant)))) ”
  &&  “ ((point_y ((Znth ((k - 2 ) - 0 ) hull_cur inhabitant))) <= point_bound) ”
  &&  “ ((-point_bound) <= (point_x ((Znth ((k - 1 ) - 0 ) hull_cur inhabitant)))) ”
  &&  “ ((point_x ((Znth ((k - 1 ) - 0 ) hull_cur inhabitant))) <= point_bound) ”
  &&  “ ((-point_bound) <= (point_y ((Znth ((k - 1 ) - 0 ) hull_cur inhabitant)))) ”
  &&  “ ((point_y ((Znth ((k - 1 ) - 0 ) hull_cur inhabitant))) <= point_bound) ”
  &&  “ ((-point_bound) <= (point_x ((Znth i pts_sorted inhabitant)))) ”
  &&  “ ((point_x ((Znth i pts_sorted inhabitant))) <= point_bound) ”
  &&  “ ((-point_bound) <= (point_y ((Znth i pts_sorted inhabitant)))) ”
  &&  “ ((point_y ((Znth i pts_sorted inhabitant))) <= point_bound) ”
).

Definition andrew_build_from_sorted_partial_solve_wit_20_pure_split_goal_1 :=
forall (pts_l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pts: Z) (n: Z) (hull: Z) (pts_sorted: (@list Point)) (hull_cur: (@list Point)) (i: Z) (lower_n: Z) (k: Z)  `(Inhabited Point) (PreH1 : (k <= INT_MAX)) (PreH2 : (lower_n <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : (k >= INT_MIN)) (PreH6 : (lower_n >= INT_MIN)) (PreH7 : (n >= INT_MIN)) (PreH8 : (i >= INT_MIN)) (PreH9 : (k > lower_n)) (PreH10 : (0 <= i)) (PreH11 : (i <= (n - 2 ))) (PreH12 : (2 <= lower_n)) (PreH13 : (lower_n <= k)) (PreH14 : (k < (2 * n ))) (PreH15 : (2 <= n)) (PreH16 : (n <= 50000)) (PreH17 : (((@Zlength Point) (pts_l)) = n)) (PreH18 : (((@Zlength Point) (pts_sorted)) = n)) (PreH19 : (points_in_bound pts_sorted )) (PreH20 : (point_permutation pts_l pts_sorted )) (PreH21 : (point_xy_sorted pts_sorted )) (PreH22 : (point_in_bound (Znth i pts_sorted inhabitant) )) (PreH23 : (andrew_upper_scan_inv pts_sorted hull_cur (i + 1 ) k lower_n )) (PreH24 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((lower_n - 1 )) (((@Zlength Point) (hull_cur))) (hull_cur)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (lower_n) (hull_cur))) ((i + 1 ))) X )),
  (PointArray.full pts n pts_sorted )
  **  (PointArray.seg hull 0 k hull_cur )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "lower_n" ) )) # Int  |-> lower_n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  (PointArray.undef_seg hull k (2 * n ) )
|--
  “ ((-point_bound) <= (point_x ((Znth ((k - 2 ) - 0 ) hull_cur inhabitant)))) ”
.

Definition andrew_build_from_sorted_partial_solve_wit_20_pure_split_goal_2 :=
forall (pts_l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pts: Z) (n: Z) (hull: Z) (pts_sorted: (@list Point)) (hull_cur: (@list Point)) (i: Z) (lower_n: Z) (k: Z)  `(Inhabited Point) (PreH1 : (k <= INT_MAX)) (PreH2 : (lower_n <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : (k >= INT_MIN)) (PreH6 : (lower_n >= INT_MIN)) (PreH7 : (n >= INT_MIN)) (PreH8 : (i >= INT_MIN)) (PreH9 : (k > lower_n)) (PreH10 : (0 <= i)) (PreH11 : (i <= (n - 2 ))) (PreH12 : (2 <= lower_n)) (PreH13 : (lower_n <= k)) (PreH14 : (k < (2 * n ))) (PreH15 : (2 <= n)) (PreH16 : (n <= 50000)) (PreH17 : (((@Zlength Point) (pts_l)) = n)) (PreH18 : (((@Zlength Point) (pts_sorted)) = n)) (PreH19 : (points_in_bound pts_sorted )) (PreH20 : (point_permutation pts_l pts_sorted )) (PreH21 : (point_xy_sorted pts_sorted )) (PreH22 : (point_in_bound (Znth i pts_sorted inhabitant) )) (PreH23 : (andrew_upper_scan_inv pts_sorted hull_cur (i + 1 ) k lower_n )) (PreH24 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((lower_n - 1 )) (((@Zlength Point) (hull_cur))) (hull_cur)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (lower_n) (hull_cur))) ((i + 1 ))) X )),
  (PointArray.full pts n pts_sorted )
  **  (PointArray.seg hull 0 k hull_cur )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "lower_n" ) )) # Int  |-> lower_n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  (PointArray.undef_seg hull k (2 * n ) )
|--
  “ ((point_x ((Znth ((k - 2 ) - 0 ) hull_cur inhabitant))) <= point_bound) ”
.

Definition andrew_build_from_sorted_partial_solve_wit_20_pure_split_goal_3 :=
forall (pts_l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pts: Z) (n: Z) (hull: Z) (pts_sorted: (@list Point)) (hull_cur: (@list Point)) (i: Z) (lower_n: Z) (k: Z)  `(Inhabited Point) (PreH1 : (k <= INT_MAX)) (PreH2 : (lower_n <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : (k >= INT_MIN)) (PreH6 : (lower_n >= INT_MIN)) (PreH7 : (n >= INT_MIN)) (PreH8 : (i >= INT_MIN)) (PreH9 : (k > lower_n)) (PreH10 : (0 <= i)) (PreH11 : (i <= (n - 2 ))) (PreH12 : (2 <= lower_n)) (PreH13 : (lower_n <= k)) (PreH14 : (k < (2 * n ))) (PreH15 : (2 <= n)) (PreH16 : (n <= 50000)) (PreH17 : (((@Zlength Point) (pts_l)) = n)) (PreH18 : (((@Zlength Point) (pts_sorted)) = n)) (PreH19 : (points_in_bound pts_sorted )) (PreH20 : (point_permutation pts_l pts_sorted )) (PreH21 : (point_xy_sorted pts_sorted )) (PreH22 : (point_in_bound (Znth i pts_sorted inhabitant) )) (PreH23 : (andrew_upper_scan_inv pts_sorted hull_cur (i + 1 ) k lower_n )) (PreH24 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((lower_n - 1 )) (((@Zlength Point) (hull_cur))) (hull_cur)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (lower_n) (hull_cur))) ((i + 1 ))) X )),
  (PointArray.full pts n pts_sorted )
  **  (PointArray.seg hull 0 k hull_cur )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "lower_n" ) )) # Int  |-> lower_n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  (PointArray.undef_seg hull k (2 * n ) )
|--
  “ ((-point_bound) <= (point_y ((Znth ((k - 2 ) - 0 ) hull_cur inhabitant)))) ”
.

Definition andrew_build_from_sorted_partial_solve_wit_20_pure_split_goal_4 :=
forall (pts_l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pts: Z) (n: Z) (hull: Z) (pts_sorted: (@list Point)) (hull_cur: (@list Point)) (i: Z) (lower_n: Z) (k: Z)  `(Inhabited Point) (PreH1 : (k <= INT_MAX)) (PreH2 : (lower_n <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : (k >= INT_MIN)) (PreH6 : (lower_n >= INT_MIN)) (PreH7 : (n >= INT_MIN)) (PreH8 : (i >= INT_MIN)) (PreH9 : (k > lower_n)) (PreH10 : (0 <= i)) (PreH11 : (i <= (n - 2 ))) (PreH12 : (2 <= lower_n)) (PreH13 : (lower_n <= k)) (PreH14 : (k < (2 * n ))) (PreH15 : (2 <= n)) (PreH16 : (n <= 50000)) (PreH17 : (((@Zlength Point) (pts_l)) = n)) (PreH18 : (((@Zlength Point) (pts_sorted)) = n)) (PreH19 : (points_in_bound pts_sorted )) (PreH20 : (point_permutation pts_l pts_sorted )) (PreH21 : (point_xy_sorted pts_sorted )) (PreH22 : (point_in_bound (Znth i pts_sorted inhabitant) )) (PreH23 : (andrew_upper_scan_inv pts_sorted hull_cur (i + 1 ) k lower_n )) (PreH24 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((lower_n - 1 )) (((@Zlength Point) (hull_cur))) (hull_cur)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (lower_n) (hull_cur))) ((i + 1 ))) X )),
  (PointArray.full pts n pts_sorted )
  **  (PointArray.seg hull 0 k hull_cur )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "lower_n" ) )) # Int  |-> lower_n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  (PointArray.undef_seg hull k (2 * n ) )
|--
  “ ((point_y ((Znth ((k - 2 ) - 0 ) hull_cur inhabitant))) <= point_bound) ”
.

Definition andrew_build_from_sorted_partial_solve_wit_20_pure_split_goal_5 :=
forall (pts_l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pts: Z) (n: Z) (hull: Z) (pts_sorted: (@list Point)) (hull_cur: (@list Point)) (i: Z) (lower_n: Z) (k: Z)  `(Inhabited Point) (PreH1 : (k <= INT_MAX)) (PreH2 : (lower_n <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : (k >= INT_MIN)) (PreH6 : (lower_n >= INT_MIN)) (PreH7 : (n >= INT_MIN)) (PreH8 : (i >= INT_MIN)) (PreH9 : (k > lower_n)) (PreH10 : (0 <= i)) (PreH11 : (i <= (n - 2 ))) (PreH12 : (2 <= lower_n)) (PreH13 : (lower_n <= k)) (PreH14 : (k < (2 * n ))) (PreH15 : (2 <= n)) (PreH16 : (n <= 50000)) (PreH17 : (((@Zlength Point) (pts_l)) = n)) (PreH18 : (((@Zlength Point) (pts_sorted)) = n)) (PreH19 : (points_in_bound pts_sorted )) (PreH20 : (point_permutation pts_l pts_sorted )) (PreH21 : (point_xy_sorted pts_sorted )) (PreH22 : (point_in_bound (Znth i pts_sorted inhabitant) )) (PreH23 : (andrew_upper_scan_inv pts_sorted hull_cur (i + 1 ) k lower_n )) (PreH24 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((lower_n - 1 )) (((@Zlength Point) (hull_cur))) (hull_cur)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (lower_n) (hull_cur))) ((i + 1 ))) X )),
  (PointArray.full pts n pts_sorted )
  **  (PointArray.seg hull 0 k hull_cur )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "lower_n" ) )) # Int  |-> lower_n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  (PointArray.undef_seg hull k (2 * n ) )
|--
  “ ((-point_bound) <= (point_x ((Znth ((k - 1 ) - 0 ) hull_cur inhabitant)))) ”
.

Definition andrew_build_from_sorted_partial_solve_wit_20_pure_split_goal_6 :=
forall (pts_l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pts: Z) (n: Z) (hull: Z) (pts_sorted: (@list Point)) (hull_cur: (@list Point)) (i: Z) (lower_n: Z) (k: Z)  `(Inhabited Point) (PreH1 : (k <= INT_MAX)) (PreH2 : (lower_n <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : (k >= INT_MIN)) (PreH6 : (lower_n >= INT_MIN)) (PreH7 : (n >= INT_MIN)) (PreH8 : (i >= INT_MIN)) (PreH9 : (k > lower_n)) (PreH10 : (0 <= i)) (PreH11 : (i <= (n - 2 ))) (PreH12 : (2 <= lower_n)) (PreH13 : (lower_n <= k)) (PreH14 : (k < (2 * n ))) (PreH15 : (2 <= n)) (PreH16 : (n <= 50000)) (PreH17 : (((@Zlength Point) (pts_l)) = n)) (PreH18 : (((@Zlength Point) (pts_sorted)) = n)) (PreH19 : (points_in_bound pts_sorted )) (PreH20 : (point_permutation pts_l pts_sorted )) (PreH21 : (point_xy_sorted pts_sorted )) (PreH22 : (point_in_bound (Znth i pts_sorted inhabitant) )) (PreH23 : (andrew_upper_scan_inv pts_sorted hull_cur (i + 1 ) k lower_n )) (PreH24 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((lower_n - 1 )) (((@Zlength Point) (hull_cur))) (hull_cur)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (lower_n) (hull_cur))) ((i + 1 ))) X )),
  (PointArray.full pts n pts_sorted )
  **  (PointArray.seg hull 0 k hull_cur )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "lower_n" ) )) # Int  |-> lower_n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  (PointArray.undef_seg hull k (2 * n ) )
|--
  “ ((point_x ((Znth ((k - 1 ) - 0 ) hull_cur inhabitant))) <= point_bound) ”
.

Definition andrew_build_from_sorted_partial_solve_wit_20_pure_split_goal_7 :=
forall (pts_l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pts: Z) (n: Z) (hull: Z) (pts_sorted: (@list Point)) (hull_cur: (@list Point)) (i: Z) (lower_n: Z) (k: Z)  `(Inhabited Point) (PreH1 : (k <= INT_MAX)) (PreH2 : (lower_n <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : (k >= INT_MIN)) (PreH6 : (lower_n >= INT_MIN)) (PreH7 : (n >= INT_MIN)) (PreH8 : (i >= INT_MIN)) (PreH9 : (k > lower_n)) (PreH10 : (0 <= i)) (PreH11 : (i <= (n - 2 ))) (PreH12 : (2 <= lower_n)) (PreH13 : (lower_n <= k)) (PreH14 : (k < (2 * n ))) (PreH15 : (2 <= n)) (PreH16 : (n <= 50000)) (PreH17 : (((@Zlength Point) (pts_l)) = n)) (PreH18 : (((@Zlength Point) (pts_sorted)) = n)) (PreH19 : (points_in_bound pts_sorted )) (PreH20 : (point_permutation pts_l pts_sorted )) (PreH21 : (point_xy_sorted pts_sorted )) (PreH22 : (point_in_bound (Znth i pts_sorted inhabitant) )) (PreH23 : (andrew_upper_scan_inv pts_sorted hull_cur (i + 1 ) k lower_n )) (PreH24 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((lower_n - 1 )) (((@Zlength Point) (hull_cur))) (hull_cur)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (lower_n) (hull_cur))) ((i + 1 ))) X )),
  (PointArray.full pts n pts_sorted )
  **  (PointArray.seg hull 0 k hull_cur )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "lower_n" ) )) # Int  |-> lower_n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  (PointArray.undef_seg hull k (2 * n ) )
|--
  “ ((-point_bound) <= (point_y ((Znth ((k - 1 ) - 0 ) hull_cur inhabitant)))) ”
.

Definition andrew_build_from_sorted_partial_solve_wit_20_pure_split_goal_8 :=
forall (pts_l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pts: Z) (n: Z) (hull: Z) (pts_sorted: (@list Point)) (hull_cur: (@list Point)) (i: Z) (lower_n: Z) (k: Z)  `(Inhabited Point) (PreH1 : (k <= INT_MAX)) (PreH2 : (lower_n <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : (k >= INT_MIN)) (PreH6 : (lower_n >= INT_MIN)) (PreH7 : (n >= INT_MIN)) (PreH8 : (i >= INT_MIN)) (PreH9 : (k > lower_n)) (PreH10 : (0 <= i)) (PreH11 : (i <= (n - 2 ))) (PreH12 : (2 <= lower_n)) (PreH13 : (lower_n <= k)) (PreH14 : (k < (2 * n ))) (PreH15 : (2 <= n)) (PreH16 : (n <= 50000)) (PreH17 : (((@Zlength Point) (pts_l)) = n)) (PreH18 : (((@Zlength Point) (pts_sorted)) = n)) (PreH19 : (points_in_bound pts_sorted )) (PreH20 : (point_permutation pts_l pts_sorted )) (PreH21 : (point_xy_sorted pts_sorted )) (PreH22 : (point_in_bound (Znth i pts_sorted inhabitant) )) (PreH23 : (andrew_upper_scan_inv pts_sorted hull_cur (i + 1 ) k lower_n )) (PreH24 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((lower_n - 1 )) (((@Zlength Point) (hull_cur))) (hull_cur)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (lower_n) (hull_cur))) ((i + 1 ))) X )),
  (PointArray.full pts n pts_sorted )
  **  (PointArray.seg hull 0 k hull_cur )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "lower_n" ) )) # Int  |-> lower_n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  (PointArray.undef_seg hull k (2 * n ) )
|--
  “ ((point_y ((Znth ((k - 1 ) - 0 ) hull_cur inhabitant))) <= point_bound) ”
.

Definition andrew_build_from_sorted_partial_solve_wit_20_pure_split_goal_9 :=
forall (pts_l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pts: Z) (n: Z) (hull: Z) (pts_sorted: (@list Point)) (hull_cur: (@list Point)) (i: Z) (lower_n: Z) (k: Z)  `(Inhabited Point) (PreH1 : (k <= INT_MAX)) (PreH2 : (lower_n <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : (k >= INT_MIN)) (PreH6 : (lower_n >= INT_MIN)) (PreH7 : (n >= INT_MIN)) (PreH8 : (i >= INT_MIN)) (PreH9 : (k > lower_n)) (PreH10 : (0 <= i)) (PreH11 : (i <= (n - 2 ))) (PreH12 : (2 <= lower_n)) (PreH13 : (lower_n <= k)) (PreH14 : (k < (2 * n ))) (PreH15 : (2 <= n)) (PreH16 : (n <= 50000)) (PreH17 : (((@Zlength Point) (pts_l)) = n)) (PreH18 : (((@Zlength Point) (pts_sorted)) = n)) (PreH19 : (points_in_bound pts_sorted )) (PreH20 : (point_permutation pts_l pts_sorted )) (PreH21 : (point_xy_sorted pts_sorted )) (PreH22 : (point_in_bound (Znth i pts_sorted inhabitant) )) (PreH23 : (andrew_upper_scan_inv pts_sorted hull_cur (i + 1 ) k lower_n )) (PreH24 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((lower_n - 1 )) (((@Zlength Point) (hull_cur))) (hull_cur)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (lower_n) (hull_cur))) ((i + 1 ))) X )),
  (PointArray.full pts n pts_sorted )
  **  (PointArray.seg hull 0 k hull_cur )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "lower_n" ) )) # Int  |-> lower_n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  (PointArray.undef_seg hull k (2 * n ) )
|--
  “ ((-point_bound) <= (point_x ((Znth i pts_sorted inhabitant)))) ”
.

Definition andrew_build_from_sorted_partial_solve_wit_20_pure_split_goal_10 :=
forall (pts_l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pts: Z) (n: Z) (hull: Z) (pts_sorted: (@list Point)) (hull_cur: (@list Point)) (i: Z) (lower_n: Z) (k: Z)  `(Inhabited Point) (PreH1 : (k <= INT_MAX)) (PreH2 : (lower_n <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : (k >= INT_MIN)) (PreH6 : (lower_n >= INT_MIN)) (PreH7 : (n >= INT_MIN)) (PreH8 : (i >= INT_MIN)) (PreH9 : (k > lower_n)) (PreH10 : (0 <= i)) (PreH11 : (i <= (n - 2 ))) (PreH12 : (2 <= lower_n)) (PreH13 : (lower_n <= k)) (PreH14 : (k < (2 * n ))) (PreH15 : (2 <= n)) (PreH16 : (n <= 50000)) (PreH17 : (((@Zlength Point) (pts_l)) = n)) (PreH18 : (((@Zlength Point) (pts_sorted)) = n)) (PreH19 : (points_in_bound pts_sorted )) (PreH20 : (point_permutation pts_l pts_sorted )) (PreH21 : (point_xy_sorted pts_sorted )) (PreH22 : (point_in_bound (Znth i pts_sorted inhabitant) )) (PreH23 : (andrew_upper_scan_inv pts_sorted hull_cur (i + 1 ) k lower_n )) (PreH24 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((lower_n - 1 )) (((@Zlength Point) (hull_cur))) (hull_cur)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (lower_n) (hull_cur))) ((i + 1 ))) X )),
  (PointArray.full pts n pts_sorted )
  **  (PointArray.seg hull 0 k hull_cur )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "lower_n" ) )) # Int  |-> lower_n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  (PointArray.undef_seg hull k (2 * n ) )
|--
  “ ((point_x ((Znth i pts_sorted inhabitant))) <= point_bound) ”
.

Definition andrew_build_from_sorted_partial_solve_wit_20_pure_split_goal_11 :=
forall (pts_l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pts: Z) (n: Z) (hull: Z) (pts_sorted: (@list Point)) (hull_cur: (@list Point)) (i: Z) (lower_n: Z) (k: Z)  `(Inhabited Point) (PreH1 : (k <= INT_MAX)) (PreH2 : (lower_n <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : (k >= INT_MIN)) (PreH6 : (lower_n >= INT_MIN)) (PreH7 : (n >= INT_MIN)) (PreH8 : (i >= INT_MIN)) (PreH9 : (k > lower_n)) (PreH10 : (0 <= i)) (PreH11 : (i <= (n - 2 ))) (PreH12 : (2 <= lower_n)) (PreH13 : (lower_n <= k)) (PreH14 : (k < (2 * n ))) (PreH15 : (2 <= n)) (PreH16 : (n <= 50000)) (PreH17 : (((@Zlength Point) (pts_l)) = n)) (PreH18 : (((@Zlength Point) (pts_sorted)) = n)) (PreH19 : (points_in_bound pts_sorted )) (PreH20 : (point_permutation pts_l pts_sorted )) (PreH21 : (point_xy_sorted pts_sorted )) (PreH22 : (point_in_bound (Znth i pts_sorted inhabitant) )) (PreH23 : (andrew_upper_scan_inv pts_sorted hull_cur (i + 1 ) k lower_n )) (PreH24 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((lower_n - 1 )) (((@Zlength Point) (hull_cur))) (hull_cur)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (lower_n) (hull_cur))) ((i + 1 ))) X )),
  (PointArray.full pts n pts_sorted )
  **  (PointArray.seg hull 0 k hull_cur )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "lower_n" ) )) # Int  |-> lower_n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  (PointArray.undef_seg hull k (2 * n ) )
|--
  “ ((-point_bound) <= (point_y ((Znth i pts_sorted inhabitant)))) ”
.

Definition andrew_build_from_sorted_partial_solve_wit_20_pure_split_goal_12 :=
forall (pts_l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pts: Z) (n: Z) (hull: Z) (pts_sorted: (@list Point)) (hull_cur: (@list Point)) (i: Z) (lower_n: Z) (k: Z)  `(Inhabited Point) (PreH1 : (k <= INT_MAX)) (PreH2 : (lower_n <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : (k >= INT_MIN)) (PreH6 : (lower_n >= INT_MIN)) (PreH7 : (n >= INT_MIN)) (PreH8 : (i >= INT_MIN)) (PreH9 : (k > lower_n)) (PreH10 : (0 <= i)) (PreH11 : (i <= (n - 2 ))) (PreH12 : (2 <= lower_n)) (PreH13 : (lower_n <= k)) (PreH14 : (k < (2 * n ))) (PreH15 : (2 <= n)) (PreH16 : (n <= 50000)) (PreH17 : (((@Zlength Point) (pts_l)) = n)) (PreH18 : (((@Zlength Point) (pts_sorted)) = n)) (PreH19 : (points_in_bound pts_sorted )) (PreH20 : (point_permutation pts_l pts_sorted )) (PreH21 : (point_xy_sorted pts_sorted )) (PreH22 : (point_in_bound (Znth i pts_sorted inhabitant) )) (PreH23 : (andrew_upper_scan_inv pts_sorted hull_cur (i + 1 ) k lower_n )) (PreH24 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((lower_n - 1 )) (((@Zlength Point) (hull_cur))) (hull_cur)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (lower_n) (hull_cur))) ((i + 1 ))) X )),
  (PointArray.full pts n pts_sorted )
  **  (PointArray.seg hull 0 k hull_cur )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "lower_n" ) )) # Int  |-> lower_n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  (PointArray.undef_seg hull k (2 * n ) )
|--
  “ ((point_y ((Znth i pts_sorted inhabitant))) <= point_bound) ”
.

Definition andrew_build_from_sorted_partial_solve_wit_20_aux :=
forall (pts_l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pts: Z) (n: Z) (hull: Z) (pts_sorted: (@list Point)) (hull_cur: (@list Point)) (i: Z) (lower_n: Z) (k: Z)  `(Inhabited Point) (PreH1 : (k > lower_n)) (PreH2 : (0 <= i)) (PreH3 : (i <= (n - 2 ))) (PreH4 : (2 <= lower_n)) (PreH5 : (lower_n <= k)) (PreH6 : (k < (2 * n ))) (PreH7 : (2 <= n)) (PreH8 : (n <= 50000)) (PreH9 : (((@Zlength Point) (pts_l)) = n)) (PreH10 : (((@Zlength Point) (pts_sorted)) = n)) (PreH11 : (points_in_bound pts_sorted )) (PreH12 : (point_permutation pts_l pts_sorted )) (PreH13 : (point_xy_sorted pts_sorted )) (PreH14 : (point_in_bound (Znth i pts_sorted inhabitant) )) (PreH15 : (andrew_upper_scan_inv pts_sorted hull_cur (i + 1 ) k lower_n )) (PreH16 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((lower_n - 1 )) (((@Zlength Point) (hull_cur))) (hull_cur)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (lower_n) (hull_cur))) ((i + 1 ))) X )),
  (PointArray.full pts n pts_sorted )
  **  (PointArray.seg hull 0 k hull_cur )
  **  (PointArray.undef_seg hull k (2 * n ) )
|--
  “ ((-point_bound) <= (point_x ((Znth ((k - 2 ) - 0 ) hull_cur inhabitant)))) ”
  &&  “ ((point_x ((Znth ((k - 2 ) - 0 ) hull_cur inhabitant))) <= point_bound) ”
  &&  “ ((-point_bound) <= (point_y ((Znth ((k - 2 ) - 0 ) hull_cur inhabitant)))) ”
  &&  “ ((point_y ((Znth ((k - 2 ) - 0 ) hull_cur inhabitant))) <= point_bound) ”
  &&  “ ((-point_bound) <= (point_x ((Znth ((k - 1 ) - 0 ) hull_cur inhabitant)))) ”
  &&  “ ((point_x ((Znth ((k - 1 ) - 0 ) hull_cur inhabitant))) <= point_bound) ”
  &&  “ ((-point_bound) <= (point_y ((Znth ((k - 1 ) - 0 ) hull_cur inhabitant)))) ”
  &&  “ ((point_y ((Znth ((k - 1 ) - 0 ) hull_cur inhabitant))) <= point_bound) ”
  &&  “ ((-point_bound) <= (point_x ((Znth i pts_sorted inhabitant)))) ”
  &&  “ ((point_x ((Znth i pts_sorted inhabitant))) <= point_bound) ”
  &&  “ ((-point_bound) <= (point_y ((Znth i pts_sorted inhabitant)))) ”
  &&  “ ((point_y ((Znth i pts_sorted inhabitant))) <= point_bound) ”
  &&  “ (k > lower_n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= (n - 2 )) ”
  &&  “ (2 <= lower_n) ”
  &&  “ (lower_n <= k) ”
  &&  “ (k < (2 * n )) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (((@Zlength Point) (pts_l)) = n) ”
  &&  “ (((@Zlength Point) (pts_sorted)) = n) ”
  &&  “ (points_in_bound pts_sorted ) ”
  &&  “ (point_permutation pts_l pts_sorted ) ”
  &&  “ (point_xy_sorted pts_sorted ) ”
  &&  “ (point_in_bound (Znth i pts_sorted inhabitant) ) ”
  &&  “ (andrew_upper_scan_inv pts_sorted hull_cur (i + 1 ) k lower_n ) ”
  &&  “ ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((lower_n - 1 )) (((@Zlength Point) (hull_cur))) (hull_cur)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (lower_n) (hull_cur))) ((i + 1 ))) X ) ”
  &&  (PointArray.full pts n pts_sorted )
  **  (PointArray.seg hull 0 k hull_cur )
  **  (PointArray.undef_seg hull k (2 * n ) )
.

Definition andrew_build_from_sorted_partial_solve_wit_20 := andrew_build_from_sorted_partial_solve_wit_20_pure -> andrew_build_from_sorted_partial_solve_wit_20_aux.

Definition andrew_build_from_sorted_partial_solve_wit_21 :=
forall (pts_l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pts: Z) (n: Z) (hull: Z) (pts_sorted: (@list Point)) (hull_cur: (@list Point)) (i: Z) (lower_n: Z) (k: Z)  `(Inhabited Point) (PreH1 : (k <= lower_n)) (PreH2 : (0 <= i)) (PreH3 : (i <= (n - 2 ))) (PreH4 : (2 <= lower_n)) (PreH5 : (lower_n <= k)) (PreH6 : (k < (2 * n ))) (PreH7 : (2 <= n)) (PreH8 : (n <= 50000)) (PreH9 : (((@Zlength Point) (pts_l)) = n)) (PreH10 : (((@Zlength Point) (pts_sorted)) = n)) (PreH11 : (points_in_bound pts_sorted )) (PreH12 : (point_permutation pts_l pts_sorted )) (PreH13 : (point_xy_sorted pts_sorted )) (PreH14 : (point_in_bound (Znth i pts_sorted inhabitant) )) (PreH15 : (andrew_upper_scan_inv pts_sorted hull_cur (i + 1 ) k lower_n )) (PreH16 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((lower_n - 1 )) (((@Zlength Point) (hull_cur))) (hull_cur)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (lower_n) (hull_cur))) ((i + 1 ))) X )),
  (PointArray.full pts n pts_sorted )
  **  (PointArray.seg hull 0 k hull_cur )
  **  (PointArray.undef_seg hull k (2 * n ) )
|--
  “ (k <= lower_n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= (n - 2 )) ”
  &&  “ (2 <= lower_n) ”
  &&  “ (lower_n <= k) ”
  &&  “ (k < (2 * n )) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (((@Zlength Point) (pts_l)) = n) ”
  &&  “ (((@Zlength Point) (pts_sorted)) = n) ”
  &&  “ (points_in_bound pts_sorted ) ”
  &&  “ (point_permutation pts_l pts_sorted ) ”
  &&  “ (point_xy_sorted pts_sorted ) ”
  &&  “ (point_in_bound (Znth i pts_sorted inhabitant) ) ”
  &&  “ (andrew_upper_scan_inv pts_sorted hull_cur (i + 1 ) k lower_n ) ”
  &&  “ ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((lower_n - 1 )) (((@Zlength Point) (hull_cur))) (hull_cur)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (lower_n) (hull_cur))) ((i + 1 ))) X ) ”
  &&  ((&(((pts + (i * sizeof( "Point" ))))  # "Point" ->ₛ "x")) # Int  |-> (point_x ((Znth i pts_sorted inhabitant))))
  **  (PointArray.missing_i pts i 0 n pts_sorted )
  **  ((&(((pts + (i * sizeof( "Point" ))))  # "Point" ->ₛ "y")) # Int  |-> (point_y ((Znth i pts_sorted inhabitant))))
  **  (PointArray.seg hull 0 k hull_cur )
  **  (PointArray.undef_seg hull k (2 * n ) )
.

Definition andrew_build_from_sorted_partial_solve_wit_22 :=
forall (pts_l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pts: Z) (n: Z) (hull: Z) (pts_sorted: (@list Point)) (hull_cur: (@list Point)) (i: Z) (lower_n: Z) (k: Z)  `(Inhabited Point) (PreH1 : (k <= lower_n)) (PreH2 : (0 <= i)) (PreH3 : (i <= (n - 2 ))) (PreH4 : (2 <= lower_n)) (PreH5 : (lower_n <= k)) (PreH6 : (k < (2 * n ))) (PreH7 : (2 <= n)) (PreH8 : (n <= 50000)) (PreH9 : (((@Zlength Point) (pts_l)) = n)) (PreH10 : (((@Zlength Point) (pts_sorted)) = n)) (PreH11 : (points_in_bound pts_sorted )) (PreH12 : (point_permutation pts_l pts_sorted )) (PreH13 : (point_xy_sorted pts_sorted )) (PreH14 : (point_in_bound (Znth i pts_sorted inhabitant) )) (PreH15 : (andrew_upper_scan_inv pts_sorted hull_cur (i + 1 ) k lower_n )) (PreH16 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((lower_n - 1 )) (((@Zlength Point) (hull_cur))) (hull_cur)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (lower_n) (hull_cur))) ((i + 1 ))) X )),
  (PointArray.full pts n pts_sorted )
  **  (PointArray.seg hull 0 k hull_cur )
  **  (PointArray.undef_seg hull k (2 * n ) )
|--
  “ (k <= lower_n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= (n - 2 )) ”
  &&  “ (2 <= lower_n) ”
  &&  “ (lower_n <= k) ”
  &&  “ (k < (2 * n )) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (((@Zlength Point) (pts_l)) = n) ”
  &&  “ (((@Zlength Point) (pts_sorted)) = n) ”
  &&  “ (points_in_bound pts_sorted ) ”
  &&  “ (point_permutation pts_l pts_sorted ) ”
  &&  “ (point_xy_sorted pts_sorted ) ”
  &&  “ (point_in_bound (Znth i pts_sorted inhabitant) ) ”
  &&  “ (andrew_upper_scan_inv pts_sorted hull_cur (i + 1 ) k lower_n ) ”
  &&  “ ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((lower_n - 1 )) (((@Zlength Point) (hull_cur))) (hull_cur)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (lower_n) (hull_cur))) ((i + 1 ))) X ) ”
  &&  ((&(((hull + (k * sizeof( "Point" ))))  # "Point" ->ₛ "x")) # Int  |->_)
  **  (PointArray.undef_seg hull (k + 1 ) (2 * n ) )
  **  ((&(((hull + (k * sizeof( "Point" ))))  # "Point" ->ₛ "y")) # Int  |->_)
  **  (PointArray.full pts n pts_sorted )
  **  (PointArray.seg hull 0 k hull_cur )
.

Definition andrew_build_from_sorted_partial_solve_wit_23 :=
forall (pts_l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pts: Z) (n: Z) (hull: Z) (pts_sorted: (@list Point)) (hull_cur: (@list Point)) (i: Z) (lower_n: Z) (k: Z) (retval: Z)  `(Inhabited Point) (PreH1 : (retval > 0)) (PreH2 : (retval = (point_cross_by_value ((point_x ((Znth ((k - 2 ) - 0 ) hull_cur inhabitant)))) ((point_y ((Znth ((k - 2 ) - 0 ) hull_cur inhabitant)))) ((point_x ((Znth ((k - 1 ) - 0 ) hull_cur inhabitant)))) ((point_y ((Znth ((k - 1 ) - 0 ) hull_cur inhabitant)))) ((point_x ((Znth i pts_sorted inhabitant)))) ((point_y ((Znth i pts_sorted inhabitant))))))) (PreH3 : (k > lower_n)) (PreH4 : (0 <= i)) (PreH5 : (i <= (n - 2 ))) (PreH6 : (2 <= lower_n)) (PreH7 : (lower_n <= k)) (PreH8 : (k < (2 * n ))) (PreH9 : (2 <= n)) (PreH10 : (n <= 50000)) (PreH11 : (((@Zlength Point) (pts_l)) = n)) (PreH12 : (((@Zlength Point) (pts_sorted)) = n)) (PreH13 : (points_in_bound pts_sorted )) (PreH14 : (point_permutation pts_l pts_sorted )) (PreH15 : (point_xy_sorted pts_sorted )) (PreH16 : (point_in_bound (Znth i pts_sorted inhabitant) )) (PreH17 : (andrew_upper_scan_inv pts_sorted hull_cur (i + 1 ) k lower_n )) (PreH18 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((lower_n - 1 )) (((@Zlength Point) (hull_cur))) (hull_cur)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (lower_n) (hull_cur))) ((i + 1 ))) X )),
  (PointArray.full pts n pts_sorted )
  **  (PointArray.seg hull 0 k hull_cur )
  **  (PointArray.undef_seg hull k (2 * n ) )
|--
  “ (retval > 0) ”
  &&  “ (retval = (point_cross_by_value ((point_x ((Znth ((k - 2 ) - 0 ) hull_cur inhabitant)))) ((point_y ((Znth ((k - 2 ) - 0 ) hull_cur inhabitant)))) ((point_x ((Znth ((k - 1 ) - 0 ) hull_cur inhabitant)))) ((point_y ((Znth ((k - 1 ) - 0 ) hull_cur inhabitant)))) ((point_x ((Znth i pts_sorted inhabitant)))) ((point_y ((Znth i pts_sorted inhabitant)))))) ”
  &&  “ (k > lower_n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= (n - 2 )) ”
  &&  “ (2 <= lower_n) ”
  &&  “ (lower_n <= k) ”
  &&  “ (k < (2 * n )) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (((@Zlength Point) (pts_l)) = n) ”
  &&  “ (((@Zlength Point) (pts_sorted)) = n) ”
  &&  “ (points_in_bound pts_sorted ) ”
  &&  “ (point_permutation pts_l pts_sorted ) ”
  &&  “ (point_xy_sorted pts_sorted ) ”
  &&  “ (point_in_bound (Znth i pts_sorted inhabitant) ) ”
  &&  “ (andrew_upper_scan_inv pts_sorted hull_cur (i + 1 ) k lower_n ) ”
  &&  “ ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((lower_n - 1 )) (((@Zlength Point) (hull_cur))) (hull_cur)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (lower_n) (hull_cur))) ((i + 1 ))) X ) ”
  &&  ((&(((pts + (i * sizeof( "Point" ))))  # "Point" ->ₛ "x")) # Int  |-> (point_x ((Znth i pts_sorted inhabitant))))
  **  (PointArray.missing_i pts i 0 n pts_sorted )
  **  ((&(((pts + (i * sizeof( "Point" ))))  # "Point" ->ₛ "y")) # Int  |-> (point_y ((Znth i pts_sorted inhabitant))))
  **  (PointArray.seg hull 0 k hull_cur )
  **  (PointArray.undef_seg hull k (2 * n ) )
.

Definition andrew_build_from_sorted_partial_solve_wit_24 :=
forall (pts_l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pts: Z) (n: Z) (hull: Z) (pts_sorted: (@list Point)) (hull_cur: (@list Point)) (i: Z) (lower_n: Z) (k: Z) (retval: Z)  `(Inhabited Point) (PreH1 : (retval > 0)) (PreH2 : (retval = (point_cross_by_value ((point_x ((Znth ((k - 2 ) - 0 ) hull_cur inhabitant)))) ((point_y ((Znth ((k - 2 ) - 0 ) hull_cur inhabitant)))) ((point_x ((Znth ((k - 1 ) - 0 ) hull_cur inhabitant)))) ((point_y ((Znth ((k - 1 ) - 0 ) hull_cur inhabitant)))) ((point_x ((Znth i pts_sorted inhabitant)))) ((point_y ((Znth i pts_sorted inhabitant))))))) (PreH3 : (k > lower_n)) (PreH4 : (0 <= i)) (PreH5 : (i <= (n - 2 ))) (PreH6 : (2 <= lower_n)) (PreH7 : (lower_n <= k)) (PreH8 : (k < (2 * n ))) (PreH9 : (2 <= n)) (PreH10 : (n <= 50000)) (PreH11 : (((@Zlength Point) (pts_l)) = n)) (PreH12 : (((@Zlength Point) (pts_sorted)) = n)) (PreH13 : (points_in_bound pts_sorted )) (PreH14 : (point_permutation pts_l pts_sorted )) (PreH15 : (point_xy_sorted pts_sorted )) (PreH16 : (point_in_bound (Znth i pts_sorted inhabitant) )) (PreH17 : (andrew_upper_scan_inv pts_sorted hull_cur (i + 1 ) k lower_n )) (PreH18 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((lower_n - 1 )) (((@Zlength Point) (hull_cur))) (hull_cur)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (lower_n) (hull_cur))) ((i + 1 ))) X )),
  (PointArray.full pts n pts_sorted )
  **  (PointArray.seg hull 0 k hull_cur )
  **  (PointArray.undef_seg hull k (2 * n ) )
|--
  “ (retval > 0) ”
  &&  “ (retval = (point_cross_by_value ((point_x ((Znth ((k - 2 ) - 0 ) hull_cur inhabitant)))) ((point_y ((Znth ((k - 2 ) - 0 ) hull_cur inhabitant)))) ((point_x ((Znth ((k - 1 ) - 0 ) hull_cur inhabitant)))) ((point_y ((Znth ((k - 1 ) - 0 ) hull_cur inhabitant)))) ((point_x ((Znth i pts_sorted inhabitant)))) ((point_y ((Znth i pts_sorted inhabitant)))))) ”
  &&  “ (k > lower_n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= (n - 2 )) ”
  &&  “ (2 <= lower_n) ”
  &&  “ (lower_n <= k) ”
  &&  “ (k < (2 * n )) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (((@Zlength Point) (pts_l)) = n) ”
  &&  “ (((@Zlength Point) (pts_sorted)) = n) ”
  &&  “ (points_in_bound pts_sorted ) ”
  &&  “ (point_permutation pts_l pts_sorted ) ”
  &&  “ (point_xy_sorted pts_sorted ) ”
  &&  “ (point_in_bound (Znth i pts_sorted inhabitant) ) ”
  &&  “ (andrew_upper_scan_inv pts_sorted hull_cur (i + 1 ) k lower_n ) ”
  &&  “ ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((lower_n - 1 )) (((@Zlength Point) (hull_cur))) (hull_cur)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (lower_n) (hull_cur))) ((i + 1 ))) X ) ”
  &&  ((&(((hull + (k * sizeof( "Point" ))))  # "Point" ->ₛ "x")) # Int  |->_)
  **  (PointArray.undef_seg hull (k + 1 ) (2 * n ) )
  **  ((&(((hull + (k * sizeof( "Point" ))))  # "Point" ->ₛ "y")) # Int  |->_)
  **  (PointArray.full pts n pts_sorted )
  **  (PointArray.seg hull 0 k hull_cur )
.

Definition andrew_build_from_sorted_partial_solve_wit_25 :=
forall (pts_l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pts: Z) (n: Z) (hull: Z) (pts_sorted: (@list Point)) (hull_cur: (@list Point)) (i: Z) (lower_n: Z) (k: Z)  `(Inhabited Point) (PreH1 : (k <= lower_n)) (PreH2 : (0 <= i)) (PreH3 : (i <= (n - 2 ))) (PreH4 : (2 <= lower_n)) (PreH5 : (lower_n <= k)) (PreH6 : (k < (2 * n ))) (PreH7 : (2 <= n)) (PreH8 : (n <= 50000)) (PreH9 : (((@Zlength Point) (pts_l)) = n)) (PreH10 : (((@Zlength Point) (pts_sorted)) = n)) (PreH11 : (points_in_bound pts_sorted )) (PreH12 : (point_permutation pts_l pts_sorted )) (PreH13 : (point_xy_sorted pts_sorted )) (PreH14 : (point_in_bound (Znth i pts_sorted inhabitant) )) (PreH15 : (andrew_upper_scan_inv pts_sorted hull_cur (i + 1 ) k lower_n )) (PreH16 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((lower_n - 1 )) (((@Zlength Point) (hull_cur))) (hull_cur)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (lower_n) (hull_cur))) ((i + 1 ))) X )),
  ((&(((hull + (k * sizeof( "Point" ))))  # "Point" ->ₛ "x")) # Int  |-> (point_x ((Znth i pts_sorted inhabitant))))
  **  (PointArray.undef_seg hull (k + 1 ) (2 * n ) )
  **  ((&(((hull + (k * sizeof( "Point" ))))  # "Point" ->ₛ "y")) # Int  |->_)
  **  (PointArray.full pts n pts_sorted )
  **  (PointArray.seg hull 0 k hull_cur )
|--
  “ (k <= lower_n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= (n - 2 )) ”
  &&  “ (2 <= lower_n) ”
  &&  “ (lower_n <= k) ”
  &&  “ (k < (2 * n )) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (((@Zlength Point) (pts_l)) = n) ”
  &&  “ (((@Zlength Point) (pts_sorted)) = n) ”
  &&  “ (points_in_bound pts_sorted ) ”
  &&  “ (point_permutation pts_l pts_sorted ) ”
  &&  “ (point_xy_sorted pts_sorted ) ”
  &&  “ (point_in_bound (Znth i pts_sorted inhabitant) ) ”
  &&  “ (andrew_upper_scan_inv pts_sorted hull_cur (i + 1 ) k lower_n ) ”
  &&  “ ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((lower_n - 1 )) (((@Zlength Point) (hull_cur))) (hull_cur)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (lower_n) (hull_cur))) ((i + 1 ))) X ) ”
  &&  ((&(((pts + (i * sizeof( "Point" ))))  # "Point" ->ₛ "y")) # Int  |-> (point_y ((Znth i pts_sorted inhabitant))))
  **  (PointArray.missing_i pts i 0 n pts_sorted )
  **  ((&(((pts + (i * sizeof( "Point" ))))  # "Point" ->ₛ "x")) # Int  |-> (point_x ((Znth i pts_sorted inhabitant))))
  **  ((&(((hull + (k * sizeof( "Point" ))))  # "Point" ->ₛ "x")) # Int  |-> (point_x ((Znth i pts_sorted inhabitant))))
  **  (PointArray.undef_seg hull (k + 1 ) (2 * n ) )
  **  ((&(((hull + (k * sizeof( "Point" ))))  # "Point" ->ₛ "y")) # Int  |->_)
  **  (PointArray.seg hull 0 k hull_cur )
.

Definition andrew_build_from_sorted_partial_solve_wit_26 :=
forall (pts_l: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) (pts: Z) (n: Z) (hull: Z) (pts_sorted: (@list Point)) (hull_cur: (@list Point)) (i: Z) (lower_n: Z) (k: Z) (retval: Z)  `(Inhabited Point) (PreH1 : (retval > 0)) (PreH2 : (retval = (point_cross_by_value ((point_x ((Znth ((k - 2 ) - 0 ) hull_cur inhabitant)))) ((point_y ((Znth ((k - 2 ) - 0 ) hull_cur inhabitant)))) ((point_x ((Znth ((k - 1 ) - 0 ) hull_cur inhabitant)))) ((point_y ((Znth ((k - 1 ) - 0 ) hull_cur inhabitant)))) ((point_x ((Znth i pts_sorted inhabitant)))) ((point_y ((Znth i pts_sorted inhabitant))))))) (PreH3 : (k > lower_n)) (PreH4 : (0 <= i)) (PreH5 : (i <= (n - 2 ))) (PreH6 : (2 <= lower_n)) (PreH7 : (lower_n <= k)) (PreH8 : (k < (2 * n ))) (PreH9 : (2 <= n)) (PreH10 : (n <= 50000)) (PreH11 : (((@Zlength Point) (pts_l)) = n)) (PreH12 : (((@Zlength Point) (pts_sorted)) = n)) (PreH13 : (points_in_bound pts_sorted )) (PreH14 : (point_permutation pts_l pts_sorted )) (PreH15 : (point_xy_sorted pts_sorted )) (PreH16 : (point_in_bound (Znth i pts_sorted inhabitant) )) (PreH17 : (andrew_upper_scan_inv pts_sorted hull_cur (i + 1 ) k lower_n )) (PreH18 : ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((lower_n - 1 )) (((@Zlength Point) (hull_cur))) (hull_cur)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (lower_n) (hull_cur))) ((i + 1 ))) X )),
  ((&(((hull + (k * sizeof( "Point" ))))  # "Point" ->ₛ "x")) # Int  |-> (point_x ((Znth i pts_sorted inhabitant))))
  **  (PointArray.undef_seg hull (k + 1 ) (2 * n ) )
  **  ((&(((hull + (k * sizeof( "Point" ))))  # "Point" ->ₛ "y")) # Int  |->_)
  **  (PointArray.full pts n pts_sorted )
  **  (PointArray.seg hull 0 k hull_cur )
|--
  “ (retval > 0) ”
  &&  “ (retval = (point_cross_by_value ((point_x ((Znth ((k - 2 ) - 0 ) hull_cur inhabitant)))) ((point_y ((Znth ((k - 2 ) - 0 ) hull_cur inhabitant)))) ((point_x ((Znth ((k - 1 ) - 0 ) hull_cur inhabitant)))) ((point_y ((Znth ((k - 1 ) - 0 ) hull_cur inhabitant)))) ((point_x ((Znth i pts_sorted inhabitant)))) ((point_y ((Znth i pts_sorted inhabitant)))))) ”
  &&  “ (k > lower_n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= (n - 2 )) ”
  &&  “ (2 <= lower_n) ”
  &&  “ (lower_n <= k) ”
  &&  “ (k < (2 * n )) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (((@Zlength Point) (pts_l)) = n) ”
  &&  “ (((@Zlength Point) (pts_sorted)) = n) ”
  &&  “ (points_in_bound pts_sorted ) ”
  &&  “ (point_permutation pts_l pts_sorted ) ”
  &&  “ (point_xy_sorted pts_sorted ) ”
  &&  “ (point_in_bound (Znth i pts_sorted inhabitant) ) ”
  &&  “ (andrew_upper_scan_inv pts_sorted hull_cur (i + 1 ) k lower_n ) ”
  &&  “ ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (((@sublist Point) ((lower_n - 1 )) (((@Zlength Point) (hull_cur))) (hull_cur)))))) (andrew_upper_cont (pts_sorted) (((@sublist Point) (0) (lower_n) (hull_cur))) ((i + 1 ))) X ) ”
  &&  ((&(((pts + (i * sizeof( "Point" ))))  # "Point" ->ₛ "y")) # Int  |-> (point_y ((Znth i pts_sorted inhabitant))))
  **  (PointArray.missing_i pts i 0 n pts_sorted )
  **  ((&(((pts + (i * sizeof( "Point" ))))  # "Point" ->ₛ "x")) # Int  |-> (point_x ((Znth i pts_sorted inhabitant))))
  **  ((&(((hull + (k * sizeof( "Point" ))))  # "Point" ->ₛ "x")) # Int  |-> (point_x ((Znth i pts_sorted inhabitant))))
  **  (PointArray.undef_seg hull (k + 1 ) (2 * n ) )
  **  ((&(((hull + (k * sizeof( "Point" ))))  # "Point" ->ₛ "y")) # Int  |->_)
  **  (PointArray.seg hull 0 k hull_cur )
.

(*----- Function andrew_monotone_chain -----*)

Definition andrew_monotone_chain_safety_wit_1 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (hull: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 50000)) (PreH3 : (((@Zlength Point) (pts_l)) = n)) (PreH4 : (points_in_bound pts_l )) (PreH5 : (points_not_all_same pts_l )),
  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  (PointArray.full pts n pts_l )
  **  (PointArray.undef_full hull (2 * n ) )
|--
  “ ((n - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n - 1 )) ”
.

Definition andrew_monotone_chain_safety_wit_2 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (hull: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 50000)) (PreH3 : (((@Zlength Point) (pts_l)) = n)) (PreH4 : (points_in_bound pts_l )) (PreH5 : (points_not_all_same pts_l )),
  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  (PointArray.full pts n pts_l )
  **  (PointArray.undef_full hull (2 * n ) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition andrew_monotone_chain_safety_wit_3 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (hull: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 50000)) (PreH3 : (((@Zlength Point) (pts_l)) = n)) (PreH4 : (points_in_bound pts_l )) (PreH5 : (points_not_all_same pts_l )),
  ((( &( "pts" ) )) # Ptr  |-> pts)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "hull" ) )) # Ptr  |-> hull)
  **  (PointArray.full pts n pts_l )
  **  (PointArray.undef_full hull (2 * n ) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition andrew_monotone_chain_entail_wit_1 :=
(
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (hull: Z) (pts_out: (@list Point))  (PreH1 : (((@Zlength Point) (pts_out)) = n)) (PreH2 : (points_in_bound pts_out )) (PreH3 : (point_permutation pts_l pts_out )) (PreH4 : (point_same_outside_range pts_l pts_out 0 (n - 1 ) )) (PreH5 : (point_xy_sorted_range pts_out 0 (n - 1 ) )) (PreH6 : (2 <= n)) (PreH7 : (n <= 50000)) (PreH8 : (((@Zlength Point) (pts_l)) = n)) (PreH9 : (points_in_bound pts_l )) (PreH10 : (points_not_all_same pts_l )),
  (PointArray.full pts n pts_out )
  **  (PointArray.undef_full hull (2 * n ) )
|--
  EX (pts_sorted: (@list Point)) ,
  “ (2 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (((@Zlength Point) (pts_l)) = n) ”
  &&  “ (((@Zlength Point) (pts_sorted)) = n) ”
  &&  “ (points_in_bound pts_sorted ) ”
  &&  “ (points_not_all_same pts_sorted ) ”
  &&  “ (point_permutation pts_l pts_sorted ) ”
  &&  “ (point_xy_sorted pts_sorted ) ”
  &&  (PointArray.full pts n pts_sorted )
  **  (PointArray.undef_full hull (2 * n ) )
) \/
(
forall (pts_l: (@list Point)) (n: Z) (pts_out: (@list Point))  (PreH1 : (((@Zlength Point) (pts_out)) = n)) (PreH2 : (points_in_bound pts_out )) (PreH3 : (point_permutation pts_l pts_out )) (PreH4 : (point_same_outside_range pts_l pts_out 0 (n - 1 ) )) (PreH5 : (point_xy_sorted_range pts_out 0 (n - 1 ) )) (PreH6 : (2 <= n)) (PreH7 : (n <= 50000)) (PreH8 : (((@Zlength Point) (pts_l)) = n)) (PreH9 : (points_in_bound pts_l )) (PreH10 : (points_not_all_same pts_l )),
  TT && emp 
|--
  “ (point_xy_sorted pts_out ) ”
  &&  “ (points_not_all_same pts_out ) ”
  &&  emp
).

Definition andrew_monotone_chain_entail_wit_1_split_goal_1 :=
forall (pts_l: (@list Point)) (n: Z) (pts_out: (@list Point))  (PreH1 : (((@Zlength Point) (pts_out)) = n)) (PreH2 : (points_in_bound pts_out )) (PreH3 : (point_permutation pts_l pts_out )) (PreH4 : (point_same_outside_range pts_l pts_out 0 (n - 1 ) )) (PreH5 : (point_xy_sorted_range pts_out 0 (n - 1 ) )) (PreH6 : (2 <= n)) (PreH7 : (n <= 50000)) (PreH8 : (((@Zlength Point) (pts_l)) = n)) (PreH9 : (points_in_bound pts_l )) (PreH10 : (points_not_all_same pts_l )),
  (point_xy_sorted pts_out )
.

Definition andrew_monotone_chain_entail_wit_1_split_goal_2 :=
forall (pts_l: (@list Point)) (n: Z) (pts_out: (@list Point))  (PreH1 : (((@Zlength Point) (pts_out)) = n)) (PreH2 : (points_in_bound pts_out )) (PreH3 : (point_permutation pts_l pts_out )) (PreH4 : (point_same_outside_range pts_l pts_out 0 (n - 1 ) )) (PreH5 : (point_xy_sorted_range pts_out 0 (n - 1 ) )) (PreH6 : (2 <= n)) (PreH7 : (n <= 50000)) (PreH8 : (((@Zlength Point) (pts_l)) = n)) (PreH9 : (points_in_bound pts_l )) (PreH10 : (points_not_all_same pts_l )),
  (points_not_all_same pts_out )
.

Definition andrew_monotone_chain_return_wit_1 :=
(
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (hull: Z) (pts_sorted: (@list Point)) (retval: Z) (pts_out: (@list Point)) (hull_out: (@list Point))  (PreH1 : (((@Zlength Point) (pts_out)) = n)) (PreH2 : (2 <= retval)) (PreH3 : (retval <= (2 * n ))) (PreH4 : (((@Zlength Point) (hull_out)) = retval)) (PreH5 : (points_in_bound pts_out )) (PreH6 : (point_permutation pts_sorted pts_out )) (PreH7 : (point_xy_sorted pts_out )) (PreH8 : (is_convex_hull pts_sorted hull_out )) (PreH9 : (2 <= n)) (PreH10 : (n <= 50000)) (PreH11 : (((@Zlength Point) (pts_l)) = n)) (PreH12 : (((@Zlength Point) (pts_sorted)) = n)) (PreH13 : (points_in_bound pts_sorted )) (PreH14 : (points_not_all_same pts_sorted )) (PreH15 : (point_permutation pts_l pts_sorted )) (PreH16 : (point_xy_sorted pts_sorted )),
  (PointArray.full pts n pts_out )
  **  (PointArray.seg hull 0 retval hull_out )
  **  (PointArray.undef_seg hull retval (2 * n ) )
|--
  EX (pts_out_2: (@list Point))  (hull_out_2: (@list Point)) ,
  “ (((@Zlength Point) (pts_out_2)) = n) ”
  &&  “ (2 <= retval) ”
  &&  “ (retval <= (2 * n )) ”
  &&  “ (((@Zlength Point) (hull_out_2)) = retval) ”
  &&  “ (points_in_bound pts_out_2 ) ”
  &&  “ (point_permutation pts_l pts_out_2 ) ”
  &&  “ (point_xy_sorted pts_out_2 ) ”
  &&  “ (is_convex_hull pts_l hull_out_2 ) ”
  &&  (PointArray.full pts n pts_out_2 )
  **  (PointArray.seg hull 0 retval hull_out_2 )
  **  (PointArray.undef_seg hull retval (2 * n ) )
) \/
(
forall (pts_l: (@list Point)) (n: Z) (pts_sorted: (@list Point)) (retval: Z) (pts_out: (@list Point)) (hull_out: (@list Point))  (PreH1 : (((@Zlength Point) (pts_out)) = n)) (PreH2 : (2 <= retval)) (PreH3 : (retval <= (2 * n ))) (PreH4 : (((@Zlength Point) (hull_out)) = retval)) (PreH5 : (points_in_bound pts_out )) (PreH6 : (point_permutation pts_sorted pts_out )) (PreH7 : (point_xy_sorted pts_out )) (PreH8 : (is_convex_hull pts_sorted hull_out )) (PreH9 : (2 <= n)) (PreH10 : (n <= 50000)) (PreH11 : (((@Zlength Point) (pts_l)) = n)) (PreH12 : (((@Zlength Point) (pts_sorted)) = n)) (PreH13 : (points_in_bound pts_sorted )) (PreH14 : (points_not_all_same pts_sorted )) (PreH15 : (point_permutation pts_l pts_sorted )) (PreH16 : (point_xy_sorted pts_sorted )),
  TT && emp 
|--
  “ (is_convex_hull pts_l hull_out ) ”
  &&  “ (point_permutation pts_l pts_out ) ”
  &&  emp
).

Definition andrew_monotone_chain_return_wit_1_split_goal_1 :=
forall (pts_l: (@list Point)) (n: Z) (pts_sorted: (@list Point)) (retval: Z) (pts_out: (@list Point)) (hull_out: (@list Point))  (PreH1 : (((@Zlength Point) (pts_out)) = n)) (PreH2 : (2 <= retval)) (PreH3 : (retval <= (2 * n ))) (PreH4 : (((@Zlength Point) (hull_out)) = retval)) (PreH5 : (points_in_bound pts_out )) (PreH6 : (point_permutation pts_sorted pts_out )) (PreH7 : (point_xy_sorted pts_out )) (PreH8 : (is_convex_hull pts_sorted hull_out )) (PreH9 : (2 <= n)) (PreH10 : (n <= 50000)) (PreH11 : (((@Zlength Point) (pts_l)) = n)) (PreH12 : (((@Zlength Point) (pts_sorted)) = n)) (PreH13 : (points_in_bound pts_sorted )) (PreH14 : (points_not_all_same pts_sorted )) (PreH15 : (point_permutation pts_l pts_sorted )) (PreH16 : (point_xy_sorted pts_sorted )),
  (is_convex_hull pts_l hull_out )
.

Definition andrew_monotone_chain_return_wit_1_split_goal_2 :=
forall (pts_l: (@list Point)) (n: Z) (pts_sorted: (@list Point)) (retval: Z) (pts_out: (@list Point)) (hull_out: (@list Point))  (PreH1 : (((@Zlength Point) (pts_out)) = n)) (PreH2 : (2 <= retval)) (PreH3 : (retval <= (2 * n ))) (PreH4 : (((@Zlength Point) (hull_out)) = retval)) (PreH5 : (points_in_bound pts_out )) (PreH6 : (point_permutation pts_sorted pts_out )) (PreH7 : (point_xy_sorted pts_out )) (PreH8 : (is_convex_hull pts_sorted hull_out )) (PreH9 : (2 <= n)) (PreH10 : (n <= 50000)) (PreH11 : (((@Zlength Point) (pts_l)) = n)) (PreH12 : (((@Zlength Point) (pts_sorted)) = n)) (PreH13 : (points_in_bound pts_sorted )) (PreH14 : (points_not_all_same pts_sorted )) (PreH15 : (point_permutation pts_l pts_sorted )) (PreH16 : (point_xy_sorted pts_sorted )),
  (point_permutation pts_l pts_out )
.

Definition andrew_monotone_chain_partial_solve_wit_1 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (hull: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 50000)) (PreH3 : (((@Zlength Point) (pts_l)) = n)) (PreH4 : (points_in_bound pts_l )) (PreH5 : (points_not_all_same pts_l )),
  (PointArray.full pts n pts_l )
  **  (PointArray.undef_full hull (2 * n ) )
|--
  “ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= 0) ”
  &&  “ ((-1) <= (n - 1 )) ”
  &&  “ ((n - 1 ) < n) ”
  &&  “ (((@Zlength Point) (pts_l)) = n) ”
  &&  “ (points_in_bound pts_l ) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (((@Zlength Point) (pts_l)) = n) ”
  &&  “ (points_in_bound pts_l ) ”
  &&  “ (points_not_all_same pts_l ) ”
  &&  (PointArray.full pts n pts_l )
  **  (PointArray.undef_full hull (2 * n ) )
.

Definition andrew_monotone_chain_partial_solve_wit_2 :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (hull: Z) (pts_sorted: (@list Point))  (PreH1 : (2 <= n)) (PreH2 : (n <= 50000)) (PreH3 : (((@Zlength Point) (pts_l)) = n)) (PreH4 : (((@Zlength Point) (pts_sorted)) = n)) (PreH5 : (points_in_bound pts_sorted )) (PreH6 : (points_not_all_same pts_sorted )) (PreH7 : (point_permutation pts_l pts_sorted )) (PreH8 : (point_xy_sorted pts_sorted )),
  (PointArray.full pts n pts_sorted )
  **  (PointArray.undef_full hull (2 * n ) )
|--
  “ (2 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (((@Zlength Point) (pts_sorted)) = n) ”
  &&  “ (points_in_bound pts_sorted ) ”
  &&  “ (points_not_all_same pts_sorted ) ”
  &&  “ (point_xy_sorted pts_sorted ) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (((@Zlength Point) (pts_l)) = n) ”
  &&  “ (((@Zlength Point) (pts_sorted)) = n) ”
  &&  “ (points_in_bound pts_sorted ) ”
  &&  “ (points_not_all_same pts_sorted ) ”
  &&  “ (point_permutation pts_l pts_sorted ) ”
  &&  “ (point_xy_sorted pts_sorted ) ”
  &&  (PointArray.full pts n pts_sorted )
  **  (PointArray.undef_full hull (2 * n ) )
.

(* Shallow FunAssertion specs for andrew_build_from_sorted. *)
Definition andrew_build_from_sorted_sig : FuncSig := ([ * struct "Point"; i32;  * struct "Point"], i32)%ctype.

Definition andrew_build_from_sorted_low_level_spec : naive_C_Rules.Spec andrew_build_from_sorted_sig :=
  fun F =>
ALL (pts_l: (@list Point)),
ALL (X: (unit -> ((@list Point) -> Prop))),
HoareFun ([ * struct "Point"; i32;  * struct "Point"], i32)%ctype
  (fun '((_ as pts), ((_ as n), (_ as hull))) =>
  (“ (2 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (((@Zlength Point) (pts_l)) = n) ”
  &&  “ (points_in_bound pts_l ) ”
  &&  “ (points_not_all_same pts_l ) ”
  &&  “ (point_xy_sorted pts_l ) ”
  &&  “ ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (empty_point_stack)) (andrew_monotone_chain_m (pts_l)) X ) ”
  &&  (PointArray.full pts n pts_l )
  **  (PointArray.undef_full hull (2 * n ) )))
  (fun '((_ as pts), ((_ as n), (_ as hull))) retval =>
  (EX (pts_out: (@list Point))  (hull_out: (@list Point)) ,
  “ (((@Zlength Point) (pts_out)) = n) ”
  &&  “ (2 <= retval) ”
  &&  “ (retval <= (2 * n )) ”
  &&  “ (((@Zlength Point) (hull_out)) = retval) ”
  &&  “ (points_in_bound pts_out ) ”
  &&  “ (point_permutation pts_l pts_out ) ”
  &&  “ (point_xy_sorted pts_out ) ”
  &&  “ ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (hull_out)))) ((@Monad.ret ( StateRelMonad.M  (@list Point)) _ unit) (tt)) X ) ”
  &&  (PointArray.full pts n pts_out )
  **  (PointArray.seg hull 0 retval hull_out )
  **  (PointArray.undef_seg hull retval (2 * n ) )))
  F.

Definition andrew_build_from_sorted_high_level_spec : naive_C_Rules.Spec andrew_build_from_sorted_sig :=
  fun F =>
ALL (pts_l: (@list Point)),
HoareFun ([ * struct "Point"; i32;  * struct "Point"], i32)%ctype
  (fun '((_ as pts), ((_ as n), (_ as hull))) =>
  (“ (2 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (((@Zlength Point) (pts_l)) = n) ”
  &&  “ (points_in_bound pts_l ) ”
  &&  “ (points_not_all_same pts_l ) ”
  &&  “ (point_xy_sorted pts_l ) ”
  &&  (PointArray.full pts n pts_l )
  **  (PointArray.undef_full hull (2 * n ) )))
  (fun '((_ as pts), ((_ as n), (_ as hull))) retval =>
  (EX (pts_out: (@list Point))  (hull_out: (@list Point)) ,
  “ (((@Zlength Point) (pts_out)) = n) ”
  &&  “ (2 <= retval) ”
  &&  “ (retval <= (2 * n )) ”
  &&  “ (((@Zlength Point) (hull_out)) = retval) ”
  &&  “ (points_in_bound pts_out ) ”
  &&  “ (point_permutation pts_l pts_out ) ”
  &&  “ (point_xy_sorted pts_out ) ”
  &&  “ (is_convex_hull pts_l hull_out ) ”
  &&  (PointArray.full pts n pts_out )
  **  (PointArray.seg hull 0 retval hull_out )
  **  (PointArray.undef_seg hull retval (2 * n ) )))
  F.

Definition andrew_build_from_sorted_low_level_spec_entail_high_level_spec :=
forall (pts_l: (@list Point)) (pts: Z) (n: Z) (hull: Z) ,
  (“ (2 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (((@Zlength Point) (pts_l)) = n) ”
  &&  “ (points_in_bound pts_l ) ”
  &&  “ (points_not_all_same pts_l ) ”
  &&  “ (point_xy_sorted pts_l ) ”
  &&  (PointArray.full pts n pts_l )
  **  (PointArray.undef_full hull (2 * n ) ))
|--
EX (pts_l_2: (@list Point)) (X: (unit -> ((@list Point) -> Prop))) ,
  (“ (2 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (((@Zlength Point) (pts_l_2)) = n) ”
  &&  “ (points_in_bound pts_l_2 ) ”
  &&  “ (points_not_all_same pts_l_2 ) ”
  &&  “ (point_xy_sorted pts_l_2 ) ”
  &&  “ ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (empty_point_stack)) (andrew_monotone_chain_m (pts_l_2)) X ) ”
  &&  (PointArray.full pts n pts_l_2 )
  **  (PointArray.undef_full hull (2 * n ) ))
  **
  (ALL (retval: Z),
  (EX (pts_out_2: (@list Point))  (hull_out_2: (@list Point)) ,
  “ (((@Zlength Point) (pts_out_2)) = n) ”
  &&  “ (2 <= retval) ”
  &&  “ (retval <= (2 * n )) ”
  &&  “ (((@Zlength Point) (hull_out_2)) = retval) ”
  &&  “ (points_in_bound pts_out_2 ) ”
  &&  “ (point_permutation pts_l_2 pts_out_2 ) ”
  &&  “ (point_xy_sorted pts_out_2 ) ”
  &&  “ ((@safeExec (@list Point) unit) ((@equiv (@list Point) _) (((@rev Point) (hull_out_2)))) ((@Monad.ret ( StateRelMonad.M  (@list Point)) _ unit) (tt)) X ) ”
  &&  (PointArray.full pts n pts_out_2 )
  **  (PointArray.seg hull 0 retval hull_out_2 )
  **  (PointArray.undef_seg hull retval (2 * n ) ))
  -*
  (EX (pts_out: (@list Point))  (hull_out: (@list Point)) ,
  “ (((@Zlength Point) (pts_out)) = n) ”
  &&  “ (2 <= retval) ”
  &&  “ (retval <= (2 * n )) ”
  &&  “ (((@Zlength Point) (hull_out)) = retval) ”
  &&  “ (points_in_bound pts_out ) ”
  &&  “ (point_permutation pts_l pts_out ) ”
  &&  “ (point_xy_sorted pts_out ) ”
  &&  “ (is_convex_hull pts_l hull_out ) ”
  &&  (PointArray.full pts n pts_out )
  **  (PointArray.seg hull 0 retval hull_out )
  **  (PointArray.undef_seg hull retval (2 * n ) )))
.

Module Type VC_Correct.

Include point_array_Strategy_Correct.
Include safeexec_Strategy_Correct.

Axiom proof_of_cmp_xy_safety_wit_1 : cmp_xy_safety_wit_1.
Axiom proof_of_cmp_xy_safety_wit_2 : cmp_xy_safety_wit_2.
Axiom proof_of_cmp_xy_safety_wit_3 : cmp_xy_safety_wit_3.
Axiom proof_of_cmp_xy_safety_wit_4 : cmp_xy_safety_wit_4.
Axiom proof_of_cmp_xy_safety_wit_5 : cmp_xy_safety_wit_5.
Axiom proof_of_cmp_xy_safety_wit_6 : cmp_xy_safety_wit_6.
Axiom proof_of_cmp_xy_safety_wit_7 : cmp_xy_safety_wit_7.
Axiom proof_of_cmp_xy_entail_wit_1 : cmp_xy_entail_wit_1.
Axiom proof_of_cmp_xy_return_wit_1 : cmp_xy_return_wit_1.
Axiom proof_of_cmp_xy_return_wit_2 : cmp_xy_return_wit_2.
Axiom proof_of_cmp_xy_return_wit_3 : cmp_xy_return_wit_3.
Axiom proof_of_cmp_xy_return_wit_4 : cmp_xy_return_wit_4.
Axiom proof_of_cmp_xy_return_wit_5 : cmp_xy_return_wit_5.
Axiom proof_of_cross_prod_safety_wit_1 : cross_prod_safety_wit_1.
Axiom proof_of_cross_prod_safety_wit_2 : cross_prod_safety_wit_2.
Axiom proof_of_cross_prod_safety_wit_3 : cross_prod_safety_wit_3.
Axiom proof_of_cross_prod_safety_wit_4 : cross_prod_safety_wit_4.
Axiom proof_of_cross_prod_safety_wit_5 : cross_prod_safety_wit_5.
Axiom proof_of_cross_prod_safety_wit_6 : cross_prod_safety_wit_6.
Axiom proof_of_cross_prod_safety_wit_7 : cross_prod_safety_wit_7.
Axiom proof_of_cross_prod_entail_wit_1 : cross_prod_entail_wit_1.
Axiom proof_of_cross_prod_return_wit_1 : cross_prod_return_wit_1.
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
Axiom proof_of_quicksort_xy_points_partial_solve_wit_2 : quicksort_xy_points_partial_solve_wit_2.
Axiom proof_of_quicksort_xy_points_partial_solve_wit_3 : quicksort_xy_points_partial_solve_wit_3.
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
Axiom proof_of_andrew_build_from_sorted_entail_wit_9 : andrew_build_from_sorted_entail_wit_9.
Axiom proof_of_andrew_build_from_sorted_return_wit_1 : andrew_build_from_sorted_return_wit_1.
Axiom proof_of_andrew_build_from_sorted_partial_solve_wit_1 : andrew_build_from_sorted_partial_solve_wit_1.
Axiom proof_of_andrew_build_from_sorted_partial_solve_wit_2 : andrew_build_from_sorted_partial_solve_wit_2.
Axiom proof_of_andrew_build_from_sorted_partial_solve_wit_3 : andrew_build_from_sorted_partial_solve_wit_3.
Axiom proof_of_andrew_build_from_sorted_partial_solve_wit_4 : andrew_build_from_sorted_partial_solve_wit_4.
Axiom proof_of_andrew_build_from_sorted_partial_solve_wit_5 : andrew_build_from_sorted_partial_solve_wit_5.
Axiom proof_of_andrew_build_from_sorted_partial_solve_wit_6 : andrew_build_from_sorted_partial_solve_wit_6.
Axiom proof_of_andrew_build_from_sorted_partial_solve_wit_7_pure : andrew_build_from_sorted_partial_solve_wit_7_pure.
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
Axiom proof_of_andrew_build_from_sorted_partial_solve_wit_20_pure : andrew_build_from_sorted_partial_solve_wit_20_pure.
Axiom proof_of_andrew_build_from_sorted_partial_solve_wit_20 : andrew_build_from_sorted_partial_solve_wit_20.
Axiom proof_of_andrew_build_from_sorted_partial_solve_wit_21 : andrew_build_from_sorted_partial_solve_wit_21.
Axiom proof_of_andrew_build_from_sorted_partial_solve_wit_22 : andrew_build_from_sorted_partial_solve_wit_22.
Axiom proof_of_andrew_build_from_sorted_partial_solve_wit_23 : andrew_build_from_sorted_partial_solve_wit_23.
Axiom proof_of_andrew_build_from_sorted_partial_solve_wit_24 : andrew_build_from_sorted_partial_solve_wit_24.
Axiom proof_of_andrew_build_from_sorted_partial_solve_wit_25 : andrew_build_from_sorted_partial_solve_wit_25.
Axiom proof_of_andrew_build_from_sorted_partial_solve_wit_26 : andrew_build_from_sorted_partial_solve_wit_26.
Axiom proof_of_andrew_monotone_chain_safety_wit_1 : andrew_monotone_chain_safety_wit_1.
Axiom proof_of_andrew_monotone_chain_safety_wit_2 : andrew_monotone_chain_safety_wit_2.
Axiom proof_of_andrew_monotone_chain_safety_wit_3 : andrew_monotone_chain_safety_wit_3.
Axiom proof_of_andrew_monotone_chain_entail_wit_1 : andrew_monotone_chain_entail_wit_1.
Axiom proof_of_andrew_monotone_chain_return_wit_1 : andrew_monotone_chain_return_wit_1.
Axiom proof_of_andrew_monotone_chain_partial_solve_wit_1 : andrew_monotone_chain_partial_solve_wit_1.
Axiom proof_of_andrew_monotone_chain_partial_solve_wit_2 : andrew_monotone_chain_partial_solve_wit_2.
Axiom proof_of_andrew_build_from_sorted_low_level_spec_entail_high_level_spec : andrew_build_from_sorted_low_level_spec_entail_high_level_spec.

End VC_Correct.
