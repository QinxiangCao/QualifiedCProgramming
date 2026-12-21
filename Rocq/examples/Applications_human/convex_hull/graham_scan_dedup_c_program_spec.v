From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.Applications_human.convex_hull Require Export graham_scan_dedup_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.convex_hull.convex_hull_lib.
Require Import SimpleC.EE.QCP_demos_LLM.sll_merge_rel_lib.
Local Open Scope monad.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap relations.
From FP Require Import PartialOrder_Setoid BourbakiWitt.
Module Export ProgramPredicates := graham_scan_dedup_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module graham_scan_dedup.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutPoint : @RecordLayoutPoint CEnv graham_scan_dedup_c_program.ProgramArch.pointer_model}.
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
End WithCEnv.
End graham_scan_dedup.
Module dedup_points_and_find_leftmost.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutPoint : @RecordLayoutPoint CEnv graham_scan_dedup_c_program.ProgramArch.pointer_model}.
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
End WithCEnv.
End dedup_points_and_find_leftmost.
Module quicksort_polar_points.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutPoint : @RecordLayoutPoint CEnv graham_scan_dedup_c_program.ProgramArch.pointer_model}.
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
End WithCEnv.
End quicksort_polar_points.
Module partition_polar_points.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutPoint : @RecordLayoutPoint CEnv graham_scan_dedup_c_program.ProgramArch.pointer_model}.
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
End WithCEnv.
End partition_polar_points.
Module swap_points.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutPoint : @RecordLayoutPoint CEnv graham_scan_dedup_c_program.ProgramArch.pointer_model}.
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
End WithCEnv.
End swap_points.
Module build_hull_from_sorted_tail_dedup.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutPoint : @RecordLayoutPoint CEnv graham_scan_dedup_c_program.ProgramArch.pointer_model}.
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
End WithCEnv.
End build_hull_from_sorted_tail_dedup.
Module cmp_polar.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutPoint : @RecordLayoutPoint CEnv graham_scan_dedup_c_program.ProgramArch.pointer_model}.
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
End WithCEnv.
End cmp_polar.
Module dot_prod.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutPoint : @RecordLayoutPoint CEnv graham_scan_dedup_c_program.ProgramArch.pointer_model}.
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
End WithCEnv.
End dot_prod.
Module cross_prod.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutPoint : @RecordLayoutPoint CEnv graham_scan_dedup_c_program.ProgramArch.pointer_model}.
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
End WithCEnv.
End cross_prod.
Module leftdown_dedup.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutPoint : @RecordLayoutPoint CEnv graham_scan_dedup_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([i32; i32; i32; i32], i32)%ctype :=
  fun F =>
HoareFun ([i32; i32; i32; i32], i32)%ctype
  (fun '((_ as a_x), ((_ as a_y), ((_ as b_x), (_ as b_y)))) =>
  (TT && emp ))
  (fun '((_ as a_x), ((_ as a_y), ((_ as b_x), (_ as b_y)))) retval =>
  (“ (retval = (point_cmp_leftdown ((point_mk (a_x) (a_y))) ((point_mk (b_x) (b_y))))) ”
  &&  emp))
  F.
End WithCEnv.
End leftdown_dedup.
End Specs.

Module FnPtrSpec.
Module graham_scan_dedup.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutPoint : @RecordLayoutPoint CEnv graham_scan_dedup_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "graham_scan_dedup" ) ) Specs.graham_scan_dedup.default.
End WithCEnv.
End graham_scan_dedup.
Module dedup_points_and_find_leftmost.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutPoint : @RecordLayoutPoint CEnv graham_scan_dedup_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "dedup_points_and_find_leftmost" ) ) Specs.dedup_points_and_find_leftmost.default.
End WithCEnv.
End dedup_points_and_find_leftmost.
Module quicksort_polar_points.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutPoint : @RecordLayoutPoint CEnv graham_scan_dedup_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "quicksort_polar_points" ) ) Specs.quicksort_polar_points.default.
End WithCEnv.
End quicksort_polar_points.
Module partition_polar_points.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutPoint : @RecordLayoutPoint CEnv graham_scan_dedup_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "partition_polar_points" ) ) Specs.partition_polar_points.default.
End WithCEnv.
End partition_polar_points.
Module swap_points.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutPoint : @RecordLayoutPoint CEnv graham_scan_dedup_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "swap_points" ) ) Specs.swap_points.default.
End WithCEnv.
End swap_points.
Module build_hull_from_sorted_tail_dedup.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutPoint : @RecordLayoutPoint CEnv graham_scan_dedup_c_program.ProgramArch.pointer_model}.
Definition low_level_spec : Assertion :=
  func_ptr_spec ( &( "build_hull_from_sorted_tail_dedup" ) ) Specs.build_hull_from_sorted_tail_dedup.low_level_spec.
Definition high_level_spec : Assertion :=
  func_ptr_spec ( &( "build_hull_from_sorted_tail_dedup" ) ) Specs.build_hull_from_sorted_tail_dedup.high_level_spec.
End WithCEnv.
End build_hull_from_sorted_tail_dedup.
Module cmp_polar.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutPoint : @RecordLayoutPoint CEnv graham_scan_dedup_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "cmp_polar" ) ) Specs.cmp_polar.default.
End WithCEnv.
End cmp_polar.
Module dot_prod.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutPoint : @RecordLayoutPoint CEnv graham_scan_dedup_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "dot_prod" ) ) Specs.dot_prod.default.
End WithCEnv.
End dot_prod.
Module cross_prod.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutPoint : @RecordLayoutPoint CEnv graham_scan_dedup_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "cross_prod" ) ) Specs.cross_prod.default.
End WithCEnv.
End cross_prod.
Module leftdown_dedup.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutPoint : @RecordLayoutPoint CEnv graham_scan_dedup_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "leftdown_dedup" ) ) Specs.leftdown_dedup.default.
End WithCEnv.
End leftdown_dedup.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutPoint : @RecordLayoutPoint CEnv graham_scan_dedup_c_program.ProgramArch.pointer_model}.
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

End NamedFunctionSpecs.
