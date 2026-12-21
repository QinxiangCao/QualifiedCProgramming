From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Algorithms.convex_hull_float Require Export convex_hull_float_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_lib.
Module Export ProgramPredicates := convex_hull_float_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module convex_hull_float.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutPointF : @RecordLayoutPointF CEnv convex_hull_float_c_program.ProgramArch.pointer_model}.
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
End WithCEnv.
End convex_hull_float.
Module andrew_build_from_sorted.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutPointF : @RecordLayoutPointF CEnv convex_hull_float_c_program.ProgramArch.pointer_model}.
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
End WithCEnv.
End andrew_build_from_sorted.
Module quicksort_xy_points.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutPointF : @RecordLayoutPointF CEnv convex_hull_float_c_program.ProgramArch.pointer_model}.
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
End WithCEnv.
End quicksort_xy_points.
Module partition_xy_points.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutPointF : @RecordLayoutPointF CEnv convex_hull_float_c_program.ProgramArch.pointer_model}.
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
End WithCEnv.
End partition_xy_points.
Module swap_points.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutPointF : @RecordLayoutPointF CEnv convex_hull_float_c_program.ProgramArch.pointer_model}.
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
End WithCEnv.
End swap_points.
Module point_cross.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutPointF : @RecordLayoutPointF CEnv convex_hull_float_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([(CT_basic CT_float); (CT_basic CT_float); (CT_basic CT_float); (CT_basic CT_float); (CT_basic CT_float); (CT_basic CT_float)], (CT_basic CT_float))%ctype :=
  fun F =>
HoareFun ([(CT_basic CT_float); (CT_basic CT_float); (CT_basic CT_float); (CT_basic CT_float); (CT_basic CT_float); (CT_basic CT_float)], (CT_basic CT_float))%ctype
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
End WithCEnv.
End point_cross.
Module point_cmp_xy.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutPointF : @RecordLayoutPointF CEnv convex_hull_float_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([(CT_basic CT_float); (CT_basic CT_float); (CT_basic CT_float); (CT_basic CT_float)], i32)%ctype :=
  fun F =>
HoareFun ([(CT_basic CT_float); (CT_basic CT_float); (CT_basic CT_float); (CT_basic CT_float)], i32)%ctype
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
End WithCEnv.
End point_cmp_xy.
End Specs.

Module FnPtrSpec.
Module convex_hull_float.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutPointF : @RecordLayoutPointF CEnv convex_hull_float_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "convex_hull_float" ) ) Specs.convex_hull_float.default.
End WithCEnv.
End convex_hull_float.
Module andrew_build_from_sorted.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutPointF : @RecordLayoutPointF CEnv convex_hull_float_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "andrew_build_from_sorted" ) ) Specs.andrew_build_from_sorted.default.
End WithCEnv.
End andrew_build_from_sorted.
Module quicksort_xy_points.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutPointF : @RecordLayoutPointF CEnv convex_hull_float_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "quicksort_xy_points" ) ) Specs.quicksort_xy_points.default.
End WithCEnv.
End quicksort_xy_points.
Module partition_xy_points.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutPointF : @RecordLayoutPointF CEnv convex_hull_float_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "partition_xy_points" ) ) Specs.partition_xy_points.default.
End WithCEnv.
End partition_xy_points.
Module swap_points.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutPointF : @RecordLayoutPointF CEnv convex_hull_float_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "swap_points" ) ) Specs.swap_points.default.
End WithCEnv.
End swap_points.
Module point_cross.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutPointF : @RecordLayoutPointF CEnv convex_hull_float_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "point_cross" ) ) Specs.point_cross.default.
End WithCEnv.
End point_cross.
Module point_cmp_xy.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutPointF : @RecordLayoutPointF CEnv convex_hull_float_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "point_cmp_xy" ) ) Specs.point_cmp_xy.default.
End WithCEnv.
End point_cmp_xy.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutPointF : @RecordLayoutPointF CEnv convex_hull_float_c_program.ProgramArch.pointer_model}.
End NamedFunctionSpecs.
