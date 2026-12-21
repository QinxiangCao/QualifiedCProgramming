From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Algorithms.sort_point Require Export sort_point_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_lib.
Module Export ProgramPredicates := sort_point_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module sort.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutPoint : @RecordLayoutPoint CEnv sort_point_c_program.ProgramArch.pointer_model}.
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
  &&  ((&(((RE_const (( &( "gp" ) )) (FET_struct "Point"))) ->ₛ "x")) # Int  |-> gx)
  **  ((&(((RE_const (( &( "gp" ) )) (FET_struct "Point"))) ->ₛ "y")) # Int  |-> gy)
  **  (IntArray.full pts (2 * n ) flat )))
  (fun '((_ as pts), (_ as n)) (_ : unit) =>
  (EX (flat_out: (@list Z))  (pts_out: (@list point)) ,
  “ (FlatPoints flat_out pts_out ) ”
  &&  “ (PointPermutation pts_l pts_out ) ”
  &&  “ (PolarSorted (mk_point (gx) (gy)) pts_out ) ”
  &&  ((&(((RE_const (( &( "gp" ) )) (FET_struct "Point"))) ->ₛ "x")) # Int  |-> gx)
  **  ((&(((RE_const (( &( "gp" ) )) (FET_struct "Point"))) ->ₛ "y")) # Int  |-> gy)
  **  (IntArray.full pts (2 * n ) flat_out )))
  F.
End WithCEnv.
End sort.
Module quicksort_points_range.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutPoint : @RecordLayoutPoint CEnv sort_point_c_program.ProgramArch.pointer_model}.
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
End WithCEnv.
End quicksort_points_range.
Module partition_points.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutPoint : @RecordLayoutPoint CEnv sort_point_c_program.ProgramArch.pointer_model}.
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
End WithCEnv.
End partition_points.
Module swap_points.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutPoint : @RecordLayoutPoint CEnv sort_point_c_program.ProgramArch.pointer_model}.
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
End WithCEnv.
End swap_points.
Module cmp_polar_values.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutPoint : @RecordLayoutPoint CEnv sort_point_c_program.ProgramArch.pointer_model}.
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
End WithCEnv.
End cmp_polar_values.
End Specs.

Module FnPtrSpec.
Module sort.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutPoint : @RecordLayoutPoint CEnv sort_point_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "sort" ) ) Specs.sort.default.
End WithCEnv.
End sort.
Module quicksort_points_range.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutPoint : @RecordLayoutPoint CEnv sort_point_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "quicksort_points_range" ) ) Specs.quicksort_points_range.default.
End WithCEnv.
End quicksort_points_range.
Module partition_points.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutPoint : @RecordLayoutPoint CEnv sort_point_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "partition_points" ) ) Specs.partition_points.default.
End WithCEnv.
End partition_points.
Module swap_points.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutPoint : @RecordLayoutPoint CEnv sort_point_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "swap_points" ) ) Specs.swap_points.default.
End WithCEnv.
End swap_points.
Module cmp_polar_values.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutPoint : @RecordLayoutPoint CEnv sort_point_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "cmp_polar_values" ) ) Specs.cmp_polar_values.default.
End WithCEnv.
End cmp_polar_values.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutPoint : @RecordLayoutPoint CEnv sort_point_c_program.ProgramArch.pointer_model}.
End NamedFunctionSpecs.
