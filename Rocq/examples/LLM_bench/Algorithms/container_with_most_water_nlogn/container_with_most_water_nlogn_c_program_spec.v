From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Algorithms.container_with_most_water_nlogn Require Export container_with_most_water_nlogn_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Algorithms.container_with_most_water_nlogn.container_with_most_water_nlogn_lib.
Module Export ProgramPredicates := container_with_most_water_nlogn_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module maxAreaNLogN.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32; i32], i32)%ctype :=
  fun F =>
ALL (l: (@list Z)),
HoareFun ([ * i32; i32], i32)%ctype
  (fun '((_ as height), (_ as heightSize)) =>
  (“ (2 <= heightSize) ”
  &&  “ (heightSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = heightSize) ”
  &&  “ ((@Forall Z) (Z.le (0)) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  (IntArray.full height heightSize l )))
  (fun '((_ as height), (_ as heightSize)) retval =>
  (“ (MaximumContainerArea l retval ) ”
  &&  (IntArray.full height heightSize l )))
  F.
End WithCEnv.
End maxAreaNLogN.
Module sortHeightIndexRangeNLogN.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32;  * i32;  * i32;  * i32; i32; i32; i32], void)%ctype :=
  fun F =>
ALL (work0_h: (@list Z)),
ALL (work0_i: (@list Z)),
ALL (buffer0_h: (@list Z)),
ALL (buffer0_i: (@list Z)),
HoareFun ([ * i32;  * i32;  * i32;  * i32; i32; i32; i32], void)%ctype
  (fun '((_ as workHeight), ((_ as workIndex), ((_ as bufferHeight), ((_ as bufferIndex), ((_ as count), ((_ as left), (_ as right))))))) =>
  (“ (((@Zlength Z) (work0_h)) = count) ”
  &&  “ (((@Zlength Z) (work0_i)) = count) ”
  &&  “ (((@Zlength Z) (buffer0_h)) = count) ”
  &&  “ (((@Zlength Z) (buffer0_i)) = count) ”
  &&  “ (0 <= left) ”
  &&  “ (left <= right) ”
  &&  “ (right <= count) ”
  &&  “ (count <= 100000) ”
  &&  (IntArray.full workHeight count work0_h )
  **  (IntArray.full workIndex count work0_i )
  **  (IntArray.full bufferHeight count buffer0_h )
  **  (IntArray.full bufferIndex count buffer0_i )))
  (fun '((_ as workHeight), ((_ as workIndex), ((_ as bufferHeight), ((_ as bufferIndex), ((_ as count), ((_ as left), (_ as right))))))) (_ : unit) =>
  (EX (work_h: (@list Z))  (work_i: (@list Z))  (buffer_h: (@list Z))  (buffer_i: (@list Z)) ,
  “ (HeightIndexRangeSortResultNLogN work0_h work0_i work_h work_i left right ) ”
  &&  (IntArray.full workHeight count work_h )
  **  (IntArray.full workIndex count work_i )
  **  (IntArray.full bufferHeight count buffer_h )
  **  (IntArray.full bufferIndex count buffer_i )))
  F.
End WithCEnv.
End sortHeightIndexRangeNLogN.
Module mergeHeightIndexRunsNLogN.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32;  * i32;  * i32;  * i32; i32; i32; i32; i32], void)%ctype :=
  fun F =>
ALL (source_h: (@list Z)),
ALL (source_i: (@list Z)),
ALL (dest0_h: (@list Z)),
ALL (dest0_i: (@list Z)),
HoareFun ([ * i32;  * i32;  * i32;  * i32; i32; i32; i32; i32], void)%ctype
  (fun '((_ as sourceHeight), ((_ as sourceIndex), ((_ as destinationHeight), ((_ as destinationIndex), ((_ as count), ((_ as left), ((_ as middle), (_ as right)))))))) =>
  (“ (((@Zlength Z) (source_h)) = count) ”
  &&  “ (((@Zlength Z) (source_i)) = count) ”
  &&  “ (((@Zlength Z) (dest0_h)) = count) ”
  &&  “ (((@Zlength Z) (dest0_i)) = count) ”
  &&  “ (0 <= left) ”
  &&  “ (left <= middle) ”
  &&  “ (middle <= right) ”
  &&  “ (right <= count) ”
  &&  “ (HeightIndexRangeDescendingNLogN source_h left middle ) ”
  &&  “ (HeightIndexRangeDescendingNLogN source_h middle right ) ”
  &&  (IntArray.full sourceHeight count source_h )
  **  (IntArray.full sourceIndex count source_i )
  **  (IntArray.full destinationHeight count dest0_h )
  **  (IntArray.full destinationIndex count dest0_i )))
  (fun '((_ as sourceHeight), ((_ as sourceIndex), ((_ as destinationHeight), ((_ as destinationIndex), ((_ as count), ((_ as left), ((_ as middle), (_ as right)))))))) (_ : unit) =>
  (EX (dest_h: (@list Z))  (dest_i: (@list Z)) ,
  “ (HeightIndexRangeMergeResultNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right ) ”
  &&  (IntArray.full sourceHeight count source_h )
  **  (IntArray.full sourceIndex count source_i )
  **  (IntArray.full destinationHeight count dest_h )
  **  (IntArray.full destinationIndex count dest_i )))
  F.
End WithCEnv.
End mergeHeightIndexRunsNLogN.
End Specs.

Module FnPtrSpec.
Module maxAreaNLogN.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "maxAreaNLogN" ) ) Specs.maxAreaNLogN.default.
End WithCEnv.
End maxAreaNLogN.
Module sortHeightIndexRangeNLogN.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "sortHeightIndexRangeNLogN" ) ) Specs.sortHeightIndexRangeNLogN.default.
End WithCEnv.
End sortHeightIndexRangeNLogN.
Module mergeHeightIndexRunsNLogN.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "mergeHeightIndexRunsNLogN" ) ) Specs.mergeHeightIndexRunsNLogN.default.
End WithCEnv.
End mergeHeightIndexRunsNLogN.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
