From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard00 Require Export P087_1513F_swapping_problem_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_lib.
Module Export ProgramPredicates := P087_1513F_swapping_problem_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutAnonymous_P087_1513F_swapping_problem_S1 : @RecordLayoutAnonymous_P087_1513F_swapping_problem_S1 CEnv P087_1513F_swapping_problem_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([i32;  * i32;  * i32], i64)%ctype :=
  fun F =>
ALL (values: (@list Z)),
ALL (b_data: (@list Z)),
HoareFun ([i32;  * i32;  * i32], i64)%ctype
  (fun '((_ as n), ((_ as a), (_ as b))) =>
  (“ (1 <= ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (values)) <= 200000) ”
  &&  “ (((@Zlength Z) (b_data)) = ((@Zlength Z) (values))) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (values)))) -> ((1 <= (Znth i values 0)) /\ ((Znth i values 0) <= 1000000000))) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth i b_data 0)) /\ ((Znth i b_data 0) <= 1000000000))) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  (IntArray.full a n values )
  **  (IntArray.full b n b_data )))
  (fun '((_ as n), ((_ as a), (_ as b))) retval =>
  (“ (Spec values b_data retval ) ”
  &&  (IntArray.full a n values )
  **  (IntArray.full b n b_data )))
  F.
End WithCEnv.
End solver.
Module overlap.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutAnonymous_P087_1513F_swapping_problem_S1 : @RecordLayoutAnonymous_P087_1513F_swapping_problem_S1 CEnv P087_1513F_swapping_problem_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "anonymous P087_1513F_swapping_problem struct 1"; i32;  * struct "anonymous P087_1513F_swapping_problem struct 1"; i32], i32)%ctype :=
  fun F =>
ALL (left: (@list (Z * Z))),
ALL (right: (@list (Z * Z))),
HoareFun ([ * struct "anonymous P087_1513F_swapping_problem struct 1"; i32;  * struct "anonymous P087_1513F_swapping_problem struct 1"; i32], i32)%ctype
  (fun '((_ as a), ((_ as na), ((_ as b), (_ as nb)))) =>
  (“ (na = ((@Zlength (Z * Z)) (left))) ”
  &&  “ (nb = ((@Zlength (Z * Z)) (right))) ”
  &&  “ (0 <= na) ”
  &&  “ (na <= 200000) ”
  &&  “ (0 <= nb) ”
  &&  “ (nb <= 200000) ”
  &&  “ (SegmentsBounded left ) ”
  &&  “ (SegmentsBounded right ) ”
  &&  (SegArray.full a na left )
  **  (SegArray.full b nb right )))
  (fun '((_ as a), ((_ as na), ((_ as b), (_ as nb)))) retval =>
  (EX (right_after: (@list (Z * Z))) ,
  “ (((@Zlength (Z * Z)) (right_after)) = nb) ”
  &&  “ (Permutation right right_after ) ”
  &&  “ (SegmentsBounded right_after ) ”
  &&  “ (DirectedOverlapMaximum left right retval ) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= 1000000000) ”
  &&  (SegArray.full a na left )
  **  (SegArray.full b nb right_after )))
  F.
End WithCEnv.
End overlap.
Module qsort.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutAnonymous_P087_1513F_swapping_problem_S1 : @RecordLayoutAnonymous_P087_1513F_swapping_problem_S1 CEnv P087_1513F_swapping_problem_c_program.ProgramArch.pointer_model}.
Definition qsort_seg : naive_C_Rules.Spec ([ * struct "anonymous P087_1513F_swapping_problem struct 1"; u32; u32;  * (fn ( * void,  * void) i32)], void)%ctype :=
  fun F =>
ALL (contents: (@list (Z * Z))),
HoareFun ([ * struct "anonymous P087_1513F_swapping_problem struct 1"; u32; u32;  * (fn ( * void,  * void) i32)], void)%ctype
  (fun '((_ as base), ((_ as nmemb), ((_ as size), (_ as compar)))) =>
  (“ (nmemb = ((@Zlength (Z * Z)) (contents))) ”
  &&  “ (SegmentAllocationSize size 1 ) ”
  &&  “ (SegmentsBounded contents ) ”
  &&  (SegArray.full base nmemb contents )))
  (fun '((_ as base), ((_ as nmemb), ((_ as size), (_ as compar)))) (_ : unit) =>
  (EX (sorted: (@list (Z * Z))) ,
  “ (((@Zlength (Z * Z)) (sorted)) = nmemb) ”
  &&  “ (Permutation contents sorted ) ”
  &&  “ (SegmentsBounded sorted ) ”
  &&  “ (SegmentsSortedByLeft sorted ) ”
  &&  (SegArray.full base nmemb sorted )))
  F.
End WithCEnv.
End qsort.
Module free.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutAnonymous_P087_1513F_swapping_problem_S1 : @RecordLayoutAnonymous_P087_1513F_swapping_problem_S1 CEnv P087_1513F_swapping_problem_c_program.ProgramArch.pointer_model}.
Definition free_int : naive_C_Rules.Spec ([ * void], void)%ctype :=
  fun F =>
ALL (capacity: Z),
HoareFun ([ * void], void)%ctype
  (fun ptr =>
  (EX (values: (@list Z)) ,
  “ (((@Zlength Z) (values)) = capacity) ”
  &&  (IntArray.full ptr capacity values )))
  (fun ptr (_ : unit) =>
  (TT && emp ))
  F.
Definition free_seg_mixed : naive_C_Rules.Spec ([ * void], void)%ctype :=
  fun F =>
ALL (capacity: Z),
ALL (count: Z),
ALL (values: (@list (Z * Z))),
ALL (tail: Z),
HoareFun ([ * void], void)%ctype
  (fun ptr =>
  (“ (0 <= count) ”
  &&  “ (count <= capacity) ”
  &&  “ (((@Zlength (Z * Z)) (values)) = count) ”
  &&  (SegArray.full ptr count values )
  **  (SegArray.undef_full tail (capacity - count ) )))
  (fun ptr (_ : unit) =>
  (TT && emp ))
  F.
End WithCEnv.
End free.
Module malloc.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutAnonymous_P087_1513F_swapping_problem_S1 : @RecordLayoutAnonymous_P087_1513F_swapping_problem_S1 CEnv P087_1513F_swapping_problem_c_program.ProgramArch.pointer_model}.
Definition malloc_seg : naive_C_Rules.Spec ([u32],  * void)%ctype :=
  fun F =>
ALL (capacity: Z),
HoareFun ([u32],  * void)%ctype
  (fun size =>
  (“ (0 <= capacity) ”
  &&  “ (SegmentAllocationSize size capacity ) ”
  &&  emp))
  (fun size retval =>
  (“ (retval <> 0) ”
  &&  (SegArray.undef_full retval capacity )))
  F.
Definition malloc_int : naive_C_Rules.Spec ([u32],  * void)%ctype :=
  fun F =>
ALL (capacity: Z),
HoareFun ([u32],  * void)%ctype
  (fun size =>
  (“ (0 <= capacity) ”
  &&  “ (size = (capacity * sizeof(INT) )) ”
  &&  emp))
  (fun size retval =>
  (“ (retval <> 0) ”
  &&  (IntArray.undef_full retval capacity )))
  F.
End WithCEnv.
End malloc.
End Specs.

Module FnPtrSpec.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutAnonymous_P087_1513F_swapping_problem_S1 : @RecordLayoutAnonymous_P087_1513F_swapping_problem_S1 CEnv P087_1513F_swapping_problem_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "solver" ) ) Specs.solver.default.
End WithCEnv.
End solver.
Module overlap.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutAnonymous_P087_1513F_swapping_problem_S1 : @RecordLayoutAnonymous_P087_1513F_swapping_problem_S1 CEnv P087_1513F_swapping_problem_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "overlap" ) ) Specs.overlap.default.
End WithCEnv.
End overlap.
Module qsort.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutAnonymous_P087_1513F_swapping_problem_S1 : @RecordLayoutAnonymous_P087_1513F_swapping_problem_S1 CEnv P087_1513F_swapping_problem_c_program.ProgramArch.pointer_model}.
Definition qsort_seg : Assertion :=
  func_ptr_spec ( &( "qsort" ) ) Specs.qsort.qsort_seg.
End WithCEnv.
End qsort.
Module free.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutAnonymous_P087_1513F_swapping_problem_S1 : @RecordLayoutAnonymous_P087_1513F_swapping_problem_S1 CEnv P087_1513F_swapping_problem_c_program.ProgramArch.pointer_model}.
Definition free_int : Assertion :=
  func_ptr_spec ( &( "free" ) ) Specs.free.free_int.
Definition free_seg_mixed : Assertion :=
  func_ptr_spec ( &( "free" ) ) Specs.free.free_seg_mixed.
End WithCEnv.
End free.
Module malloc.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutAnonymous_P087_1513F_swapping_problem_S1 : @RecordLayoutAnonymous_P087_1513F_swapping_problem_S1 CEnv P087_1513F_swapping_problem_c_program.ProgramArch.pointer_model}.
Definition malloc_seg : Assertion :=
  func_ptr_spec ( &( "malloc" ) ) Specs.malloc.malloc_seg.
Definition malloc_int : Assertion :=
  func_ptr_spec ( &( "malloc" ) ) Specs.malloc.malloc_int.
End WithCEnv.
End malloc.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutAnonymous_P087_1513F_swapping_problem_S1 : @RecordLayoutAnonymous_P087_1513F_swapping_problem_S1 CEnv P087_1513F_swapping_problem_c_program.ProgramArch.pointer_model}.
End NamedFunctionSpecs.
