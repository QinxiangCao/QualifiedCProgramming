From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.Applications_human.minisat Require Export vec_qcp_runtime_h_program.
Import naive_C_Rules.
Module Export ProgramPredicates := vec_qcp_runtime_h_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module qcp_qcp_assert.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32], void)%ctype :=
  fun F =>
HoareFun ([i32], void)%ctype
  (fun expr =>
  (“ (expr <> 0) ”
  &&  emp))
  (fun expr (_ : unit) =>
  (TT && emp ))
  F.
End WithCEnv.
End qcp_qcp_assert.
Module vec_ptr_array_free.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ *  * void], void)%ctype :=
  fun F =>
ALL (size: Z),
ALL (cap: Z),
ALL (l: (@list Z)),
HoareFun ([ *  * void], void)%ctype
  (fun p =>
  (“ (0 <= size) ”
  &&  “ (size <= cap) ”
  &&  “ ((cap = 0) -> (p = 0)) ”
  &&  (PtrArray.seg p 0 size l )
  **  (PtrArray.undef_seg p size cap )))
  (fun p (_ : unit) =>
  (TT && emp ))
  F.
End WithCEnv.
End vec_ptr_array_free.
Module vec_ptr_array_realloc.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ *  * void; i32;  * i32],  *  * void)%ctype :=
  fun F =>
ALL (size: Z),
ALL (l: (@list Z)),
ALL (preferred: Z),
HoareFun ([ *  * void; i32;  * i32],  *  * void)%ctype
  (fun '((_ as p), ((_ as old_cap), (_ as new_cap))) =>
  (“ (0 <= size) ”
  &&  “ (size = old_cap) ”
  &&  “ (old_cap < preferred) ”
  &&  “ ((old_cap = 0) -> (p = 0)) ”
  &&  ((new_cap) # Int  |-> preferred)
  **  (PtrArray.seg p 0 size l )))
  (fun '((_ as p), ((_ as old_cap), (_ as new_cap))) retval =>
(orp
  (EX (actual: Z) ,
  “ (retval <> 0) ”
  &&  “ (old_cap < actual) ”
  &&  “ (actual <= preferred) ”
  &&  “ (actual = preferred) ”
  &&  ((new_cap) # Int  |-> actual)
  **  (PtrArray.seg retval 0 size l )
  **  (PtrArray.undef_seg retval size actual ))
  (EX (actual_2: Z) ,
  “ (retval <> 0) ”
  &&  “ (old_cap < actual_2) ”
  &&  “ (actual_2 <= preferred) ”
  &&  “ (actual_2 = (old_cap + 1 )) ”
  &&  ((new_cap) # Int  |-> actual_2)
  **  (PtrArray.seg retval 0 size l )
  **  (PtrArray.undef_seg retval size actual_2 ))))
  F.
End WithCEnv.
End vec_ptr_array_realloc.
Module vec_ptr_array_alloc.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32],  *  * void)%ctype :=
  fun F =>
HoareFun ([i32],  *  * void)%ctype
  (fun cap =>
  (“ (cap > 0) ”
  &&  emp))
  (fun cap retval =>
  (“ (retval <> 0) ”
  &&  (PtrArray.undef_full retval cap )))
  F.
End WithCEnv.
End vec_ptr_array_alloc.
Module vec_int_array_free.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32], void)%ctype :=
  fun F =>
ALL (size: Z),
ALL (cap: Z),
ALL (l: (@list Z)),
HoareFun ([ * i32], void)%ctype
  (fun p =>
  (“ (0 <= size) ”
  &&  “ (size <= cap) ”
  &&  “ ((cap = 0) -> (p = 0)) ”
  &&  (IntArray.seg p 0 size l )
  **  (IntArray.undef_seg p size cap )))
  (fun p (_ : unit) =>
  (TT && emp ))
  F.
End WithCEnv.
End vec_int_array_free.
Module vec_int_array_realloc.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32; i32;  * i32],  * i32)%ctype :=
  fun F =>
ALL (size: Z),
ALL (l: (@list Z)),
ALL (preferred: Z),
HoareFun ([ * i32; i32;  * i32],  * i32)%ctype
  (fun '((_ as p), ((_ as old_cap), (_ as new_cap))) =>
  (“ (0 <= size) ”
  &&  “ (size = old_cap) ”
  &&  “ (old_cap < preferred) ”
  &&  “ ((old_cap = 0) -> (p = 0)) ”
  &&  ((new_cap) # Int  |-> preferred)
  **  (IntArray.seg p 0 size l )))
  (fun '((_ as p), ((_ as old_cap), (_ as new_cap))) retval =>
(orp
  (EX (actual: Z) ,
  “ (retval <> 0) ”
  &&  “ (old_cap < actual) ”
  &&  “ (actual <= preferred) ”
  &&  “ (actual = preferred) ”
  &&  ((new_cap) # Int  |-> actual)
  **  (IntArray.seg retval 0 size l )
  **  (IntArray.undef_seg retval size actual ))
  (EX (actual_2: Z) ,
  “ (retval <> 0) ”
  &&  “ (old_cap < actual_2) ”
  &&  “ (actual_2 <= preferred) ”
  &&  “ (actual_2 = (old_cap + 1 )) ”
  &&  ((new_cap) # Int  |-> actual_2)
  **  (IntArray.seg retval 0 size l )
  **  (IntArray.undef_seg retval size actual_2 ))))
  F.
End WithCEnv.
End vec_int_array_realloc.
Module vec_resource_stop.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([], void)%ctype :=
  fun F =>
HoareFun ([], void)%ctype
  (fun _ =>
  (TT && emp ))
  (fun _ (_ : unit) =>
  (“ (0 = 1) ”
  &&  emp))
  F.
End WithCEnv.
End vec_resource_stop.
End Specs.

Module FnPtrSpec.
Module qcp_qcp_assert.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "qcp_assert" ) ) Specs.qcp_qcp_assert.default.
End WithCEnv.
End qcp_qcp_assert.
Module vec_ptr_array_free.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "vec_ptr_array_free" ) ) Specs.vec_ptr_array_free.default.
End WithCEnv.
End vec_ptr_array_free.
Module vec_ptr_array_realloc.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "vec_ptr_array_realloc" ) ) Specs.vec_ptr_array_realloc.default.
End WithCEnv.
End vec_ptr_array_realloc.
Module vec_ptr_array_alloc.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "vec_ptr_array_alloc" ) ) Specs.vec_ptr_array_alloc.default.
End WithCEnv.
End vec_ptr_array_alloc.
Module vec_int_array_free.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "vec_int_array_free" ) ) Specs.vec_int_array_free.default.
End WithCEnv.
End vec_int_array_free.
Module vec_int_array_realloc.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "vec_int_array_realloc" ) ) Specs.vec_int_array_realloc.default.
End WithCEnv.
End vec_int_array_realloc.
Module vec_resource_stop.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "vec_resource_stop" ) ) Specs.vec_resource_stop.default.
End WithCEnv.
End vec_resource_stop.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
