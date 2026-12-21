From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.QCP_demos_human Require Export array_auto_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_human.sll_shape_lib.
Module Export ProgramPredicates := array_auto_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module array_to_list.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv array_auto_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * i32; i32],  * struct "list")%ctype :=
  fun F =>
HoareFun ([ * i32; i32],  * struct "list")%ctype
  (fun '((_ as a), (_ as n)) =>
  (“ (0 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  (IntArray.full_shape a n )))
  (fun '((_ as a), (_ as n)) retval =>
  ((listrep retval )
  **  (IntArray.full_shape a n )))
  F.
End WithCEnv.
End array_to_list.
Module malloc_list.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv array_auto_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([i32],  * struct "list")%ctype :=
  fun F =>
ALL (data0: Z),
HoareFun ([i32],  * struct "list")%ctype
  (fun data =>
  (“ (data = data0) ”
  &&  emp))
  (fun data retval =>
  (EX (retval_next: Z) ,
  “ (retval <> 0) ”
  &&  “ (retval_next = 0) ”
  &&  ((&(((RE_const (retval) (FET_struct "list"))) ->ₛ "data")) # Int  |-> data0)
  **  ((&(((RE_const (retval) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> retval_next)))
  F.
End WithCEnv.
End malloc_list.
Module memset.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv array_auto_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * i32; i32; i32], void)%ctype :=
  fun F =>
HoareFun ([ * i32; i32; i32], void)%ctype
  (fun '((_ as a), ((_ as n), (_ as value))) =>
  (“ (0 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  (IntArray.undef_full a n )))
  (fun '((_ as a), ((_ as n), (_ as value))) (_ : unit) =>
  ((IntArray.full_shape a n )))
  F.
End WithCEnv.
End memset.
Module array_max.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv array_auto_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * i32; i32], i32)%ctype :=
  fun F =>
HoareFun ([ * i32; i32], i32)%ctype
  (fun '((_ as a), (_ as n)) =>
  (“ (0 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  (IntArray.full_shape a n )))
  (fun '((_ as a), (_ as n)) retval =>
  ((IntArray.full_shape a n )))
  F.
End WithCEnv.
End array_max.
Module pointwise_mul.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv array_auto_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * u32;  * u32;  * u32; i32], void)%ctype :=
  fun F =>
HoareFun ([ * u32;  * u32;  * u32; i32], void)%ctype
  (fun '((_ as a), ((_ as b), ((_ as c), (_ as n)))) =>
  (“ (0 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  (UIntArray.full_shape a n )
  **  (UIntArray.full_shape b n )
  **  (UIntArray.undef_full c n )))
  (fun '((_ as a), ((_ as b), ((_ as c), (_ as n)))) (_ : unit) =>
  ((UIntArray.full_shape a n )
  **  (UIntArray.full_shape b n )
  **  (UIntArray.full_shape c n )))
  F.
End WithCEnv.
End pointwise_mul.
Module array_vector_sum.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv array_auto_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * u32;  * u32;  * u32; i32], void)%ctype :=
  fun F =>
HoareFun ([ * u32;  * u32;  * u32; i32], void)%ctype
  (fun '((_ as ret), ((_ as a), ((_ as b), (_ as n)))) =>
  (“ (0 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  (UIntArray.full_shape a n )
  **  (UIntArray.full_shape b n )
  **  (UIntArray.undef_full ret n )))
  (fun '((_ as ret), ((_ as a), ((_ as b), (_ as n)))) (_ : unit) =>
  ((UIntArray.full_shape a n )
  **  (UIntArray.full_shape b n )
  **  (UIntArray.full_shape ret n )))
  F.
End WithCEnv.
End array_vector_sum.
Module array_swap.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv array_auto_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * i32;  * i32; i32], void)%ctype :=
  fun F =>
HoareFun ([ * i32;  * i32; i32], void)%ctype
  (fun '((_ as a), ((_ as b), (_ as n))) =>
  (“ (0 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  (IntArray.full_shape a n )
  **  (IntArray.full_shape b n )))
  (fun '((_ as a), ((_ as b), (_ as n))) (_ : unit) =>
  ((IntArray.full_shape a n )
  **  (IntArray.full_shape b n )))
  F.
End WithCEnv.
End array_swap.
Module array_concat.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv array_auto_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * i32;  * i32; i32;  * i32; i32], void)%ctype :=
  fun F =>
HoareFun ([ * i32;  * i32; i32;  * i32; i32], void)%ctype
  (fun '((_ as ret), ((_ as a), ((_ as n), ((_ as b), (_ as m))))) =>
  (“ (0 <= n) ”
  &&  “ (0 <= m) ”
  &&  “ ((n + m ) < INT_MAX) ”
  &&  (IntArray.full_shape a n )
  **  (IntArray.full_shape b m )
  **  (IntArray.undef_full ret (n + m ) )))
  (fun '((_ as ret), ((_ as a), ((_ as n), ((_ as b), (_ as m))))) (_ : unit) =>
  ((IntArray.full_shape a n )
  **  (IntArray.full_shape b m )
  **  (IntArray.full_shape ret (n + m ) )))
  F.
End WithCEnv.
End array_concat.
Module array_copy1.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv array_auto_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * i32;  * i32; i32], void)%ctype :=
  fun F =>
HoareFun ([ * i32;  * i32; i32], void)%ctype
  (fun '((_ as dest), ((_ as src), (_ as n))) =>
  (“ (0 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  (IntArray.undef_full dest n )
  **  (IntArray.full_shape src n )))
  (fun '((_ as dest), ((_ as src), (_ as n))) (_ : unit) =>
  ((IntArray.full_shape dest n )
  **  (IntArray.full_shape src n )))
  F.
End WithCEnv.
End array_copy1.
Module arr_sum.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv array_auto_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([i32;  * u32], u32)%ctype :=
  fun F =>
HoareFun ([i32;  * u32], u32)%ctype
  (fun '((_ as n), (_ as a)) =>
  (“ (0 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  (UIntArray.full_shape a n )))
  (fun '((_ as n), (_ as a)) retval =>
  ((UIntArray.full_shape a n )))
  F.
End WithCEnv.
End arr_sum.
End Specs.

Module FnPtrSpec.
Module array_to_list.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv array_auto_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "array_to_list" ) ) Specs.array_to_list.default.
End WithCEnv.
End array_to_list.
Module malloc_list.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv array_auto_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "malloc_list" ) ) Specs.malloc_list.default.
End WithCEnv.
End malloc_list.
Module memset.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv array_auto_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "memset" ) ) Specs.memset.default.
End WithCEnv.
End memset.
Module array_max.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv array_auto_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "array_max" ) ) Specs.array_max.default.
End WithCEnv.
End array_max.
Module pointwise_mul.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv array_auto_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "pointwise_mul" ) ) Specs.pointwise_mul.default.
End WithCEnv.
End pointwise_mul.
Module array_vector_sum.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv array_auto_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "array_vector_sum" ) ) Specs.array_vector_sum.default.
End WithCEnv.
End array_vector_sum.
Module array_swap.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv array_auto_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "array_swap" ) ) Specs.array_swap.default.
End WithCEnv.
End array_swap.
Module array_concat.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv array_auto_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "array_concat" ) ) Specs.array_concat.default.
End WithCEnv.
End array_concat.
Module array_copy1.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv array_auto_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "array_copy1" ) ) Specs.array_copy1.default.
End WithCEnv.
End array_copy1.
Module arr_sum.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv array_auto_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "arr_sum" ) ) Specs.arr_sum.default.
End WithCEnv.
End arr_sum.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv array_auto_c_program.ProgramArch.pointer_model}.
End NamedFunctionSpecs.
