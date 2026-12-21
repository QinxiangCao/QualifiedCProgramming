From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.QCP_demos_human Require Export dll_queue_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_human.dll_queue_lib.
Module Export ProgramPredicates := dll_queue_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module dequeue.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutqueue : @RecordLayoutqueue CEnv dll_queue_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv dll_queue_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "queue"], i32)%ctype :=
  fun F =>
ALL (x: Z),
ALL (l: (@list Z)),
HoareFun ([ * struct "queue"], i32)%ctype
  (fun q =>
  ((store_queue q ((@cons Z) (x) (l)) )))
  (fun q retval =>
  (“ (retval = x) ”
  &&  (store_queue q l )))
  F.
End WithCEnv.
End dequeue.
Module enqueue.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutqueue : @RecordLayoutqueue CEnv dll_queue_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv dll_queue_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "queue"; i32], void)%ctype :=
  fun F =>
ALL (l: (@list Z)),
HoareFun ([ * struct "queue"; i32], void)%ctype
  (fun '((_ as q), (_ as x)) =>
  ((store_queue q l )))
  (fun '((_ as q), (_ as x)) (_ : unit) =>
  ((store_queue q ((@app Z) (l) (((@cons Z) (x) ((@nil Z))))) )))
  F.
End WithCEnv.
End enqueue.
Module free_list_cell.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutqueue : @RecordLayoutqueue CEnv dll_queue_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv dll_queue_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "list"], void)%ctype :=
  fun F =>
HoareFun ([ * struct "list"], void)%ctype
  (fun p =>
  (EX (x: Z)  (y: Z)  (z: Z) ,
  ((&(((RE_const (p) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> x)
  **  ((&(((RE_const (p) (FET_struct "list"))) ->ₛ "prev")) # Ptr  |-> y)
  **  ((&(((RE_const (p) (FET_struct "list"))) ->ₛ "data")) # Int  |-> z)))
  (fun p (_ : unit) =>
  (TT && emp ))
  F.
End WithCEnv.
End free_list_cell.
Module malloc_list_cell.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutqueue : @RecordLayoutqueue CEnv dll_queue_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv dll_queue_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([],  * struct "list")%ctype :=
  fun F =>
HoareFun ([],  * struct "list")%ctype
  (fun _ =>
  (TT && emp ))
  (fun _ retval =>
  (“ (retval <> 0) ”
  &&  ((&(((RE_const (retval) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> 0)
  **  ((&(((RE_const (retval) (FET_struct "list"))) ->ₛ "prev")) # Ptr  |-> 0)
  **  ((&(((RE_const (retval) (FET_struct "list"))) ->ₛ "data")) # Int  |-> 0)))
  F.
End WithCEnv.
End malloc_list_cell.
End Specs.

Module FnPtrSpec.
Module dequeue.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutqueue : @RecordLayoutqueue CEnv dll_queue_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv dll_queue_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "dequeue" ) ) Specs.dequeue.default.
End WithCEnv.
End dequeue.
Module enqueue.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutqueue : @RecordLayoutqueue CEnv dll_queue_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv dll_queue_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "enqueue" ) ) Specs.enqueue.default.
End WithCEnv.
End enqueue.
Module free_list_cell.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutqueue : @RecordLayoutqueue CEnv dll_queue_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv dll_queue_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "free_list_cell" ) ) Specs.free_list_cell.default.
End WithCEnv.
End free_list_cell.
Module malloc_list_cell.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutqueue : @RecordLayoutqueue CEnv dll_queue_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv dll_queue_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "malloc_list_cell" ) ) Specs.malloc_list_cell.default.
End WithCEnv.
End malloc_list_cell.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutqueue : @RecordLayoutqueue CEnv dll_queue_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv dll_queue_c_program.ProgramArch.pointer_model}.
End NamedFunctionSpecs.
