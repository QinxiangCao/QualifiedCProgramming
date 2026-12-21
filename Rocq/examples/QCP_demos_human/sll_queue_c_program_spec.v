From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.QCP_demos_human Require Export sll_queue_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_human.sll_lib.
Require Import SimpleC.EE.QCP_demos_human.sll_queue_lib.
Module Export ProgramPredicates := sll_queue_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module init_empty_queue.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutqueue : @RecordLayoutqueue CEnv sll_queue_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv sll_queue_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([],  * struct "queue")%ctype :=
  fun F =>
HoareFun ([],  * struct "queue")%ctype
  (fun _ =>
  (TT && emp ))
  (fun _ retval =>
  ((store_queue retval (@nil Z) )))
  F.
End WithCEnv.
End init_empty_queue.
Module dequeue.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutqueue : @RecordLayoutqueue CEnv sll_queue_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv sll_queue_c_program.ProgramArch.pointer_model}.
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
Context {layout_RecordLayoutqueue : @RecordLayoutqueue CEnv sll_queue_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv sll_queue_c_program.ProgramArch.pointer_model}.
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
Module free_queue_cell.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutqueue : @RecordLayoutqueue CEnv sll_queue_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv sll_queue_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "queue"], void)%ctype :=
  fun F =>
HoareFun ([ * struct "queue"], void)%ctype
  (fun p =>
  (EX (x: Z)  (y: Z) ,
  ((&(((RE_const (p) (FET_struct "queue"))) ->ₛ "head")) # Ptr  |-> x)
  **  ((&(((RE_const (p) (FET_struct "queue"))) ->ₛ "tail")) # Ptr  |-> y)))
  (fun p (_ : unit) =>
  (TT && emp ))
  F.
End WithCEnv.
End free_queue_cell.
Module malloc_queue_cell.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutqueue : @RecordLayoutqueue CEnv sll_queue_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv sll_queue_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([],  * struct "queue")%ctype :=
  fun F =>
HoareFun ([],  * struct "queue")%ctype
  (fun _ =>
  (TT && emp ))
  (fun _ retval =>
  (EX (retval_head: Z)  (retval_tail: Z) ,
  “ (retval <> 0) ”
  &&  “ (retval_head = 0) ”
  &&  “ (retval_tail = 0) ”
  &&  ((&(((RE_const (retval) (FET_struct "queue"))) ->ₛ "head")) # Ptr  |-> retval_head)
  **  ((&(((RE_const (retval) (FET_struct "queue"))) ->ₛ "tail")) # Ptr  |-> retval_tail)))
  F.
End WithCEnv.
End malloc_queue_cell.
Module free_list_cell.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutqueue : @RecordLayoutqueue CEnv sll_queue_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv sll_queue_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "list"], void)%ctype :=
  fun F =>
HoareFun ([ * struct "list"], void)%ctype
  (fun p =>
  (EX (x: Z)  (y: Z) ,
  ((&(((RE_const (p) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> x)
  **  ((&(((RE_const (p) (FET_struct "list"))) ->ₛ "data")) # Int  |-> y)))
  (fun p (_ : unit) =>
  (TT && emp ))
  F.
End WithCEnv.
End free_list_cell.
Module malloc_list_cell.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutqueue : @RecordLayoutqueue CEnv sll_queue_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv sll_queue_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([],  * struct "list")%ctype :=
  fun F =>
HoareFun ([],  * struct "list")%ctype
  (fun _ =>
  (TT && emp ))
  (fun _ retval =>
  (EX (retval_next: Z)  (retval_data: Z) ,
  “ (retval <> 0) ”
  &&  “ (retval_next = 0) ”
  &&  “ (retval_data = 0) ”
  &&  ((&(((RE_const (retval) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> retval_next)
  **  ((&(((RE_const (retval) (FET_struct "list"))) ->ₛ "data")) # Int  |-> retval_data)))
  F.
End WithCEnv.
End malloc_list_cell.
End Specs.

Module FnPtrSpec.
Module init_empty_queue.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutqueue : @RecordLayoutqueue CEnv sll_queue_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv sll_queue_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "init_empty_queue" ) ) Specs.init_empty_queue.default.
End WithCEnv.
End init_empty_queue.
Module dequeue.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutqueue : @RecordLayoutqueue CEnv sll_queue_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv sll_queue_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "dequeue" ) ) Specs.dequeue.default.
End WithCEnv.
End dequeue.
Module enqueue.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutqueue : @RecordLayoutqueue CEnv sll_queue_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv sll_queue_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "enqueue" ) ) Specs.enqueue.default.
End WithCEnv.
End enqueue.
Module free_queue_cell.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutqueue : @RecordLayoutqueue CEnv sll_queue_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv sll_queue_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "free_queue_cell" ) ) Specs.free_queue_cell.default.
End WithCEnv.
End free_queue_cell.
Module malloc_queue_cell.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutqueue : @RecordLayoutqueue CEnv sll_queue_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv sll_queue_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "malloc_queue_cell" ) ) Specs.malloc_queue_cell.default.
End WithCEnv.
End malloc_queue_cell.
Module free_list_cell.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutqueue : @RecordLayoutqueue CEnv sll_queue_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv sll_queue_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "free_list_cell" ) ) Specs.free_list_cell.default.
End WithCEnv.
End free_list_cell.
Module malloc_list_cell.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutqueue : @RecordLayoutqueue CEnv sll_queue_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv sll_queue_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "malloc_list_cell" ) ) Specs.malloc_list_cell.default.
End WithCEnv.
End malloc_list_cell.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutqueue : @RecordLayoutqueue CEnv sll_queue_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv sll_queue_c_program.ProgramArch.pointer_model}.
End NamedFunctionSpecs.
