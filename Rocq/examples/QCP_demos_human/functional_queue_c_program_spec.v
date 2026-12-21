From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.QCP_demos_human Require Export functional_queue_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_human.sll_lib.
Require Import SimpleC.EE.QCP_demos_human.functional_queue_lib.
Module Export ProgramPredicates := functional_queue_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module dequeue.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutqueue : @RecordLayoutqueue CEnv functional_queue_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv functional_queue_c_program.ProgramArch.pointer_model}.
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
Context {layout_RecordLayoutqueue : @RecordLayoutqueue CEnv functional_queue_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv functional_queue_c_program.ProgramArch.pointer_model}.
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
Module pop.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutqueue : @RecordLayoutqueue CEnv functional_queue_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv functional_queue_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ *  * struct "list"], i32)%ctype :=
  fun F =>
ALL (x: Z),
ALL (l: (@list Z)),
HoareFun ([ *  * struct "list"], i32)%ctype
  (fun p =>
  (EX (p_v: Z) ,
  ((p) # Ptr  |-> p_v)
  **  (sll p_v ((@cons Z) (x) (l)) )))
  (fun p retval =>
  (EX (p_v_2: Z) ,
  “ (retval = x) ”
  &&  ((p) # Ptr  |-> p_v_2)
  **  (sll p_v_2 l )))
  F.
End WithCEnv.
End pop.
Module push.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutqueue : @RecordLayoutqueue CEnv functional_queue_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv functional_queue_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ *  * struct "list"; i32], void)%ctype :=
  fun F =>
ALL (l: (@list Z)),
HoareFun ([ *  * struct "list"; i32], void)%ctype
  (fun '((_ as p), (_ as x)) =>
  (EX (p_v: Z) ,
  ((p) # Ptr  |-> p_v)
  **  (sll p_v l )))
  (fun '((_ as p), (_ as x)) (_ : unit) =>
  (EX (p_v_2: Z) ,
  ((p) # Ptr  |-> p_v_2)
  **  (sll p_v_2 ((@cons Z) (x) (l)) )))
  F.
End WithCEnv.
End push.
Module reverse.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutqueue : @RecordLayoutqueue CEnv functional_queue_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv functional_queue_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "list"],  * struct "list")%ctype :=
  fun F =>
ALL (l: (@list Z)),
HoareFun ([ * struct "list"],  * struct "list")%ctype
  (fun p =>
  ((sll p l )))
  (fun p retval =>
  ((sll retval ((@rev Z) (l)) )))
  F.
End WithCEnv.
End reverse.
Module free_list_cell.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutqueue : @RecordLayoutqueue CEnv functional_queue_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv functional_queue_c_program.ProgramArch.pointer_model}.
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
Context {layout_RecordLayoutqueue : @RecordLayoutqueue CEnv functional_queue_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv functional_queue_c_program.ProgramArch.pointer_model}.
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
Module dequeue.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutqueue : @RecordLayoutqueue CEnv functional_queue_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv functional_queue_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "dequeue" ) ) Specs.dequeue.default.
End WithCEnv.
End dequeue.
Module enqueue.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutqueue : @RecordLayoutqueue CEnv functional_queue_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv functional_queue_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "enqueue" ) ) Specs.enqueue.default.
End WithCEnv.
End enqueue.
Module pop.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutqueue : @RecordLayoutqueue CEnv functional_queue_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv functional_queue_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "pop" ) ) Specs.pop.default.
End WithCEnv.
End pop.
Module push.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutqueue : @RecordLayoutqueue CEnv functional_queue_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv functional_queue_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "push" ) ) Specs.push.default.
End WithCEnv.
End push.
Module reverse.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutqueue : @RecordLayoutqueue CEnv functional_queue_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv functional_queue_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "reverse" ) ) Specs.reverse.default.
End WithCEnv.
End reverse.
Module free_list_cell.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutqueue : @RecordLayoutqueue CEnv functional_queue_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv functional_queue_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "free_list_cell" ) ) Specs.free_list_cell.default.
End WithCEnv.
End free_list_cell.
Module malloc_list_cell.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutqueue : @RecordLayoutqueue CEnv functional_queue_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv functional_queue_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "malloc_list_cell" ) ) Specs.malloc_list_cell.default.
End WithCEnv.
End malloc_list_cell.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutqueue : @RecordLayoutqueue CEnv functional_queue_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv functional_queue_c_program.ProgramArch.pointer_model}.
End NamedFunctionSpecs.
