From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.QCP_demos_human Require Export dll_auto_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_human.dll_shape_lib.
Module Export ProgramPredicates := dll_auto_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module multi_rev.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv dll_auto_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "list";  * struct "list"],  * struct "list")%ctype :=
  fun F =>
HoareFun ([ * struct "list";  * struct "list"],  * struct "list")%ctype
  (fun '((_ as p), (_ as q)) =>
  ((dlistrep_shape p 0 )
  **  (dlistrep_shape q 0 )))
  (fun '((_ as p), (_ as q)) retval =>
  ((dlistrep_shape retval 0 )))
  F.
End WithCEnv.
End multi_rev.
Module multi_merge.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv dll_auto_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "list";  * struct "list";  * struct "list"],  * struct "list")%ctype :=
  fun F =>
HoareFun ([ * struct "list";  * struct "list";  * struct "list"],  * struct "list")%ctype
  (fun '((_ as x), ((_ as y), (_ as z))) =>
  ((dlistrep_shape x 0 )
  **  (dlistrep_shape y 0 )
  **  (dlistrep_shape z 0 )))
  (fun '((_ as x), ((_ as y), (_ as z))) retval =>
  ((dlistrep_shape retval 0 )))
  F.
End WithCEnv.
End multi_merge.
Module merge.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv dll_auto_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "list";  * struct "list"],  * struct "list")%ctype :=
  fun F =>
ALL (x_prev: Z),
HoareFun ([ * struct "list";  * struct "list"],  * struct "list")%ctype
  (fun '((_ as x), (_ as y)) =>
  ((dlistrep_shape x x_prev )
  **  (dlistrep_shape y 0 )))
  (fun '((_ as x), (_ as y)) retval =>
  ((dlistrep_shape retval x_prev )))
  F.
End WithCEnv.
End merge.
Module iter_back_2.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv dll_auto_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ *  * struct "list";  *  * struct "list"],  * struct "list")%ctype :=
  fun F =>
ALL (head_node: Z),
ALL (tail_node: Z),
ALL (tail_prev: Z),
HoareFun ([ *  * struct "list";  *  * struct "list"],  * struct "list")%ctype
  (fun '((_ as head), (_ as tail)) =>
  (“ (head_node <> 0) ”
  &&  “ (tail_node <> 0) ”
  &&  ((head) # Ptr  |-> head_node)
  **  ((tail) # Ptr  |-> tail_node)
  **  (dllseg_shape head_node 0 tail_prev tail_node )
  **  (dlistrep_shape tail_node tail_prev )))
  (fun '((_ as head), (_ as tail)) retval =>
  (((head) # Ptr  |-> head_node)
  **  ((tail) # Ptr  |-> tail_node)
  **  (dlistrep_shape retval 0 )))
  F.
End WithCEnv.
End iter_back_2.
Module iter_back.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv dll_auto_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "list";  * struct "list"],  * struct "list")%ctype :=
  fun F =>
ALL (l_prev: Z),
HoareFun ([ * struct "list";  * struct "list"],  * struct "list")%ctype
  (fun '((_ as l), (_ as head)) =>
  (“ (head <> 0) ”
  &&  (dllseg_shape head 0 l_prev l )
  **  (dlistrep_shape l l_prev )))
  (fun '((_ as l), (_ as head)) retval =>
  ((dlistrep_shape retval 0 )))
  F.
End WithCEnv.
End iter_back.
Module iter.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv dll_auto_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "list"],  * struct "list")%ctype :=
  fun F =>
HoareFun ([ * struct "list"],  * struct "list")%ctype
  (fun l =>
  ((dlistrep_shape l 0 )))
  (fun l retval =>
  ((dlistrep_shape retval 0 )))
  F.
End WithCEnv.
End iter.
Module append.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv dll_auto_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "list";  * struct "list"],  * struct "list")%ctype :=
  fun F =>
HoareFun ([ * struct "list";  * struct "list"],  * struct "list")%ctype
  (fun '((_ as x), (_ as y)) =>
  ((dlistrep_shape x 0 )
  **  (dlistrep_shape y 0 )))
  (fun '((_ as x), (_ as y)) retval =>
  ((dlistrep_shape retval 0 )))
  F.
End WithCEnv.
End append.
Module reverse.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv dll_auto_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "list"],  * struct "list")%ctype :=
  fun F =>
HoareFun ([ * struct "list"],  * struct "list")%ctype
  (fun p =>
  ((dlistrep_shape p 0 )))
  (fun p retval =>
  ((dlistrep_shape retval 0 )))
  F.
End WithCEnv.
End reverse.
Module dll_free.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv dll_auto_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "list"], void)%ctype :=
  fun F =>
HoareFun ([ * struct "list"], void)%ctype
  (fun x =>
  ((dlistrep_shape x 0 )))
  (fun x (_ : unit) =>
  (TT && emp ))
  F.
End WithCEnv.
End dll_free.
Module dll_copy.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv dll_auto_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "list"],  * struct "list")%ctype :=
  fun F =>
HoareFun ([ * struct "list"],  * struct "list")%ctype
  (fun x =>
  ((dlistrep_shape x 0 )))
  (fun x retval =>
  ((dlistrep_shape retval 0 )
  **  (dlistrep_shape x 0 )))
  F.
End WithCEnv.
End dll_copy.
Module free_dlist.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv dll_auto_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "list"], void)%ctype :=
  fun F =>
ALL (d: Z),
ALL (n: Z),
ALL (p: Z),
HoareFun ([ * struct "list"], void)%ctype
  (fun x =>
  (((&(((RE_const (x) (FET_struct "list"))) ->ₛ "data")) # Int  |-> d)
  **  ((&(((RE_const (x) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> n)
  **  ((&(((RE_const (x) (FET_struct "list"))) ->ₛ "prev")) # Ptr  |-> p)))
  (fun x (_ : unit) =>
  (TT && emp ))
  F.
End WithCEnv.
End free_dlist.
Module malloc_dlist.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv dll_auto_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([i32],  * struct "list")%ctype :=
  fun F =>
ALL (data0: Z),
HoareFun ([i32],  * struct "list")%ctype
  (fun data =>
  (“ (data = data0) ”
  &&  emp))
  (fun data retval =>
  (EX (retval_next: Z)  (retval_prev: Z) ,
  “ (retval <> 0) ”
  &&  “ (retval_next = 0) ”
  &&  “ (retval_prev = 0) ”
  &&  ((&(((RE_const (retval) (FET_struct "list"))) ->ₛ "data")) # Int  |-> data0)
  **  ((&(((RE_const (retval) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> retval_next)
  **  ((&(((RE_const (retval) (FET_struct "list"))) ->ₛ "prev")) # Ptr  |-> retval_prev)))
  F.
End WithCEnv.
End malloc_dlist.
End Specs.

Module FnPtrSpec.
Module multi_rev.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv dll_auto_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "multi_rev" ) ) Specs.multi_rev.default.
End WithCEnv.
End multi_rev.
Module multi_merge.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv dll_auto_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "multi_merge" ) ) Specs.multi_merge.default.
End WithCEnv.
End multi_merge.
Module merge.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv dll_auto_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "merge" ) ) Specs.merge.default.
End WithCEnv.
End merge.
Module iter_back_2.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv dll_auto_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "iter_back_2" ) ) Specs.iter_back_2.default.
End WithCEnv.
End iter_back_2.
Module iter_back.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv dll_auto_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "iter_back" ) ) Specs.iter_back.default.
End WithCEnv.
End iter_back.
Module iter.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv dll_auto_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "iter" ) ) Specs.iter.default.
End WithCEnv.
End iter.
Module append.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv dll_auto_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "append" ) ) Specs.append.default.
End WithCEnv.
End append.
Module reverse.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv dll_auto_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "reverse" ) ) Specs.reverse.default.
End WithCEnv.
End reverse.
Module dll_free.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv dll_auto_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "dll_free" ) ) Specs.dll_free.default.
End WithCEnv.
End dll_free.
Module dll_copy.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv dll_auto_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "dll_copy" ) ) Specs.dll_copy.default.
End WithCEnv.
End dll_copy.
Module free_dlist.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv dll_auto_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "free_dlist" ) ) Specs.free_dlist.default.
End WithCEnv.
End free_dlist.
Module malloc_dlist.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv dll_auto_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "malloc_dlist" ) ) Specs.malloc_dlist.default.
End WithCEnv.
End malloc_dlist.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv dll_auto_c_program.ProgramArch.pointer_model}.
End NamedFunctionSpecs.
