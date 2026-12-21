From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.QCP_demos_human Require Export sll_auto_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_human.sll_shape_lib.
Module Export ProgramPredicates := sll_auto_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module multi_append.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv sll_auto_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "list";  * struct "list";  * struct "list"],  * struct "list")%ctype :=
  fun F =>
HoareFun ([ * struct "list";  * struct "list";  * struct "list"],  * struct "list")%ctype
  (fun '((_ as x), ((_ as y), (_ as z))) =>
  ((listrep x )
  **  (listrep y )
  **  (listrep z )))
  (fun '((_ as x), ((_ as y), (_ as z))) retval =>
  ((listrep retval )))
  F.
End WithCEnv.
End multi_append.
Module merge.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv sll_auto_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "list";  * struct "list"],  * struct "list")%ctype :=
  fun F =>
HoareFun ([ * struct "list";  * struct "list"],  * struct "list")%ctype
  (fun '((_ as x), (_ as y)) =>
  ((listrep x )
  **  (listrep y )))
  (fun '((_ as x), (_ as y)) retval =>
  ((listrep retval )))
  F.
End WithCEnv.
End merge.
Module append.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv sll_auto_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "list";  * struct "list"],  * struct "list")%ctype :=
  fun F =>
HoareFun ([ * struct "list";  * struct "list"],  * struct "list")%ctype
  (fun '((_ as x), (_ as y)) =>
  ((listrep x )
  **  (listrep y )))
  (fun '((_ as x), (_ as y)) retval =>
  ((listrep retval )))
  F.
End WithCEnv.
End append.
Module reverse.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv sll_auto_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "list"],  * struct "list")%ctype :=
  fun F =>
HoareFun ([ * struct "list"],  * struct "list")%ctype
  (fun p =>
  ((listrep p )))
  (fun p retval =>
  ((listrep retval )))
  F.
End WithCEnv.
End reverse.
Module sll_free.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv sll_auto_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "list"], void)%ctype :=
  fun F =>
HoareFun ([ * struct "list"], void)%ctype
  (fun x =>
  ((listrep x )))
  (fun x (_ : unit) =>
  (TT && emp ))
  F.
End WithCEnv.
End sll_free.
Module sll_copy.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv sll_auto_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "list"],  * struct "list")%ctype :=
  fun F =>
HoareFun ([ * struct "list"],  * struct "list")%ctype
  (fun x =>
  ((listrep x )))
  (fun x retval =>
  ((listrep retval )
  **  (listrep x )))
  F.
End WithCEnv.
End sll_copy.
Module free_list.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv sll_auto_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "list"], void)%ctype :=
  fun F =>
ALL (d: Z),
ALL (n: Z),
HoareFun ([ * struct "list"], void)%ctype
  (fun x =>
  (((&(((RE_const (x) (FET_struct "list"))) ->ₛ "data")) # Int  |-> d)
  **  ((&(((RE_const (x) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> n)))
  (fun x (_ : unit) =>
  (TT && emp ))
  F.
End WithCEnv.
End free_list.
Module malloc_list.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv sll_auto_c_program.ProgramArch.pointer_model}.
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
End Specs.

Module FnPtrSpec.
Module multi_append.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv sll_auto_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "multi_append" ) ) Specs.multi_append.default.
End WithCEnv.
End multi_append.
Module merge.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv sll_auto_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "merge" ) ) Specs.merge.default.
End WithCEnv.
End merge.
Module append.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv sll_auto_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "append" ) ) Specs.append.default.
End WithCEnv.
End append.
Module reverse.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv sll_auto_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "reverse" ) ) Specs.reverse.default.
End WithCEnv.
End reverse.
Module sll_free.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv sll_auto_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "sll_free" ) ) Specs.sll_free.default.
End WithCEnv.
End sll_free.
Module sll_copy.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv sll_auto_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "sll_copy" ) ) Specs.sll_copy.default.
End WithCEnv.
End sll_copy.
Module free_list.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv sll_auto_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "free_list" ) ) Specs.free_list.default.
End WithCEnv.
End free_list.
Module malloc_list.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv sll_auto_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "malloc_list" ) ) Specs.malloc_list.default.
End WithCEnv.
End malloc_list.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv sll_auto_c_program.ProgramArch.pointer_model}.
End NamedFunctionSpecs.
