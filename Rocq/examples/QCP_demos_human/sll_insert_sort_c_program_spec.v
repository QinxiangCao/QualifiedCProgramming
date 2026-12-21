From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.QCP_demos_human Require Export sll_insert_sort_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_human.sll_lib.
Require Import SimpleC.EE.QCP_demos_human.sll_insert_sort_lib.
Module Export ProgramPredicates := sll_insert_sort_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module insertion_sort.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv sll_insert_sort_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "list"],  * struct "list")%ctype :=
  fun F =>
ALL (l: (@list Z)),
HoareFun ([ * struct "list"],  * struct "list")%ctype
  (fun x =>
  ((sll x l )))
  (fun x retval =>
  (EX (l0: (@list Z)) ,
  “ (Permutation l l0 ) ”
  &&  “ (increasing l0 ) ”
  &&  (sll retval l0 )))
  F.
End WithCEnv.
End insertion_sort.
Module insertion.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv sll_insert_sort_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "list";  * struct "list"],  * struct "list")%ctype :=
  fun F =>
ALL (l: (@list Z)),
ALL (a: Z),
HoareFun ([ * struct "list";  * struct "list"],  * struct "list")%ctype
  (fun '((_ as p), (_ as node)) =>
  (“ (node <> 0) ”
  &&  ((&(((RE_const (node) (FET_struct "list"))) ->ₛ "data")) # Int  |-> a)
  **  (sll p l )
  **  ((&(((RE_const (node) (FET_struct "list"))) ->ₛ "next")) # Ptr  |->_)))
  (fun '((_ as p), (_ as node)) retval =>
  (EX (l0: (@list Z)) ,
  “ (l0 = (insert (a) (l))) ”
  &&  (sll retval l0 )))
  F.
End WithCEnv.
End insertion.
End Specs.

Module FnPtrSpec.
Module insertion_sort.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv sll_insert_sort_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "insertion_sort" ) ) Specs.insertion_sort.default.
End WithCEnv.
End insertion_sort.
Module insertion.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv sll_insert_sort_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "insertion" ) ) Specs.insertion.default.
End WithCEnv.
End insertion.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv sll_insert_sort_c_program.ProgramArch.pointer_model}.
End NamedFunctionSpecs.
