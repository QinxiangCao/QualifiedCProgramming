From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.QCP_demos_human Require Export sll_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_human.sll_lib.
Module Export ProgramPredicates := sll_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module append_2p.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv sll_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "list";  * struct "list"],  * struct "list")%ctype :=
  fun F =>
ALL (l1: (@list Z)),
ALL (l2: (@list Z)),
HoareFun ([ * struct "list";  * struct "list"],  * struct "list")%ctype
  (fun '((_ as x), (_ as y)) =>
  ((sll x l1 )
  **  (sll y l2 )))
  (fun '((_ as x), (_ as y)) retval =>
  ((sll retval ((@app Z) (l1) (l2)) )))
  F.
End WithCEnv.
End append_2p.
Module append_long.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv sll_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "list";  * struct "list"],  * struct "list")%ctype :=
  fun F =>
ALL (l1: (@list Z)),
ALL (l2: (@list Z)),
HoareFun ([ * struct "list";  * struct "list"],  * struct "list")%ctype
  (fun '((_ as x), (_ as y)) =>
  ((sll x l1 )
  **  (sll y l2 )))
  (fun '((_ as x), (_ as y)) retval =>
  ((sll retval ((@app Z) (l1) (l2)) )))
  F.
End WithCEnv.
End append_long.
Module append.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv sll_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "list";  * struct "list"],  * struct "list")%ctype :=
  fun F =>
ALL (l1: (@list Z)),
ALL (l2: (@list Z)),
HoareFun ([ * struct "list";  * struct "list"],  * struct "list")%ctype
  (fun '((_ as x), (_ as y)) =>
  ((sll x l1 )
  **  (sll y l2 )))
  (fun '((_ as x), (_ as y)) retval =>
  ((sll retval ((@app Z) (l1) (l2)) )))
  F.
End WithCEnv.
End append.
Module reverse_alter_style3.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv sll_c_program.ProgramArch.pointer_model}.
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
End reverse_alter_style3.
Module reverse_alter_style2.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv sll_c_program.ProgramArch.pointer_model}.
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
End reverse_alter_style2.
Module reverse_alter_style1.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv sll_c_program.ProgramArch.pointer_model}.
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
End reverse_alter_style1.
Module reverse.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv sll_c_program.ProgramArch.pointer_model}.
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
Module length.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv sll_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "list"], i32)%ctype :=
  fun F =>
ALL (l: (@list Z)),
HoareFun ([ * struct "list"], i32)%ctype
  (fun p =>
  (“ (((@Zlength Z) (l)) <= INT_MAX) ”
  &&  (sll p l )))
  (fun p retval =>
  (“ (retval = ((@Zlength Z) (l))) ”
  &&  (sll p l )))
  F.
End WithCEnv.
End length.
End Specs.

Module FnPtrSpec.
Module append_2p.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv sll_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "append_2p" ) ) Specs.append_2p.default.
End WithCEnv.
End append_2p.
Module append_long.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv sll_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "append_long" ) ) Specs.append_long.default.
End WithCEnv.
End append_long.
Module append.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv sll_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "append" ) ) Specs.append.default.
End WithCEnv.
End append.
Module reverse_alter_style3.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv sll_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "reverse_alter_style3" ) ) Specs.reverse_alter_style3.default.
End WithCEnv.
End reverse_alter_style3.
Module reverse_alter_style2.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv sll_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "reverse_alter_style2" ) ) Specs.reverse_alter_style2.default.
End WithCEnv.
End reverse_alter_style2.
Module reverse_alter_style1.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv sll_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "reverse_alter_style1" ) ) Specs.reverse_alter_style1.default.
End WithCEnv.
End reverse_alter_style1.
Module reverse.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv sll_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "reverse" ) ) Specs.reverse.default.
End WithCEnv.
End reverse.
Module length.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv sll_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "length" ) ) Specs.length.default.
End WithCEnv.
End length.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv sll_c_program.ProgramArch.pointer_model}.
End NamedFunctionSpecs.
