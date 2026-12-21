From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.Applications_human.LiteOS Require Export Get_Set_Value_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.glob_vars_and_defs.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.Los_Verify_State_def.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.sortlink.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.dll.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.tick_backup.
Module Export ProgramPredicates := Get_Set_Value_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module SET_SORTLIST_VALUE.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutSortLinkAttribute : @RecordLayoutSortLinkAttribute CEnv Get_Set_Value_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutSortLinkList : @RecordLayoutSortLinkList CEnv Get_Set_Value_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutLOS_DL_LIST : @RecordLayoutLOS_DL_LIST CEnv Get_Set_Value_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "SortLinkList"; u64], void)%ctype :=
  fun F =>
ALL A : Type,
ALL (a: A),
ALL (t: Z),
ALL (storeA: (Z -> (A -> Assertion))),
HoareFun ([ * struct "SortLinkList"; u64], void)%ctype
  (fun '((_ as sortList), (_ as value)) =>
  (((@storesortedLinkNode A) storeA &(((RE_const (sortList) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode") ((@mksortedLinkNode A) (a) (t)) )))
  (fun '((_ as sortList), (_ as value)) (_ : unit) =>
  (((@storesortedLinkNode A) storeA &(((RE_const (sortList) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode") ((@mksortedLinkNode A) (a) (value)) )))
  F.
End WithCEnv.
End SET_SORTLIST_VALUE.
Module GET_SORTLIST_VALUE.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutSortLinkAttribute : @RecordLayoutSortLinkAttribute CEnv Get_Set_Value_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutSortLinkList : @RecordLayoutSortLinkList CEnv Get_Set_Value_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutLOS_DL_LIST : @RecordLayoutLOS_DL_LIST CEnv Get_Set_Value_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "SortLinkList"], u64)%ctype :=
  fun F =>
ALL A : Type,
ALL (a: A),
ALL (t: Z),
ALL (storeA: (Z -> (A -> Assertion))),
HoareFun ([ * struct "SortLinkList"], u64)%ctype
  (fun sortList =>
  (((@storesortedLinkNode A) storeA &(((RE_const (sortList) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode") ((@mksortedLinkNode A) (a) (t)) )))
  (fun sortList retval =>
  (“ (retval = t) ”
  &&  ((@storesortedLinkNode A) storeA &(((RE_const (sortList) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode") ((@mksortedLinkNode A) (a) (t)) )))
  F.
End WithCEnv.
End GET_SORTLIST_VALUE.
End Specs.

Module FnPtrSpec.
Module SET_SORTLIST_VALUE.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutSortLinkAttribute : @RecordLayoutSortLinkAttribute CEnv Get_Set_Value_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutSortLinkList : @RecordLayoutSortLinkList CEnv Get_Set_Value_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutLOS_DL_LIST : @RecordLayoutLOS_DL_LIST CEnv Get_Set_Value_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "SET_SORTLIST_VALUE" ) ) Specs.SET_SORTLIST_VALUE.default.
End WithCEnv.
End SET_SORTLIST_VALUE.
Module GET_SORTLIST_VALUE.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutSortLinkAttribute : @RecordLayoutSortLinkAttribute CEnv Get_Set_Value_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutSortLinkList : @RecordLayoutSortLinkList CEnv Get_Set_Value_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutLOS_DL_LIST : @RecordLayoutLOS_DL_LIST CEnv Get_Set_Value_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "GET_SORTLIST_VALUE" ) ) Specs.GET_SORTLIST_VALUE.default.
End WithCEnv.
End GET_SORTLIST_VALUE.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutSortLinkAttribute : @RecordLayoutSortLinkAttribute CEnv Get_Set_Value_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutSortLinkList : @RecordLayoutSortLinkList CEnv Get_Set_Value_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutLOS_DL_LIST : @RecordLayoutLOS_DL_LIST CEnv Get_Set_Value_c_program.ProgramArch.pointer_model}.
End NamedFunctionSpecs.
