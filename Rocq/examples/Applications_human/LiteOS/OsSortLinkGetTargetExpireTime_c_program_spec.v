From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.Applications_human.LiteOS Require Export OsSortLinkGetTargetExpireTime_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.glob_vars_and_defs.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.Los_Verify_State_def.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.sortlink.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.dll.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.tick_backup.
Module Export ProgramPredicates := OsSortLinkGetTargetExpireTime_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module OsSortLinkGetTargetExpireTime.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutSortLinkAttribute : @RecordLayoutSortLinkAttribute CEnv OsSortLinkGetTargetExpireTime_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutSortLinkList : @RecordLayoutSortLinkList CEnv OsSortLinkGetTargetExpireTime_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutLOS_DL_LIST : @RecordLayoutLOS_DL_LIST CEnv OsSortLinkGetTargetExpireTime_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([u64;  * struct "SortLinkList"], u64)%ctype :=
  fun F =>
ALL A : Type,
ALL (storeA: (Z -> (A -> Assertion))),
ALL (a: A),
ALL (t: Z),
HoareFun ([u64;  * struct "SortLinkList"], u64)%ctype
  (fun '((_ as currTime), (_ as targetSortList)) =>
  (“ (currTime >= 0) ”
  &&  ((@storesortedLinkNode A) storeA &(((RE_const (targetSortList) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode") ((@mksortedLinkNode A) (a) (t)) )))
  (fun '((_ as currTime), (_ as targetSortList)) retval =>
(orp
  (“ (currTime < t) ”
  &&  “ (retval = (t - currTime )) ”
  &&  ((@storesortedLinkNode A) storeA &(((RE_const (targetSortList) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode") ((@mksortedLinkNode A) (a) (t)) ))
  (“ (currTime >= t) ”
  &&  “ (retval = 0) ”
  &&  ((@storesortedLinkNode A) storeA &(((RE_const (targetSortList) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode") ((@mksortedLinkNode A) (a) (t)) ))))
  F.
End WithCEnv.
End OsSortLinkGetTargetExpireTime.
End Specs.

Module FnPtrSpec.
Module OsSortLinkGetTargetExpireTime.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutSortLinkAttribute : @RecordLayoutSortLinkAttribute CEnv OsSortLinkGetTargetExpireTime_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutSortLinkList : @RecordLayoutSortLinkList CEnv OsSortLinkGetTargetExpireTime_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutLOS_DL_LIST : @RecordLayoutLOS_DL_LIST CEnv OsSortLinkGetTargetExpireTime_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "OsSortLinkGetTargetExpireTime" ) ) Specs.OsSortLinkGetTargetExpireTime.default.
End WithCEnv.
End OsSortLinkGetTargetExpireTime.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutSortLinkAttribute : @RecordLayoutSortLinkAttribute CEnv OsSortLinkGetTargetExpireTime_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutSortLinkList : @RecordLayoutSortLinkList CEnv OsSortLinkGetTargetExpireTime_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutLOS_DL_LIST : @RecordLayoutLOS_DL_LIST CEnv OsSortLinkGetTargetExpireTime_c_program.ProgramArch.pointer_model}.
End NamedFunctionSpecs.
