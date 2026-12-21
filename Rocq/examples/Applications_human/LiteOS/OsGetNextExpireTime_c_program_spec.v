From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.Applications_human.LiteOS Require Export OsGetNextExpireTime_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.glob_vars_and_defs.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.Los_Verify_State_def.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.sortlink.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.dll.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.tick_backup.
Module Export ProgramPredicates := OsGetNextExpireTime_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module OsGetNextExpireTime.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutSortLinkAttribute : @RecordLayoutSortLinkAttribute CEnv OsGetNextExpireTime_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutSortLinkList : @RecordLayoutSortLinkList CEnv OsGetNextExpireTime_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutLOS_DL_LIST : @RecordLayoutLOS_DL_LIST CEnv OsGetNextExpireTime_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([u64; u64], u64)%ctype :=
  fun F =>
ALL (sg: StableGlobVars),
ALL (l1: (@list (@DL_Node (@sortedLinkNode Z)))),
ALL (l2: (@list (@DL_Node (@sortedLinkNode Z)))),
HoareFun ([u64; u64], u64)%ctype
  (fun '((_ as startTime), (_ as tickPrecision)) =>
  ((store_task_sorted_dll sg l1 )
  **  (store_swtmr_sorted_dll sg l2 )
  **  ((( &( "OS_SORT_LINK_UINT64_MAX" ) )) # UInt64  |-> ((Z.lxor 2 64) - 1 ))))
  (fun '((_ as startTime), (_ as tickPrecision)) retval =>
  (“ (retval = ((@getminExpireTime Z) (l1) (l2) (startTime) (tickPrecision))) ”
  &&  (store_task_sorted_dll sg l1 )
  **  (store_swtmr_sorted_dll sg l2 )
  **  ((( &( "OS_SORT_LINK_UINT64_MAX" ) )) # UInt64  |-> ((Z.lxor 2 64) - 1 ))))
  F.
End WithCEnv.
End OsGetNextExpireTime.
Module GetSortLinkNextExpireTime.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutSortLinkAttribute : @RecordLayoutSortLinkAttribute CEnv OsGetNextExpireTime_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutSortLinkList : @RecordLayoutSortLinkList CEnv OsGetNextExpireTime_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutLOS_DL_LIST : @RecordLayoutLOS_DL_LIST CEnv OsGetNextExpireTime_c_program.ProgramArch.pointer_model}.
Definition swmtrSpec : naive_C_Rules.Spec ([ * struct "SortLinkAttribute"; u64; u64], u64)%ctype :=
  fun F =>
ALL (sg: StableGlobVars),
ALL (l: (@list (@DL_Node (@sortedLinkNode Z)))),
HoareFun ([ * struct "SortLinkAttribute"; u64; u64], u64)%ctype
  (fun '((_ as sortHead), ((_ as startTime), (_ as tickPrecision))) =>
  (“ (sortHead = ( &( "g_swtmrSortLink" ) )) ”
  &&  (store_swtmr_sorted_dll sg l )
  **  ((( &( "OS_SORT_LINK_UINT64_MAX" ) )) # UInt64  |-> ((Z.lxor 2 64) - 1 ))))
  (fun '((_ as sortHead), ((_ as startTime), (_ as tickPrecision))) retval =>
  (“ (retval = ((@getFirstNodeExpireTime Z) (l) (startTime) (tickPrecision))) ”
  &&  (store_swtmr_sorted_dll sg l )
  **  ((( &( "OS_SORT_LINK_UINT64_MAX" ) )) # UInt64  |-> ((Z.lxor 2 64) - 1 ))))
  F.
Definition taskSpec : naive_C_Rules.Spec ([ * struct "SortLinkAttribute"; u64; u64], u64)%ctype :=
  fun F =>
ALL (sg: StableGlobVars),
ALL (l: (@list (@DL_Node (@sortedLinkNode Z)))),
HoareFun ([ * struct "SortLinkAttribute"; u64; u64], u64)%ctype
  (fun '((_ as sortHead), ((_ as startTime), (_ as tickPrecision))) =>
  (“ (sortHead = ( &( "g_taskSortLink" ) )) ”
  &&  (store_task_sorted_dll sg l )
  **  ((( &( "OS_SORT_LINK_UINT64_MAX" ) )) # UInt64  |-> ((Z.lxor 2 64) - 1 ))))
  (fun '((_ as sortHead), ((_ as startTime), (_ as tickPrecision))) retval =>
  (“ (retval = ((@getFirstNodeExpireTime Z) (l) (startTime) (tickPrecision))) ”
  &&  (store_task_sorted_dll sg l )
  **  ((( &( "OS_SORT_LINK_UINT64_MAX" ) )) # UInt64  |-> ((Z.lxor 2 64) - 1 ))))
  F.
Definition highSpec : naive_C_Rules.Spec ([ * struct "SortLinkAttribute"; u64; u64], u64)%ctype :=
  fun F =>
ALL A : Type,
ALL (storeA: (Z -> (A -> Assertion))),
ALL (l: (@list (@DL_Node (@sortedLinkNode A)))),
HoareFun ([ * struct "SortLinkAttribute"; u64; u64], u64)%ctype
  (fun '((_ as sortHead), ((_ as startTime), (_ as tickPrecision))) =>
  (((@store_sorted_dll A) storeA &(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink") l )
  **  ((( &( "OS_SORT_LINK_UINT64_MAX" ) )) # UInt64  |-> ((Z.lxor 2 64) - 1 ))))
  (fun '((_ as sortHead), ((_ as startTime), (_ as tickPrecision))) retval =>
  (“ (retval = ((@getFirstNodeExpireTime A) (l) (startTime) (tickPrecision))) ”
  &&  ((@store_sorted_dll A) storeA &(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink") l )
  **  ((( &( "OS_SORT_LINK_UINT64_MAX" ) )) # UInt64  |-> ((Z.lxor 2 64) - 1 ))))
  F.
End WithCEnv.
End GetSortLinkNextExpireTime.
End Specs.

Module FnPtrSpec.
Module OsGetNextExpireTime.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutSortLinkAttribute : @RecordLayoutSortLinkAttribute CEnv OsGetNextExpireTime_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutSortLinkList : @RecordLayoutSortLinkList CEnv OsGetNextExpireTime_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutLOS_DL_LIST : @RecordLayoutLOS_DL_LIST CEnv OsGetNextExpireTime_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "OsGetNextExpireTime" ) ) Specs.OsGetNextExpireTime.default.
End WithCEnv.
End OsGetNextExpireTime.
Module GetSortLinkNextExpireTime.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutSortLinkAttribute : @RecordLayoutSortLinkAttribute CEnv OsGetNextExpireTime_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutSortLinkList : @RecordLayoutSortLinkList CEnv OsGetNextExpireTime_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutLOS_DL_LIST : @RecordLayoutLOS_DL_LIST CEnv OsGetNextExpireTime_c_program.ProgramArch.pointer_model}.
Definition swmtrSpec : Assertion :=
  func_ptr_spec ( &( "GetSortLinkNextExpireTime" ) ) Specs.GetSortLinkNextExpireTime.swmtrSpec.
Definition taskSpec : Assertion :=
  func_ptr_spec ( &( "GetSortLinkNextExpireTime" ) ) Specs.GetSortLinkNextExpireTime.taskSpec.
Definition highSpec : Assertion :=
  func_ptr_spec ( &( "GetSortLinkNextExpireTime" ) ) Specs.GetSortLinkNextExpireTime.highSpec.
End WithCEnv.
End GetSortLinkNextExpireTime.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutSortLinkAttribute : @RecordLayoutSortLinkAttribute CEnv OsGetNextExpireTime_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutSortLinkList : @RecordLayoutSortLinkList CEnv OsGetNextExpireTime_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutLOS_DL_LIST : @RecordLayoutLOS_DL_LIST CEnv OsGetNextExpireTime_c_program.ProgramArch.pointer_model}.
Definition GetSortLinkNextExpireTime_sig : FuncSig := ([ * struct "SortLinkAttribute"; u64; u64], u64)%ctype.

Definition GetSortLinkNextExpireTime_swmtrSpec : naive_C_Rules.Spec GetSortLinkNextExpireTime_sig :=
  fun F =>
ALL (sg: StableGlobVars),
ALL (l: (@list (@DL_Node (@sortedLinkNode Z)))),
HoareFun ([ * struct "SortLinkAttribute"; u64; u64], u64)%ctype
  (fun '((_ as sortHead), ((_ as startTime), (_ as tickPrecision))) =>
  (“ (sortHead = ( &( "g_swtmrSortLink" ) )) ”
  &&  (store_swtmr_sorted_dll sg l )
  **  ((( &( "OS_SORT_LINK_UINT64_MAX" ) )) # UInt64  |-> ((Z.lxor 2 64) - 1 ))))
  (fun '((_ as sortHead), ((_ as startTime), (_ as tickPrecision))) retval =>
  (“ (retval = ((@getFirstNodeExpireTime Z) (l) (startTime) (tickPrecision))) ”
  &&  (store_swtmr_sorted_dll sg l )
  **  ((( &( "OS_SORT_LINK_UINT64_MAX" ) )) # UInt64  |-> ((Z.lxor 2 64) - 1 ))))
  F.

Definition GetSortLinkNextExpireTime_taskSpec : naive_C_Rules.Spec GetSortLinkNextExpireTime_sig :=
  fun F =>
ALL (sg: StableGlobVars),
ALL (l: (@list (@DL_Node (@sortedLinkNode Z)))),
HoareFun ([ * struct "SortLinkAttribute"; u64; u64], u64)%ctype
  (fun '((_ as sortHead), ((_ as startTime), (_ as tickPrecision))) =>
  (“ (sortHead = ( &( "g_taskSortLink" ) )) ”
  &&  (store_task_sorted_dll sg l )
  **  ((( &( "OS_SORT_LINK_UINT64_MAX" ) )) # UInt64  |-> ((Z.lxor 2 64) - 1 ))))
  (fun '((_ as sortHead), ((_ as startTime), (_ as tickPrecision))) retval =>
  (“ (retval = ((@getFirstNodeExpireTime Z) (l) (startTime) (tickPrecision))) ”
  &&  (store_task_sorted_dll sg l )
  **  ((( &( "OS_SORT_LINK_UINT64_MAX" ) )) # UInt64  |-> ((Z.lxor 2 64) - 1 ))))
  F.

Definition GetSortLinkNextExpireTime_highSpec : naive_C_Rules.Spec GetSortLinkNextExpireTime_sig :=
  fun F =>
ALL A : Type,
ALL (storeA: (Z -> (A -> Assertion))),
ALL (l: (@list (@DL_Node (@sortedLinkNode A)))),
HoareFun ([ * struct "SortLinkAttribute"; u64; u64], u64)%ctype
  (fun '((_ as sortHead), ((_ as startTime), (_ as tickPrecision))) =>
  (((@store_sorted_dll A) storeA &(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink") l )
  **  ((( &( "OS_SORT_LINK_UINT64_MAX" ) )) # UInt64  |-> ((Z.lxor 2 64) - 1 ))))
  (fun '((_ as sortHead), ((_ as startTime), (_ as tickPrecision))) retval =>
  (“ (retval = ((@getFirstNodeExpireTime A) (l) (startTime) (tickPrecision))) ”
  &&  ((@store_sorted_dll A) storeA &(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink") l )
  **  ((( &( "OS_SORT_LINK_UINT64_MAX" ) )) # UInt64  |-> ((Z.lxor 2 64) - 1 ))))
  F.

End NamedFunctionSpecs.
