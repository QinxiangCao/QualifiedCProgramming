From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.Applications_human.LiteOS Require Export GetSortLinkNextExpireTime_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.glob_vars_and_defs.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.Los_Verify_State_def.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.sortlink.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.dll.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.tick_backup.
Module Export ProgramPredicates := GetSortLinkNextExpireTime_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module GetSortLinkNextExpireTime.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutSortLinkAttribute : @RecordLayoutSortLinkAttribute CEnv GetSortLinkNextExpireTime_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutSortLinkList : @RecordLayoutSortLinkList CEnv GetSortLinkNextExpireTime_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutLOS_DL_LIST : @RecordLayoutLOS_DL_LIST CEnv GetSortLinkNextExpireTime_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "SortLinkAttribute"; u64; u64], u64)%ctype :=
  fun F =>
ALL A : Type,
ALL (storeA: (Z -> (A -> Assertion))),
ALL (l: (@list (@DL_Node (@sortedLinkNode A)))),
HoareFun ([ * struct "SortLinkAttribute"; u64; u64], u64)%ctype
  (fun '((_ as sortHead), ((_ as startTime), (_ as tickPrecision))) =>
  (“ ((startTime + tickPrecision ) <= ULLONG_MAX) ”
  &&  “ (startTime >= 0) ”
  &&  “ (startTime <= ULLONG_MAX) ”
  &&  “ (tickPrecision >= 0) ”
  &&  “ (tickPrecision <= ULLONG_MAX) ”
  &&  ((@store_sorted_dll A) storeA &(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink") l )
  **  ((( &( "OS_SORT_LINK_UINT64_MAX" ) )) # UInt64  |-> ((2^64) - 1 ))))
  (fun '((_ as sortHead), ((_ as startTime), (_ as tickPrecision))) retval =>
  (“ (retval = ((@getFirstNodeExpireTime A) (l) (startTime) (tickPrecision))) ”
  &&  ((@store_sorted_dll A) storeA &(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink") l )
  **  ((( &( "OS_SORT_LINK_UINT64_MAX" ) )) # UInt64  |-> ((2^64) - 1 ))))
  F.
End WithCEnv.
End GetSortLinkNextExpireTime.
Module LOS_ListEmpty.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutSortLinkAttribute : @RecordLayoutSortLinkAttribute CEnv GetSortLinkNextExpireTime_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutSortLinkList : @RecordLayoutSortLinkList CEnv GetSortLinkNextExpireTime_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutLOS_DL_LIST : @RecordLayoutLOS_DL_LIST CEnv GetSortLinkNextExpireTime_c_program.ProgramArch.pointer_model}.
Definition getfirstSpec : naive_C_Rules.Spec ([ * struct "LOS_DL_LIST"], i32)%ctype :=
  fun F =>
ALL A : Type,
ALL (storeA: (Z -> (A -> Assertion))),
ALL (l: (@list (@DL_Node A))),
HoareFun ([ * struct "LOS_DL_LIST"], i32)%ctype
  (fun node =>
  (((@store_dll A) storeA node l )))
  (fun node retval =>
(orp
  (“ (l = (@nil (@DL_Node A))) ”
  &&  “ (retval = 1) ”
  &&  ((@store_dll A) storeA node l ))
  (EX (a: (@DL_Node A))  (l1: (@list (@DL_Node A))) ,
  “ (l <> (@nil (@DL_Node A))) ”
  &&  “ (retval = 0) ”
  &&  “ (l = ((@cons (@DL_Node A)) (a) (l1))) ”
  &&  ((@store_dll A) storeA node ((@cons (@DL_Node A)) (a) (l1)) ))))
  F.
Definition highSpec : naive_C_Rules.Spec ([ * struct "LOS_DL_LIST"], i32)%ctype :=
  fun F =>
ALL A : Type,
ALL (storeA: (Z -> (A -> Assertion))),
ALL (l: (@list (@DL_Node A))),
HoareFun ([ * struct "LOS_DL_LIST"], i32)%ctype
  (fun node =>
  (((@store_dll A) storeA node l )))
  (fun node retval =>
(orp
  (“ (l <> (@nil (@DL_Node A))) ”
  &&  “ (retval = 0) ”
  &&  ((@store_dll A) storeA node l ))
  (“ (l = (@nil (@DL_Node A))) ”
  &&  “ (retval = 1) ”
  &&  ((@store_dll A) storeA node l ))))
  F.
End WithCEnv.
End LOS_ListEmpty.
Module LOS_DL_LIST_ENTRY.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutSortLinkAttribute : @RecordLayoutSortLinkAttribute CEnv GetSortLinkNextExpireTime_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutSortLinkList : @RecordLayoutSortLinkList CEnv GetSortLinkNextExpireTime_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutLOS_DL_LIST : @RecordLayoutLOS_DL_LIST CEnv GetSortLinkNextExpireTime_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "LOS_DL_LIST"],  * struct "SortLinkList")%ctype :=
  fun F =>
HoareFun ([ * struct "LOS_DL_LIST"],  * struct "SortLinkList")%ctype
  (fun item =>
  (TT && emp ))
  (fun item retval =>
  (“ (&(((RE_const (retval) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode") = item) ”
  &&  emp))
  F.
End WithCEnv.
End LOS_DL_LIST_ENTRY.
End Specs.

Module FnPtrSpec.
Module GetSortLinkNextExpireTime.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutSortLinkAttribute : @RecordLayoutSortLinkAttribute CEnv GetSortLinkNextExpireTime_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutSortLinkList : @RecordLayoutSortLinkList CEnv GetSortLinkNextExpireTime_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutLOS_DL_LIST : @RecordLayoutLOS_DL_LIST CEnv GetSortLinkNextExpireTime_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "GetSortLinkNextExpireTime" ) ) Specs.GetSortLinkNextExpireTime.default.
End WithCEnv.
End GetSortLinkNextExpireTime.
Module LOS_ListEmpty.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutSortLinkAttribute : @RecordLayoutSortLinkAttribute CEnv GetSortLinkNextExpireTime_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutSortLinkList : @RecordLayoutSortLinkList CEnv GetSortLinkNextExpireTime_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutLOS_DL_LIST : @RecordLayoutLOS_DL_LIST CEnv GetSortLinkNextExpireTime_c_program.ProgramArch.pointer_model}.
Definition getfirstSpec : Assertion :=
  func_ptr_spec ( &( "LOS_ListEmpty" ) ) Specs.LOS_ListEmpty.getfirstSpec.
Definition highSpec : Assertion :=
  func_ptr_spec ( &( "LOS_ListEmpty" ) ) Specs.LOS_ListEmpty.highSpec.
End WithCEnv.
End LOS_ListEmpty.
Module LOS_DL_LIST_ENTRY.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutSortLinkAttribute : @RecordLayoutSortLinkAttribute CEnv GetSortLinkNextExpireTime_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutSortLinkList : @RecordLayoutSortLinkList CEnv GetSortLinkNextExpireTime_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutLOS_DL_LIST : @RecordLayoutLOS_DL_LIST CEnv GetSortLinkNextExpireTime_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "LOS_DL_LIST_ENTRY" ) ) Specs.LOS_DL_LIST_ENTRY.default.
End WithCEnv.
End LOS_DL_LIST_ENTRY.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutSortLinkAttribute : @RecordLayoutSortLinkAttribute CEnv GetSortLinkNextExpireTime_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutSortLinkList : @RecordLayoutSortLinkList CEnv GetSortLinkNextExpireTime_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutLOS_DL_LIST : @RecordLayoutLOS_DL_LIST CEnv GetSortLinkNextExpireTime_c_program.ProgramArch.pointer_model}.
Definition LOS_ListEmpty_sig : FuncSig := ([ * struct "LOS_DL_LIST"], i32)%ctype.

Definition LOS_ListEmpty_getfirstSpec : naive_C_Rules.Spec LOS_ListEmpty_sig :=
  fun F =>
ALL A : Type,
ALL (storeA: (Z -> (A -> Assertion))),
ALL (l: (@list (@DL_Node A))),
HoareFun ([ * struct "LOS_DL_LIST"], i32)%ctype
  (fun node =>
  (((@store_dll A) storeA node l )))
  (fun node retval =>
(orp
  (“ (l = (@nil (@DL_Node A))) ”
  &&  “ (retval = 1) ”
  &&  ((@store_dll A) storeA node l ))
  (EX (a: (@DL_Node A))  (l1: (@list (@DL_Node A))) ,
  “ (l <> (@nil (@DL_Node A))) ”
  &&  “ (retval = 0) ”
  &&  “ (l = ((@cons (@DL_Node A)) (a) (l1))) ”
  &&  ((@store_dll A) storeA node ((@cons (@DL_Node A)) (a) (l1)) ))))
  F.

Definition LOS_ListEmpty_highSpec : naive_C_Rules.Spec LOS_ListEmpty_sig :=
  fun F =>
ALL A : Type,
ALL (storeA: (Z -> (A -> Assertion))),
ALL (l: (@list (@DL_Node A))),
HoareFun ([ * struct "LOS_DL_LIST"], i32)%ctype
  (fun node =>
  (((@store_dll A) storeA node l )))
  (fun node retval =>
(orp
  (“ (l <> (@nil (@DL_Node A))) ”
  &&  “ (retval = 0) ”
  &&  ((@store_dll A) storeA node l ))
  (“ (l = (@nil (@DL_Node A))) ”
  &&  “ (retval = 1) ”
  &&  ((@store_dll A) storeA node l ))))
  F.

End NamedFunctionSpecs.
