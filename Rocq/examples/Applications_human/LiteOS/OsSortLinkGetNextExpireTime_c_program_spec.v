From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.Applications_human.LiteOS Require Export OsSortLinkGetNextExpireTime_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.glob_vars_and_defs.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.Los_Verify_State_def.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.sortlink.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.dll.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.tick_backup.
Module Export ProgramPredicates := OsSortLinkGetNextExpireTime_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module OsSortLinkGetNextExpireTime.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutCORE_TIM_TYPE : @RecordLayoutCORE_TIM_TYPE CEnv OsSortLinkGetNextExpireTime_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutArchTickTimer : @RecordLayoutArchTickTimer CEnv OsSortLinkGetNextExpireTime_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutSortLinkAttribute : @RecordLayoutSortLinkAttribute CEnv OsSortLinkGetNextExpireTime_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutSortLinkList : @RecordLayoutSortLinkList CEnv OsSortLinkGetNextExpireTime_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutLOS_DL_LIST : @RecordLayoutLOS_DL_LIST CEnv OsSortLinkGetNextExpireTime_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "SortLinkAttribute"], u64)%ctype :=
  fun F =>
ALL A : Type,
ALL (storeA: (Z -> (A -> Assertion))),
ALL (l: (@list (@DL_Node (@sortedLinkNode A)))),
ALL (ts: tickState),
ALL (att: archTickTimer),
ALL (SysTick: Z),
HoareFun ([ * struct "SortLinkAttribute"], u64)%ctype
  (fun sortLinkHead =>
  (“ (SysTick <> 0) ”
  &&  “ (( &( "g_archTickTimer" ) ) <> 0) ”
  &&  ((@store_sorted_dll A) storeA &(((RE_const (sortLinkHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink") l )
  **  ((( &( "SysTick" ) )) # Ptr  |-> SysTick)
  **  (storeTick ( &( "g_archTickTimer" ) ) SysTick ts att )))
  (fun sortLinkHead retval =>
(orp
  (EX (SysTick_2: Z) ,
  “ (SysTick_2 <> 0) ”
  &&  “ (( &( "g_archTickTimer" ) ) <> 0) ”
  &&  “ (l <> (@nil (@DL_Node (@sortedLinkNode A)))) ”
  &&  “ (((@getFirstNodeResponseTime A) (l)) > (tick_getcycle_ret (ts))) ”
  &&  “ (retval = (((@getFirstNodeResponseTime A) (l)) - (tick_getcycle_ret (ts)) )) ”
  &&  ((( &( "SysTick" ) )) # Ptr  |-> SysTick_2)
  **  ((@store_sorted_dll A) storeA &(((RE_const (sortLinkHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink") l )
  **  (storeTick ( &( "g_archTickTimer" ) ) SysTick_2 (timebase_turnover (ts)) att ))
(orp
  (EX (SysTick_3: Z) ,
  “ (SysTick_3 <> 0) ”
  &&  “ (( &( "g_archTickTimer" ) ) <> 0) ”
  &&  “ (l <> (@nil (@DL_Node (@sortedLinkNode A)))) ”
  &&  “ (((@getFirstNodeResponseTime A) (l)) <= (tick_getcycle_ret (ts))) ”
  &&  “ (retval = 0) ”
  &&  ((( &( "SysTick" ) )) # Ptr  |-> SysTick_3)
  **  ((@store_sorted_dll A) storeA &(((RE_const (sortLinkHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink") l )
  **  (storeTick ( &( "g_archTickTimer" ) ) SysTick_3 (timebase_turnover (ts)) att ))
  (EX (SysTick_4: Z) ,
  “ (SysTick_4 <> 0) ”
  &&  “ (( &( "g_archTickTimer" ) ) <> 0) ”
  &&  “ (l = (@nil (@DL_Node (@sortedLinkNode A)))) ”
  &&  “ (retval = 0) ”
  &&  ((( &( "SysTick" ) )) # Ptr  |-> SysTick_4)
  **  ((@store_sorted_dll A) storeA &(((RE_const (sortLinkHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink") l )
  **  (storeTick ( &( "g_archTickTimer" ) ) SysTick_4 ts att )))))
  F.
End WithCEnv.
End OsSortLinkGetNextExpireTime.
Module OsSortLinkGetTargetExpireTime.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutCORE_TIM_TYPE : @RecordLayoutCORE_TIM_TYPE CEnv OsSortLinkGetNextExpireTime_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutArchTickTimer : @RecordLayoutArchTickTimer CEnv OsSortLinkGetNextExpireTime_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutSortLinkAttribute : @RecordLayoutSortLinkAttribute CEnv OsSortLinkGetNextExpireTime_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutSortLinkList : @RecordLayoutSortLinkList CEnv OsSortLinkGetNextExpireTime_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutLOS_DL_LIST : @RecordLayoutLOS_DL_LIST CEnv OsSortLinkGetNextExpireTime_c_program.ProgramArch.pointer_model}.
Definition lSpec : naive_C_Rules.Spec ([u64;  * struct "SortLinkList"], u64)%ctype :=
  fun F =>
ALL A : Type,
ALL (storeA: (Z -> (A -> Assertion))),
ALL (x: Z),
ALL (l: (@list (@DL_Node (@sortedLinkNode A)))),
HoareFun ([u64;  * struct "SortLinkList"], u64)%ctype
  (fun '((_ as currTime), (_ as targetSortList)) =>
  (EX (x_pstNext: Z) ,
  “ (x_pstNext = &(((RE_const (targetSortList) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode")) ”
  &&  “ (l <> (@nil (@DL_Node (@sortedLinkNode A)))) ”
  &&  ((@dllseg_shift_rev (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) &(((RE_const (targetSortList) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode") x l )
  **  ((&(((RE_const (x) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstNext")) # Ptr  |-> x_pstNext)))
  (fun '((_ as currTime), (_ as targetSortList)) retval =>
(orp
  (EX (x_pstNext_2: Z) ,
  “ (((@getFirstNodeResponseTime A) (l)) <= currTime) ”
  &&  “ (retval = 0) ”
  &&  “ (x_pstNext_2 = &(((RE_const (targetSortList) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode")) ”
  &&  ((@dllseg_shift_rev (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) &(((RE_const (targetSortList) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode") x l )
  **  ((&(((RE_const (x) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstNext")) # Ptr  |-> x_pstNext_2))
  (EX (x_pstNext_3: Z) ,
  “ (((@getFirstNodeResponseTime A) (l)) > currTime) ”
  &&  “ (retval = (((@getFirstNodeResponseTime A) (l)) - currTime )) ”
  &&  “ (x_pstNext_3 = &(((RE_const (targetSortList) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode")) ”
  &&  ((@dllseg_shift_rev (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) &(((RE_const (targetSortList) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode") x l )
  **  ((&(((RE_const (x) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstNext")) # Ptr  |-> x_pstNext_3))))
  F.
Definition highSpec : naive_C_Rules.Spec ([u64;  * struct "SortLinkList"], u64)%ctype :=
  fun F =>
ALL A : Type,
ALL (storeA: (Z -> (A -> Assertion))),
ALL (a: A),
ALL (t: Z),
HoareFun ([u64;  * struct "SortLinkList"], u64)%ctype
  (fun '((_ as currTime), (_ as targetSortList)) =>
  (((@storesortedLinkNode A) storeA &(((RE_const (targetSortList) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode") ((@mksortedLinkNode A) (a) (t)) )))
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
Module LOS_SysCycleGet.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutCORE_TIM_TYPE : @RecordLayoutCORE_TIM_TYPE CEnv OsSortLinkGetNextExpireTime_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutArchTickTimer : @RecordLayoutArchTickTimer CEnv OsSortLinkGetNextExpireTime_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutSortLinkAttribute : @RecordLayoutSortLinkAttribute CEnv OsSortLinkGetNextExpireTime_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutSortLinkList : @RecordLayoutSortLinkList CEnv OsSortLinkGetNextExpireTime_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutLOS_DL_LIST : @RecordLayoutLOS_DL_LIST CEnv OsSortLinkGetNextExpireTime_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([], u64)%ctype :=
  fun F =>
ALL (ts: tickState),
ALL (att: archTickTimer),
ALL (SysTick: Z),
HoareFun ([], u64)%ctype
  (fun _ =>
  (“ (SysTick <> 0) ”
  &&  “ (( &( "g_archTickTimer" ) ) <> 0) ”
  &&  ((( &( "SysTick" ) )) # Ptr  |-> SysTick)
  **  (storeTick ( &( "g_archTickTimer" ) ) SysTick ts att )))
  (fun _ retval =>
  (EX (SysTick_2: Z) ,
  “ (SysTick_2 <> 0) ”
  &&  “ (( &( "g_archTickTimer" ) ) <> 0) ”
  &&  “ (retval = (tick_getcycle_ret (ts))) ”
  &&  ((( &( "SysTick" ) )) # Ptr  |-> SysTick_2)
  **  (storeTick ( &( "g_archTickTimer" ) ) SysTick_2 (timebase_turnover (ts)) att )))
  F.
End WithCEnv.
End LOS_SysCycleGet.
Module OsGetCurrSchedTimeCycle.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutCORE_TIM_TYPE : @RecordLayoutCORE_TIM_TYPE CEnv OsSortLinkGetNextExpireTime_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutArchTickTimer : @RecordLayoutArchTickTimer CEnv OsSortLinkGetNextExpireTime_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutSortLinkAttribute : @RecordLayoutSortLinkAttribute CEnv OsSortLinkGetNextExpireTime_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutSortLinkList : @RecordLayoutSortLinkList CEnv OsSortLinkGetNextExpireTime_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutLOS_DL_LIST : @RecordLayoutLOS_DL_LIST CEnv OsSortLinkGetNextExpireTime_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([], u64)%ctype :=
  fun F =>
ALL (ts: tickState),
ALL (att: archTickTimer),
ALL (SysTick: Z),
HoareFun ([], u64)%ctype
  (fun _ =>
  (“ (SysTick <> 0) ”
  &&  “ (( &( "g_archTickTimer" ) ) <> 0) ”
  &&  ((( &( "SysTick" ) )) # Ptr  |-> SysTick)
  **  (storeTick ( &( "g_archTickTimer" ) ) SysTick ts att )))
  (fun _ retval =>
  (EX (SysTick_2: Z) ,
  “ (SysTick_2 <> 0) ”
  &&  “ (( &( "g_archTickTimer" ) ) <> 0) ”
  &&  “ (retval = (tick_getcycle_ret (ts))) ”
  &&  ((( &( "SysTick" ) )) # Ptr  |-> SysTick_2)
  **  (storeTick ( &( "g_archTickTimer" ) ) SysTick_2 (timebase_turnover (ts)) att )))
  F.
End WithCEnv.
End OsGetCurrSchedTimeCycle.
Module LOS_ListEmpty.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutCORE_TIM_TYPE : @RecordLayoutCORE_TIM_TYPE CEnv OsSortLinkGetNextExpireTime_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutArchTickTimer : @RecordLayoutArchTickTimer CEnv OsSortLinkGetNextExpireTime_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutSortLinkAttribute : @RecordLayoutSortLinkAttribute CEnv OsSortLinkGetNextExpireTime_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutSortLinkList : @RecordLayoutSortLinkList CEnv OsSortLinkGetNextExpireTime_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutLOS_DL_LIST : @RecordLayoutLOS_DL_LIST CEnv OsSortLinkGetNextExpireTime_c_program.ProgramArch.pointer_model}.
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
Context {layout_RecordLayoutCORE_TIM_TYPE : @RecordLayoutCORE_TIM_TYPE CEnv OsSortLinkGetNextExpireTime_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutArchTickTimer : @RecordLayoutArchTickTimer CEnv OsSortLinkGetNextExpireTime_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutSortLinkAttribute : @RecordLayoutSortLinkAttribute CEnv OsSortLinkGetNextExpireTime_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutSortLinkList : @RecordLayoutSortLinkList CEnv OsSortLinkGetNextExpireTime_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutLOS_DL_LIST : @RecordLayoutLOS_DL_LIST CEnv OsSortLinkGetNextExpireTime_c_program.ProgramArch.pointer_model}.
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
Module OsSortLinkGetNextExpireTime.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutCORE_TIM_TYPE : @RecordLayoutCORE_TIM_TYPE CEnv OsSortLinkGetNextExpireTime_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutArchTickTimer : @RecordLayoutArchTickTimer CEnv OsSortLinkGetNextExpireTime_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutSortLinkAttribute : @RecordLayoutSortLinkAttribute CEnv OsSortLinkGetNextExpireTime_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutSortLinkList : @RecordLayoutSortLinkList CEnv OsSortLinkGetNextExpireTime_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutLOS_DL_LIST : @RecordLayoutLOS_DL_LIST CEnv OsSortLinkGetNextExpireTime_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "OsSortLinkGetNextExpireTime" ) ) Specs.OsSortLinkGetNextExpireTime.default.
End WithCEnv.
End OsSortLinkGetNextExpireTime.
Module OsSortLinkGetTargetExpireTime.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutCORE_TIM_TYPE : @RecordLayoutCORE_TIM_TYPE CEnv OsSortLinkGetNextExpireTime_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutArchTickTimer : @RecordLayoutArchTickTimer CEnv OsSortLinkGetNextExpireTime_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutSortLinkAttribute : @RecordLayoutSortLinkAttribute CEnv OsSortLinkGetNextExpireTime_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutSortLinkList : @RecordLayoutSortLinkList CEnv OsSortLinkGetNextExpireTime_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutLOS_DL_LIST : @RecordLayoutLOS_DL_LIST CEnv OsSortLinkGetNextExpireTime_c_program.ProgramArch.pointer_model}.
Definition lSpec : Assertion :=
  func_ptr_spec ( &( "OsSortLinkGetTargetExpireTime" ) ) Specs.OsSortLinkGetTargetExpireTime.lSpec.
Definition highSpec : Assertion :=
  func_ptr_spec ( &( "OsSortLinkGetTargetExpireTime" ) ) Specs.OsSortLinkGetTargetExpireTime.highSpec.
End WithCEnv.
End OsSortLinkGetTargetExpireTime.
Module LOS_SysCycleGet.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutCORE_TIM_TYPE : @RecordLayoutCORE_TIM_TYPE CEnv OsSortLinkGetNextExpireTime_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutArchTickTimer : @RecordLayoutArchTickTimer CEnv OsSortLinkGetNextExpireTime_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutSortLinkAttribute : @RecordLayoutSortLinkAttribute CEnv OsSortLinkGetNextExpireTime_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutSortLinkList : @RecordLayoutSortLinkList CEnv OsSortLinkGetNextExpireTime_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutLOS_DL_LIST : @RecordLayoutLOS_DL_LIST CEnv OsSortLinkGetNextExpireTime_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "LOS_SysCycleGet" ) ) Specs.LOS_SysCycleGet.default.
End WithCEnv.
End LOS_SysCycleGet.
Module OsGetCurrSchedTimeCycle.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutCORE_TIM_TYPE : @RecordLayoutCORE_TIM_TYPE CEnv OsSortLinkGetNextExpireTime_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutArchTickTimer : @RecordLayoutArchTickTimer CEnv OsSortLinkGetNextExpireTime_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutSortLinkAttribute : @RecordLayoutSortLinkAttribute CEnv OsSortLinkGetNextExpireTime_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutSortLinkList : @RecordLayoutSortLinkList CEnv OsSortLinkGetNextExpireTime_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutLOS_DL_LIST : @RecordLayoutLOS_DL_LIST CEnv OsSortLinkGetNextExpireTime_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "OsGetCurrSchedTimeCycle" ) ) Specs.OsGetCurrSchedTimeCycle.default.
End WithCEnv.
End OsGetCurrSchedTimeCycle.
Module LOS_ListEmpty.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutCORE_TIM_TYPE : @RecordLayoutCORE_TIM_TYPE CEnv OsSortLinkGetNextExpireTime_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutArchTickTimer : @RecordLayoutArchTickTimer CEnv OsSortLinkGetNextExpireTime_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutSortLinkAttribute : @RecordLayoutSortLinkAttribute CEnv OsSortLinkGetNextExpireTime_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutSortLinkList : @RecordLayoutSortLinkList CEnv OsSortLinkGetNextExpireTime_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutLOS_DL_LIST : @RecordLayoutLOS_DL_LIST CEnv OsSortLinkGetNextExpireTime_c_program.ProgramArch.pointer_model}.
Definition getfirstSpec : Assertion :=
  func_ptr_spec ( &( "LOS_ListEmpty" ) ) Specs.LOS_ListEmpty.getfirstSpec.
Definition highSpec : Assertion :=
  func_ptr_spec ( &( "LOS_ListEmpty" ) ) Specs.LOS_ListEmpty.highSpec.
End WithCEnv.
End LOS_ListEmpty.
Module LOS_DL_LIST_ENTRY.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutCORE_TIM_TYPE : @RecordLayoutCORE_TIM_TYPE CEnv OsSortLinkGetNextExpireTime_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutArchTickTimer : @RecordLayoutArchTickTimer CEnv OsSortLinkGetNextExpireTime_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutSortLinkAttribute : @RecordLayoutSortLinkAttribute CEnv OsSortLinkGetNextExpireTime_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutSortLinkList : @RecordLayoutSortLinkList CEnv OsSortLinkGetNextExpireTime_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutLOS_DL_LIST : @RecordLayoutLOS_DL_LIST CEnv OsSortLinkGetNextExpireTime_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "LOS_DL_LIST_ENTRY" ) ) Specs.LOS_DL_LIST_ENTRY.default.
End WithCEnv.
End LOS_DL_LIST_ENTRY.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutCORE_TIM_TYPE : @RecordLayoutCORE_TIM_TYPE CEnv OsSortLinkGetNextExpireTime_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutArchTickTimer : @RecordLayoutArchTickTimer CEnv OsSortLinkGetNextExpireTime_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutSortLinkAttribute : @RecordLayoutSortLinkAttribute CEnv OsSortLinkGetNextExpireTime_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutSortLinkList : @RecordLayoutSortLinkList CEnv OsSortLinkGetNextExpireTime_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutLOS_DL_LIST : @RecordLayoutLOS_DL_LIST CEnv OsSortLinkGetNextExpireTime_c_program.ProgramArch.pointer_model}.
Definition OsSortLinkGetTargetExpireTime_sig : FuncSig := ([u64;  * struct "SortLinkList"], u64)%ctype.

Definition OsSortLinkGetTargetExpireTime_lSpec : naive_C_Rules.Spec OsSortLinkGetTargetExpireTime_sig :=
  fun F =>
ALL A : Type,
ALL (storeA: (Z -> (A -> Assertion))),
ALL (x: Z),
ALL (l: (@list (@DL_Node (@sortedLinkNode A)))),
HoareFun ([u64;  * struct "SortLinkList"], u64)%ctype
  (fun '((_ as currTime), (_ as targetSortList)) =>
  (EX (x_pstNext: Z) ,
  “ (x_pstNext = &(((RE_const (targetSortList) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode")) ”
  &&  “ (l <> (@nil (@DL_Node (@sortedLinkNode A)))) ”
  &&  ((@dllseg_shift_rev (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) &(((RE_const (targetSortList) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode") x l )
  **  ((&(((RE_const (x) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstNext")) # Ptr  |-> x_pstNext)))
  (fun '((_ as currTime), (_ as targetSortList)) retval =>
(orp
  (EX (x_pstNext_2: Z) ,
  “ (((@getFirstNodeResponseTime A) (l)) <= currTime) ”
  &&  “ (retval = 0) ”
  &&  “ (x_pstNext_2 = &(((RE_const (targetSortList) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode")) ”
  &&  ((@dllseg_shift_rev (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) &(((RE_const (targetSortList) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode") x l )
  **  ((&(((RE_const (x) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstNext")) # Ptr  |-> x_pstNext_2))
  (EX (x_pstNext_3: Z) ,
  “ (((@getFirstNodeResponseTime A) (l)) > currTime) ”
  &&  “ (retval = (((@getFirstNodeResponseTime A) (l)) - currTime )) ”
  &&  “ (x_pstNext_3 = &(((RE_const (targetSortList) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode")) ”
  &&  ((@dllseg_shift_rev (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) &(((RE_const (targetSortList) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode") x l )
  **  ((&(((RE_const (x) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstNext")) # Ptr  |-> x_pstNext_3))))
  F.

Definition OsSortLinkGetTargetExpireTime_highSpec : naive_C_Rules.Spec OsSortLinkGetTargetExpireTime_sig :=
  fun F =>
ALL A : Type,
ALL (storeA: (Z -> (A -> Assertion))),
ALL (a: A),
ALL (t: Z),
HoareFun ([u64;  * struct "SortLinkList"], u64)%ctype
  (fun '((_ as currTime), (_ as targetSortList)) =>
  (((@storesortedLinkNode A) storeA &(((RE_const (targetSortList) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode") ((@mksortedLinkNode A) (a) (t)) )))
  (fun '((_ as currTime), (_ as targetSortList)) retval =>
(orp
  (“ (currTime < t) ”
  &&  “ (retval = (t - currTime )) ”
  &&  ((@storesortedLinkNode A) storeA &(((RE_const (targetSortList) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode") ((@mksortedLinkNode A) (a) (t)) ))
  (“ (currTime >= t) ”
  &&  “ (retval = 0) ”
  &&  ((@storesortedLinkNode A) storeA &(((RE_const (targetSortList) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode") ((@mksortedLinkNode A) (a) (t)) ))))
  F.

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
