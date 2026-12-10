From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.glob_vars_and_defs.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.Los_Verify_State_def.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.sortlink.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.dll.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.tick_backup.
Local Open Scope sac.
From SimpleC.EE.Applications_human Require Import los_sortlink_strategy_goal.
From SimpleC.EE.Applications_human Require Import los_sortlink_strategy_proof.

Module Specs.
Module OsSortLinkGetNextExpireTime.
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
  &&  ((@store_sorted_dll A) storeA &((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink") l )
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
  **  ((@store_sorted_dll A) storeA &((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink") l )
  **  (storeTick ( &( "g_archTickTimer" ) ) SysTick_2 (timebase_turnover (ts)) att ))
(orp
  (EX (SysTick_3: Z) ,
  “ (SysTick_3 <> 0) ”
  &&  “ (( &( "g_archTickTimer" ) ) <> 0) ”
  &&  “ (l <> (@nil (@DL_Node (@sortedLinkNode A)))) ”
  &&  “ (((@getFirstNodeResponseTime A) (l)) <= (tick_getcycle_ret (ts))) ”
  &&  “ (retval = 0) ”
  &&  ((( &( "SysTick" ) )) # Ptr  |-> SysTick_3)
  **  ((@store_sorted_dll A) storeA &((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink") l )
  **  (storeTick ( &( "g_archTickTimer" ) ) SysTick_3 (timebase_turnover (ts)) att ))
  (EX (SysTick_4: Z) ,
  “ (SysTick_4 <> 0) ”
  &&  “ (( &( "g_archTickTimer" ) ) <> 0) ”
  &&  “ (l = (@nil (@DL_Node (@sortedLinkNode A)))) ”
  &&  “ (retval = 0) ”
  &&  ((( &( "SysTick" ) )) # Ptr  |-> SysTick_4)
  **  ((@store_sorted_dll A) storeA &((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink") l )
  **  (storeTick ( &( "g_archTickTimer" ) ) SysTick_4 ts att )))))
  F.
End OsSortLinkGetNextExpireTime.
Module OsSortLinkGetTargetExpireTime.
Definition lSpec : naive_C_Rules.Spec ([u64;  * struct "SortLinkList"], u64)%ctype :=
  fun F =>
ALL A : Type,
ALL (storeA: (Z -> (A -> Assertion))),
ALL (x: Z),
ALL (l: (@list (@DL_Node (@sortedLinkNode A)))),
HoareFun ([u64;  * struct "SortLinkList"], u64)%ctype
  (fun '((_ as currTime), (_ as targetSortList)) =>
  (EX (x_pstNext: Z) ,
  “ (x_pstNext = &((targetSortList)  # "SortLinkList" ->ₛ "sortLinkNode")) ”
  &&  “ (l <> (@nil (@DL_Node (@sortedLinkNode A)))) ”
  &&  ((@dllseg_shift_rev (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) &((targetSortList)  # "SortLinkList" ->ₛ "sortLinkNode") x l )
  **  ((&((x)  # "LOS_DL_LIST" ->ₛ "pstNext")) # Ptr  |-> x_pstNext)))
  (fun '((_ as currTime), (_ as targetSortList)) retval =>
(orp
  (EX (x_pstNext_2: Z) ,
  “ (((@getFirstNodeResponseTime A) (l)) <= currTime) ”
  &&  “ (retval = 0) ”
  &&  “ (x_pstNext_2 = &((targetSortList)  # "SortLinkList" ->ₛ "sortLinkNode")) ”
  &&  ((@dllseg_shift_rev (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) &((targetSortList)  # "SortLinkList" ->ₛ "sortLinkNode") x l )
  **  ((&((x)  # "LOS_DL_LIST" ->ₛ "pstNext")) # Ptr  |-> x_pstNext_2))
  (EX (x_pstNext_3: Z) ,
  “ (((@getFirstNodeResponseTime A) (l)) > currTime) ”
  &&  “ (retval = (((@getFirstNodeResponseTime A) (l)) - currTime )) ”
  &&  “ (x_pstNext_3 = &((targetSortList)  # "SortLinkList" ->ₛ "sortLinkNode")) ”
  &&  ((@dllseg_shift_rev (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) &((targetSortList)  # "SortLinkList" ->ₛ "sortLinkNode") x l )
  **  ((&((x)  # "LOS_DL_LIST" ->ₛ "pstNext")) # Ptr  |-> x_pstNext_3))))
  F.
Definition highSpec : naive_C_Rules.Spec ([u64;  * struct "SortLinkList"], u64)%ctype :=
  fun F =>
ALL A : Type,
ALL (storeA: (Z -> (A -> Assertion))),
ALL (a: A),
ALL (t: Z),
HoareFun ([u64;  * struct "SortLinkList"], u64)%ctype
  (fun '((_ as currTime), (_ as targetSortList)) =>
  (((@storesortedLinkNode A) storeA &((targetSortList)  # "SortLinkList" ->ₛ "sortLinkNode") ((@mksortedLinkNode A) (a) (t)) )))
  (fun '((_ as currTime), (_ as targetSortList)) retval =>
(orp
  (“ (currTime < t) ”
  &&  “ (retval = (t - currTime )) ”
  &&  ((@storesortedLinkNode A) storeA &((targetSortList)  # "SortLinkList" ->ₛ "sortLinkNode") ((@mksortedLinkNode A) (a) (t)) ))
  (“ (currTime >= t) ”
  &&  “ (retval = 0) ”
  &&  ((@storesortedLinkNode A) storeA &((targetSortList)  # "SortLinkList" ->ₛ "sortLinkNode") ((@mksortedLinkNode A) (a) (t)) ))))
  F.
End OsSortLinkGetTargetExpireTime.
Module LOS_SysCycleGet.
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
End LOS_SysCycleGet.
Module OsGetCurrSchedTimeCycle.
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
End OsGetCurrSchedTimeCycle.
Module LOS_ListEmpty.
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
End LOS_ListEmpty.
Module LOS_DL_LIST_ENTRY.
Definition default : naive_C_Rules.Spec ([ * struct "LOS_DL_LIST"],  * struct "SortLinkList")%ctype :=
  fun F =>
HoareFun ([ * struct "LOS_DL_LIST"],  * struct "SortLinkList")%ctype
  (fun item =>
  (TT && emp ))
  (fun item retval =>
  (“ (&((retval)  # "SortLinkList" ->ₛ "sortLinkNode") = item) ”
  &&  emp))
  F.
End LOS_DL_LIST_ENTRY.
End Specs.

Module FnPtrSpec.
Module OsSortLinkGetNextExpireTime.
Definition default : Assertion :=
  func_ptr_spec ( &( "OsSortLinkGetNextExpireTime" ) ) Specs.OsSortLinkGetNextExpireTime.default.
End OsSortLinkGetNextExpireTime.
Module OsSortLinkGetTargetExpireTime.
Definition lSpec : Assertion :=
  func_ptr_spec ( &( "OsSortLinkGetTargetExpireTime" ) ) Specs.OsSortLinkGetTargetExpireTime.lSpec.
Definition highSpec : Assertion :=
  func_ptr_spec ( &( "OsSortLinkGetTargetExpireTime" ) ) Specs.OsSortLinkGetTargetExpireTime.highSpec.
End OsSortLinkGetTargetExpireTime.
Module LOS_SysCycleGet.
Definition default : Assertion :=
  func_ptr_spec ( &( "LOS_SysCycleGet" ) ) Specs.LOS_SysCycleGet.default.
End LOS_SysCycleGet.
Module OsGetCurrSchedTimeCycle.
Definition default : Assertion :=
  func_ptr_spec ( &( "OsGetCurrSchedTimeCycle" ) ) Specs.OsGetCurrSchedTimeCycle.default.
End OsGetCurrSchedTimeCycle.
Module LOS_ListEmpty.
Definition getfirstSpec : Assertion :=
  func_ptr_spec ( &( "LOS_ListEmpty" ) ) Specs.LOS_ListEmpty.getfirstSpec.
Definition highSpec : Assertion :=
  func_ptr_spec ( &( "LOS_ListEmpty" ) ) Specs.LOS_ListEmpty.highSpec.
End LOS_ListEmpty.
Module LOS_DL_LIST_ENTRY.
Definition default : Assertion :=
  func_ptr_spec ( &( "LOS_DL_LIST_ENTRY" ) ) Specs.LOS_DL_LIST_ENTRY.default.
End LOS_DL_LIST_ENTRY.
End FnPtrSpec.

(*----- Function OsSortLinkGetNextExpireTime -----*)

Definition OsSortLinkGetNextExpireTime_safety_wit_1 :=
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (l: (@list (@DL_Node (@sortedLinkNode A)))) (ts: tickState) (att: archTickTimer) (SysTick: Z) (sortLinkHead: Z) (retval: Z)  (PreH1 : (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) = (@nil (@DL_Node (@sortedLinkNode A))))) (PreH2 : (retval = 1)) (PreH3 : ((@increasingSortedNode A) l )) (PreH4 : (SysTick <> 0)) (PreH5 : (( &( "g_archTickTimer" ) ) <> 0)) (PreH6 : (retval = 0)),
  ((@store_dll (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) &((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink") ((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) )
  **  ((( &( "sortLinkHead" ) )) # Ptr  |-> sortLinkHead)
  **  ((( &( "list" ) )) # Ptr  |-> ((@obtian_first_pointer A) (&((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink")) (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)))))
  **  ((( &( "head" ) )) # Ptr  |-> &((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink"))
  **  ((( &( "SysTick" ) )) # Ptr  |-> SysTick)
  **  (storeTick ( &( "g_archTickTimer" ) ) SysTick ts att )
|--
  “ False ”
.

Definition OsSortLinkGetNextExpireTime_safety_wit_2 :=
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (l: (@list (@DL_Node (@sortedLinkNode A)))) (ts: tickState) (att: archTickTimer) (SysTick: Z) (sortLinkHead: Z) (retval: Z) (a: (@DL_Node (@sortedLinkNode A))) (l1: (@list (@DL_Node (@sortedLinkNode A))))  (PreH1 : (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) <> (@nil (@DL_Node (@sortedLinkNode A))))) (PreH2 : (retval = 0)) (PreH3 : (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) = ((@cons (@DL_Node (@sortedLinkNode A))) (a) (l1)))) (PreH4 : ((@increasingSortedNode A) l )) (PreH5 : (SysTick <> 0)) (PreH6 : (( &( "g_archTickTimer" ) ) <> 0)) (PreH7 : (retval <> 0)),
  ((@store_dll (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) &((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink") ((@cons (@DL_Node (@sortedLinkNode A))) (a) (l1)) )
  **  ((( &( "sortLinkHead" ) )) # Ptr  |-> sortLinkHead)
  **  ((( &( "list" ) )) # Ptr  |-> ((@obtian_first_pointer A) (&((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink")) (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)))))
  **  ((( &( "head" ) )) # Ptr  |-> &((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink"))
  **  ((( &( "SysTick" ) )) # Ptr  |-> SysTick)
  **  (storeTick ( &( "g_archTickTimer" ) ) SysTick ts att )
|--
  “ False ”
.

Definition OsSortLinkGetNextExpireTime_safety_wit_3 :=
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (l: (@list (@DL_Node (@sortedLinkNode A)))) (ts: tickState) (att: archTickTimer) (SysTick: Z) (sortLinkHead: Z) (retval: Z)  (PreH1 : (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) = (@nil (@DL_Node (@sortedLinkNode A))))) (PreH2 : (retval = 1)) (PreH3 : ((@increasingSortedNode A) l )) (PreH4 : (SysTick <> 0)) (PreH5 : (( &( "g_archTickTimer" ) ) <> 0)) (PreH6 : (retval <> 0)),
  ((@store_dll (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) &((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink") ((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) )
  **  ((( &( "sortLinkHead" ) )) # Ptr  |-> sortLinkHead)
  **  ((( &( "list" ) )) # Ptr  |-> ((@obtian_first_pointer A) (&((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink")) (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)))))
  **  ((( &( "head" ) )) # Ptr  |-> &((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink"))
  **  ((( &( "SysTick" ) )) # Ptr  |-> SysTick)
  **  (storeTick ( &( "g_archTickTimer" ) ) SysTick ts att )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition OsSortLinkGetNextExpireTime_entail_wit_1 :=
(
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (l: (@list (@DL_Node (@sortedLinkNode A)))) (ts: tickState) (att: archTickTimer) (SysTick: Z) (sortLinkHead: Z) (h: Z) (pt: Z)  (PreH1 : ((@increasingSortedNode A) l )) (PreH2 : (SysTick <> 0)) (PreH3 : (( &( "g_archTickTimer" ) ) <> 0)),
  ((( &( "list" ) )) # Ptr  |-> h)
  **  ((&((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink" .ₛ "pstNext")) # Ptr  |-> h)
  **  ((&((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink" .ₛ "pstPrev")) # Ptr  |-> pt)
  **  ((@dllseg (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) h &((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink") &((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink") pt ((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) )
  **  ((( &( "SysTick" ) )) # Ptr  |-> SysTick)
  **  (storeTick ( &( "g_archTickTimer" ) ) SysTick ts att )
|--
  “ (((@obtian_first_pointer A) (&((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink")) (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)))) = ((@obtian_first_pointer A) (&((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink")) (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l))))) ”
  &&  “ ((@increasingSortedNode A) l ) ”
  &&  “ (SysTick <> 0) ”
  &&  “ (( &( "g_archTickTimer" ) ) <> 0) ”
  &&  ((( &( "list" ) )) # Ptr  |-> ((@obtian_first_pointer A) (&((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink")) (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)))))
  **  ((&((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink" .ₛ "pstNext")) # Ptr  |-> h)
  **  ((&((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink" .ₛ "pstPrev")) # Ptr  |-> pt)
  **  ((@dllseg (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) h &((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink") &((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink") pt ((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) )
  **  ((( &( "SysTick" ) )) # Ptr  |-> SysTick)
  **  (storeTick ( &( "g_archTickTimer" ) ) SysTick ts att )
) \/
(
forall (A: Type) (l: (@list (@DL_Node (@sortedLinkNode A)))) (ts: tickState) (att: archTickTimer) (SysTick: Z) (sortLinkHead: Z) (h: Z)  (PreH1 : ((@increasingSortedNode A) l )) (PreH2 : (SysTick <> 0)) (PreH3 : (( &( "g_archTickTimer" ) ) <> 0)),
  TT && emp 
|--
  “ (h = ((@obtian_first_pointer A) (&((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink")) (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l))))) ”
  &&  emp
).

Definition OsSortLinkGetNextExpireTime_entail_wit_1_split_goal_1 :=
forall (A: Type) (l: (@list (@DL_Node (@sortedLinkNode A)))) (ts: tickState) (att: archTickTimer) (SysTick: Z) (sortLinkHead: Z) (h: Z)  (PreH1 : ((@increasingSortedNode A) l )) (PreH2 : (SysTick <> 0)) (PreH3 : (( &( "g_archTickTimer" ) ) <> 0)),
  (h = ((@obtian_first_pointer A) (&((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink")) (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)))))
.

Definition OsSortLinkGetNextExpireTime_entail_wit_2_1 :=
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (l: (@list (@DL_Node (@sortedLinkNode A)))) (ts: tickState) (att: archTickTimer) (SysTick: Z) (sortLinkHead: Z) (retval: Z)  (PreH1 : (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) = (@nil (@DL_Node (@sortedLinkNode A))))) (PreH2 : (retval = 1)) (PreH3 : ((@increasingSortedNode A) l )) (PreH4 : (SysTick <> 0)) (PreH5 : (( &( "g_archTickTimer" ) ) <> 0)) (PreH6 : (retval = 0)),
  ((@store_dll (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) &((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink") ((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) )
  **  ((( &( "SysTick" ) )) # Ptr  |-> SysTick)
  **  (storeTick ( &( "g_archTickTimer" ) ) SysTick ts att )
|--
  EX (a: (@DL_Node (@sortedLinkNode A)))  (l1: (@list (@DL_Node (@sortedLinkNode A)))) ,
  “ (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) <> (@nil (@DL_Node (@sortedLinkNode A)))) ”
  &&  “ (retval = 0) ”
  &&  “ (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) = ((@cons (@DL_Node (@sortedLinkNode A))) (a) (l1))) ”
  &&  “ ((@increasingSortedNode A) l ) ”
  &&  “ (SysTick <> 0) ”
  &&  “ (( &( "g_archTickTimer" ) ) <> 0) ”
  &&  “ (retval = 0) ”
  &&  ((@store_dll (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) &((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink") ((@cons (@DL_Node (@sortedLinkNode A))) (a) (l1)) )
  **  ((( &( "SysTick" ) )) # Ptr  |-> SysTick)
  **  (storeTick ( &( "g_archTickTimer" ) ) SysTick ts att )
.

Definition OsSortLinkGetNextExpireTime_entail_wit_2_2 :=
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (l: (@list (@DL_Node (@sortedLinkNode A)))) (ts: tickState) (att: archTickTimer) (SysTick: Z) (sortLinkHead: Z) (retval: Z) (a: (@DL_Node (@sortedLinkNode A))) (l1: (@list (@DL_Node (@sortedLinkNode A))))  (PreH1 : (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) <> (@nil (@DL_Node (@sortedLinkNode A))))) (PreH2 : (retval = 0)) (PreH3 : (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) = ((@cons (@DL_Node (@sortedLinkNode A))) (a) (l1)))) (PreH4 : ((@increasingSortedNode A) l )) (PreH5 : (SysTick <> 0)) (PreH6 : (( &( "g_archTickTimer" ) ) <> 0)) (PreH7 : (retval = 0)),
  ((@store_dll (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) &((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink") ((@cons (@DL_Node (@sortedLinkNode A))) (a) (l1)) )
  **  ((( &( "SysTick" ) )) # Ptr  |-> SysTick)
  **  (storeTick ( &( "g_archTickTimer" ) ) SysTick ts att )
|--
  “ (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) <> (@nil (@DL_Node (@sortedLinkNode A)))) ”
  &&  “ (retval = 0) ”
  &&  “ (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) = ((@cons (@DL_Node (@sortedLinkNode A))) (a) (l1))) ”
  &&  “ ((@increasingSortedNode A) l ) ”
  &&  “ (SysTick <> 0) ”
  &&  “ (( &( "g_archTickTimer" ) ) <> 0) ”
  &&  “ (retval = 0) ”
  &&  ((@store_dll (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) &((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink") ((@cons (@DL_Node (@sortedLinkNode A))) (a) (l1)) )
  **  ((( &( "SysTick" ) )) # Ptr  |-> SysTick)
  **  (storeTick ( &( "g_archTickTimer" ) ) SysTick ts att )
.

Definition OsSortLinkGetNextExpireTime_entail_wit_3_1 :=
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (l: (@list (@DL_Node (@sortedLinkNode A)))) (ts: tickState) (att: archTickTimer) (SysTick: Z) (sortLinkHead: Z) (retval: Z)  (PreH1 : (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) = (@nil (@DL_Node (@sortedLinkNode A))))) (PreH2 : (retval = 1)) (PreH3 : ((@increasingSortedNode A) l )) (PreH4 : (SysTick <> 0)) (PreH5 : (( &( "g_archTickTimer" ) ) <> 0)) (PreH6 : (retval <> 0)),
  ((@store_dll (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) &((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink") ((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) )
  **  ((( &( "SysTick" ) )) # Ptr  |-> SysTick)
  **  (storeTick ( &( "g_archTickTimer" ) ) SysTick ts att )
|--
  “ (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) = (@nil (@DL_Node (@sortedLinkNode A)))) ”
  &&  “ (retval = 1) ”
  &&  “ ((@increasingSortedNode A) l ) ”
  &&  “ (SysTick <> 0) ”
  &&  “ (( &( "g_archTickTimer" ) ) <> 0) ”
  &&  “ (retval <> 0) ”
  &&  ((@store_dll (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) &((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink") ((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) )
  **  ((( &( "SysTick" ) )) # Ptr  |-> SysTick)
  **  (storeTick ( &( "g_archTickTimer" ) ) SysTick ts att )
.

Definition OsSortLinkGetNextExpireTime_entail_wit_3_2 :=
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (l: (@list (@DL_Node (@sortedLinkNode A)))) (ts: tickState) (att: archTickTimer) (SysTick: Z) (sortLinkHead: Z) (retval: Z) (a: (@DL_Node (@sortedLinkNode A))) (l1: (@list (@DL_Node (@sortedLinkNode A))))  (PreH1 : (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) <> (@nil (@DL_Node (@sortedLinkNode A))))) (PreH2 : (retval = 0)) (PreH3 : (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) = ((@cons (@DL_Node (@sortedLinkNode A))) (a) (l1)))) (PreH4 : ((@increasingSortedNode A) l )) (PreH5 : (SysTick <> 0)) (PreH6 : (( &( "g_archTickTimer" ) ) <> 0)) (PreH7 : (retval <> 0)),
  ((@store_dll (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) &((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink") ((@cons (@DL_Node (@sortedLinkNode A))) (a) (l1)) )
  **  ((( &( "SysTick" ) )) # Ptr  |-> SysTick)
  **  (storeTick ( &( "g_archTickTimer" ) ) SysTick ts att )
|--
  “ (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) = (@nil (@DL_Node (@sortedLinkNode A)))) ”
  &&  “ (retval = 1) ”
  &&  “ ((@increasingSortedNode A) l ) ”
  &&  “ (SysTick <> 0) ”
  &&  “ (( &( "g_archTickTimer" ) ) <> 0) ”
  &&  “ (retval <> 0) ”
  &&  ((@store_dll (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) &((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink") ((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) )
  **  ((( &( "SysTick" ) )) # Ptr  |-> SysTick)
  **  (storeTick ( &( "g_archTickTimer" ) ) SysTick ts att )
.

Definition OsSortLinkGetNextExpireTime_return_wit_1 :=
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (l: (@list (@DL_Node (@sortedLinkNode A)))) (ts: tickState) (att: archTickTimer) (SysTick: Z) (sortLinkHead: Z) (retval: Z) (a: (@DL_Node (@sortedLinkNode A))) (l1: (@list (@DL_Node (@sortedLinkNode A)))) (retval_2: Z) (h: Z) (retval_3: Z) (SysTick_2: Z) (retval_4: Z) (x_pstNext: Z)  (PreH1 : (((@getFirstNodeResponseTime A) (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)))) <= retval_3)) (PreH2 : (retval_4 = 0)) (PreH3 : (x_pstNext = &((retval_2)  # "SortLinkList" ->ₛ "sortLinkNode"))) (PreH4 : (SysTick_2 <> 0)) (PreH5 : (( &( "g_archTickTimer" ) ) <> 0)) (PreH6 : (retval_3 = (tick_getcycle_ret (ts)))) (PreH7 : (h = ((@obtian_first_pointer A) (&((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink")) (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)))))) (PreH8 : (&((retval_2)  # "SortLinkList" ->ₛ "sortLinkNode") = ((@obtian_first_pointer A) (&((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink")) (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)))))) (PreH9 : (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) <> (@nil (@DL_Node (@sortedLinkNode A))))) (PreH10 : (retval = 0)) (PreH11 : (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) = ((@cons (@DL_Node (@sortedLinkNode A))) (a) (l1)))) (PreH12 : ((@increasingSortedNode A) l )) (PreH13 : (SysTick <> 0)) (PreH14 : (( &( "g_archTickTimer" ) ) <> 0)) (PreH15 : (retval = 0)),
  ((@dllseg_shift_rev (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) &((retval_2)  # "SortLinkList" ->ₛ "sortLinkNode") &((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink") ((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) )
  **  ((&((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink" .ₛ "pstNext")) # Ptr  |-> x_pstNext)
  **  ((( &( "SysTick" ) )) # Ptr  |-> SysTick_2)
  **  (storeTick ( &( "g_archTickTimer" ) ) SysTick_2 (timebase_turnover (ts)) att )
  **  ((&((h)  # "LOS_DL_LIST" ->ₛ "pstPrev")) # Ptr  |-> &((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink"))
|--
  (EX (SysTick_3: Z) ,
  “ (SysTick_3 <> 0) ”
  &&  “ (( &( "g_archTickTimer" ) ) <> 0) ”
  &&  “ (l <> (@nil (@DL_Node (@sortedLinkNode A)))) ”
  &&  “ (((@getFirstNodeResponseTime A) (l)) <= (tick_getcycle_ret (ts))) ”
  &&  “ (retval_4 = 0) ”
  &&  ((( &( "SysTick" ) )) # Ptr  |-> SysTick_3)
  **  ((@store_sorted_dll A) storeA &((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink") l )
  **  (storeTick ( &( "g_archTickTimer" ) ) SysTick_3 (timebase_turnover (ts)) att ))
  ||
  (EX (SysTick_4: Z) ,
  “ (SysTick_4 <> 0) ”
  &&  “ (( &( "g_archTickTimer" ) ) <> 0) ”
  &&  “ (l = (@nil (@DL_Node (@sortedLinkNode A)))) ”
  &&  “ (retval_4 = 0) ”
  &&  ((( &( "SysTick" ) )) # Ptr  |-> SysTick_4)
  **  ((@store_sorted_dll A) storeA &((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink") l )
  **  (storeTick ( &( "g_archTickTimer" ) ) SysTick_4 ts att ))
.

Definition OsSortLinkGetNextExpireTime_return_wit_2 :=
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (l: (@list (@DL_Node (@sortedLinkNode A)))) (ts: tickState) (att: archTickTimer) (SysTick: Z) (sortLinkHead: Z) (retval: Z) (a: (@DL_Node (@sortedLinkNode A))) (l1: (@list (@DL_Node (@sortedLinkNode A)))) (retval_2: Z) (h: Z) (retval_3: Z) (SysTick_2: Z) (retval_4: Z) (x_pstNext: Z)  (PreH1 : (((@getFirstNodeResponseTime A) (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)))) > retval_3)) (PreH2 : (retval_4 = (((@getFirstNodeResponseTime A) (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)))) - retval_3 ))) (PreH3 : (x_pstNext = &((retval_2)  # "SortLinkList" ->ₛ "sortLinkNode"))) (PreH4 : (SysTick_2 <> 0)) (PreH5 : (( &( "g_archTickTimer" ) ) <> 0)) (PreH6 : (retval_3 = (tick_getcycle_ret (ts)))) (PreH7 : (h = ((@obtian_first_pointer A) (&((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink")) (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)))))) (PreH8 : (&((retval_2)  # "SortLinkList" ->ₛ "sortLinkNode") = ((@obtian_first_pointer A) (&((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink")) (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)))))) (PreH9 : (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) <> (@nil (@DL_Node (@sortedLinkNode A))))) (PreH10 : (retval = 0)) (PreH11 : (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) = ((@cons (@DL_Node (@sortedLinkNode A))) (a) (l1)))) (PreH12 : ((@increasingSortedNode A) l )) (PreH13 : (SysTick <> 0)) (PreH14 : (( &( "g_archTickTimer" ) ) <> 0)) (PreH15 : (retval = 0)),
  ((@dllseg_shift_rev (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) &((retval_2)  # "SortLinkList" ->ₛ "sortLinkNode") &((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink") ((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) )
  **  ((&((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink" .ₛ "pstNext")) # Ptr  |-> x_pstNext)
  **  ((( &( "SysTick" ) )) # Ptr  |-> SysTick_2)
  **  (storeTick ( &( "g_archTickTimer" ) ) SysTick_2 (timebase_turnover (ts)) att )
  **  ((&((h)  # "LOS_DL_LIST" ->ₛ "pstPrev")) # Ptr  |-> &((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink"))
|--
  (EX (SysTick_3: Z) ,
  “ (SysTick_3 <> 0) ”
  &&  “ (( &( "g_archTickTimer" ) ) <> 0) ”
  &&  “ (l <> (@nil (@DL_Node (@sortedLinkNode A)))) ”
  &&  “ (((@getFirstNodeResponseTime A) (l)) > (tick_getcycle_ret (ts))) ”
  &&  “ (retval_4 = (((@getFirstNodeResponseTime A) (l)) - (tick_getcycle_ret (ts)) )) ”
  &&  ((( &( "SysTick" ) )) # Ptr  |-> SysTick_3)
  **  ((@store_sorted_dll A) storeA &((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink") l )
  **  (storeTick ( &( "g_archTickTimer" ) ) SysTick_3 (timebase_turnover (ts)) att ))
  ||
  (EX (SysTick_4: Z) ,
  “ (SysTick_4 <> 0) ”
  &&  “ (( &( "g_archTickTimer" ) ) <> 0) ”
  &&  “ (l <> (@nil (@DL_Node (@sortedLinkNode A)))) ”
  &&  “ (((@getFirstNodeResponseTime A) (l)) <= (tick_getcycle_ret (ts))) ”
  &&  “ (retval_4 = 0) ”
  &&  ((( &( "SysTick" ) )) # Ptr  |-> SysTick_4)
  **  ((@store_sorted_dll A) storeA &((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink") l )
  **  (storeTick ( &( "g_archTickTimer" ) ) SysTick_4 (timebase_turnover (ts)) att ))
  ||
  (EX (SysTick_5: Z) ,
  “ (SysTick_5 <> 0) ”
  &&  “ (( &( "g_archTickTimer" ) ) <> 0) ”
  &&  “ (l = (@nil (@DL_Node (@sortedLinkNode A)))) ”
  &&  “ (retval_4 = 0) ”
  &&  ((( &( "SysTick" ) )) # Ptr  |-> SysTick_5)
  **  ((@store_sorted_dll A) storeA &((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink") l )
  **  (storeTick ( &( "g_archTickTimer" ) ) SysTick_5 ts att ))
.

Definition OsSortLinkGetNextExpireTime_return_wit_3 :=
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (l: (@list (@DL_Node (@sortedLinkNode A)))) (ts: tickState) (att: archTickTimer) (SysTick: Z) (sortLinkHead: Z) (retval: Z)  (PreH1 : (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) = (@nil (@DL_Node (@sortedLinkNode A))))) (PreH2 : (retval = 1)) (PreH3 : ((@increasingSortedNode A) l )) (PreH4 : (SysTick <> 0)) (PreH5 : (( &( "g_archTickTimer" ) ) <> 0)) (PreH6 : (retval <> 0)),
  ((@store_dll (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) &((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink") ((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) )
  **  ((( &( "SysTick" ) )) # Ptr  |-> SysTick)
  **  (storeTick ( &( "g_archTickTimer" ) ) SysTick ts att )
|--
  (EX (SysTick_2: Z) ,
  “ (SysTick_2 <> 0) ”
  &&  “ (( &( "g_archTickTimer" ) ) <> 0) ”
  &&  “ (l <> (@nil (@DL_Node (@sortedLinkNode A)))) ”
  &&  “ (((@getFirstNodeResponseTime A) (l)) > (tick_getcycle_ret (ts))) ”
  &&  “ (0 = (((@getFirstNodeResponseTime A) (l)) - (tick_getcycle_ret (ts)) )) ”
  &&  ((( &( "SysTick" ) )) # Ptr  |-> SysTick_2)
  **  ((@store_sorted_dll A) storeA &((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink") l )
  **  (storeTick ( &( "g_archTickTimer" ) ) SysTick_2 (timebase_turnover (ts)) att ))
  ||
  (EX (SysTick_3: Z) ,
  “ (SysTick_3 <> 0) ”
  &&  “ (( &( "g_archTickTimer" ) ) <> 0) ”
  &&  “ (l <> (@nil (@DL_Node (@sortedLinkNode A)))) ”
  &&  “ (((@getFirstNodeResponseTime A) (l)) <= (tick_getcycle_ret (ts))) ”
  &&  “ (0 = 0) ”
  &&  ((( &( "SysTick" ) )) # Ptr  |-> SysTick_3)
  **  ((@store_sorted_dll A) storeA &((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink") l )
  **  (storeTick ( &( "g_archTickTimer" ) ) SysTick_3 (timebase_turnover (ts)) att ))
  ||
  (EX (SysTick_4: Z) ,
  “ (SysTick_4 <> 0) ”
  &&  “ (( &( "g_archTickTimer" ) ) <> 0) ”
  &&  “ (l = (@nil (@DL_Node (@sortedLinkNode A)))) ”
  &&  “ (0 = 0) ”
  &&  ((( &( "SysTick" ) )) # Ptr  |-> SysTick_4)
  **  ((@store_sorted_dll A) storeA &((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink") l )
  **  (storeTick ( &( "g_archTickTimer" ) ) SysTick_4 ts att ))
.

Definition OsSortLinkGetNextExpireTime_partial_solve_wit_1 :=
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (l: (@list (@DL_Node (@sortedLinkNode A)))) (ts: tickState) (att: archTickTimer) (SysTick: Z) (sortLinkHead: Z)  (PreH1 : (SysTick <> 0)) (PreH2 : (( &( "g_archTickTimer" ) ) <> 0)),
  ((@store_sorted_dll A) storeA &((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink") l )
  **  ((( &( "SysTick" ) )) # Ptr  |-> SysTick)
  **  (storeTick ( &( "g_archTickTimer" ) ) SysTick ts att )
|--
  “ (SysTick <> 0) ”
  &&  “ (( &( "g_archTickTimer" ) ) <> 0) ”
  &&  ((@store_sorted_dll A) storeA &((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink") l )
  **  ((( &( "SysTick" ) )) # Ptr  |-> SysTick)
  **  (storeTick ( &( "g_archTickTimer" ) ) SysTick ts att )
.

Definition OsSortLinkGetNextExpireTime_partial_solve_wit_2 :=
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (l: (@list (@DL_Node (@sortedLinkNode A)))) (ts: tickState) (att: archTickTimer) (SysTick: Z) (sortLinkHead: Z) (h: Z) (pt: Z)  (PreH1 : (((@obtian_first_pointer A) (&((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink")) (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)))) = ((@obtian_first_pointer A) (&((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink")) (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)))))) (PreH2 : ((@increasingSortedNode A) l )) (PreH3 : (SysTick <> 0)) (PreH4 : (( &( "g_archTickTimer" ) ) <> 0)),
  ((&((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink" .ₛ "pstNext")) # Ptr  |-> h)
  **  ((&((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink" .ₛ "pstPrev")) # Ptr  |-> pt)
  **  ((@dllseg (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) h &((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink") &((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink") pt ((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) )
  **  ((( &( "SysTick" ) )) # Ptr  |-> SysTick)
  **  (storeTick ( &( "g_archTickTimer" ) ) SysTick ts att )
|--
  “ ((@increasingSortedNode A) l ) ”
  &&  “ (SysTick <> 0) ”
  &&  “ (( &( "g_archTickTimer" ) ) <> 0) ”
  &&  ((&((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink" .ₛ "pstNext")) # Ptr  |-> h)
  **  ((&((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink" .ₛ "pstPrev")) # Ptr  |-> pt)
  **  ((@dllseg (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) h &((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink") &((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink") pt ((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) )
  **  ((( &( "SysTick" ) )) # Ptr  |-> SysTick)
  **  (storeTick ( &( "g_archTickTimer" ) ) SysTick ts att )
.

Definition OsSortLinkGetNextExpireTime_partial_solve_wit_3 :=
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (l: (@list (@DL_Node (@sortedLinkNode A)))) (ts: tickState) (att: archTickTimer) (SysTick: Z) (sortLinkHead: Z)  (PreH1 : ((@increasingSortedNode A) l )) (PreH2 : (SysTick <> 0)) (PreH3 : (( &( "g_archTickTimer" ) ) <> 0)),
  ((@store_dll (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) &((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink") ((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) )
  **  ((( &( "SysTick" ) )) # Ptr  |-> SysTick)
  **  (storeTick ( &( "g_archTickTimer" ) ) SysTick ts att )
|--
  “ ((@increasingSortedNode A) l ) ”
  &&  “ (SysTick <> 0) ”
  &&  “ (( &( "g_archTickTimer" ) ) <> 0) ”
  &&  ((@store_dll (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) &((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink") ((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) )
  **  ((( &( "SysTick" ) )) # Ptr  |-> SysTick)
  **  (storeTick ( &( "g_archTickTimer" ) ) SysTick ts att )
.

Definition OsSortLinkGetNextExpireTime_partial_solve_wit_4 :=
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (l: (@list (@DL_Node (@sortedLinkNode A)))) (ts: tickState) (att: archTickTimer) (SysTick: Z) (sortLinkHead: Z) (retval: Z) (a: (@DL_Node (@sortedLinkNode A))) (l1: (@list (@DL_Node (@sortedLinkNode A))))  (PreH1 : (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) <> (@nil (@DL_Node (@sortedLinkNode A))))) (PreH2 : (retval = 0)) (PreH3 : (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) = ((@cons (@DL_Node (@sortedLinkNode A))) (a) (l1)))) (PreH4 : ((@increasingSortedNode A) l )) (PreH5 : (SysTick <> 0)) (PreH6 : (( &( "g_archTickTimer" ) ) <> 0)) (PreH7 : (retval = 0)),
  ((@store_dll (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) &((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink") ((@cons (@DL_Node (@sortedLinkNode A))) (a) (l1)) )
  **  ((( &( "SysTick" ) )) # Ptr  |-> SysTick)
  **  (storeTick ( &( "g_archTickTimer" ) ) SysTick ts att )
|--
  “ (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) <> (@nil (@DL_Node (@sortedLinkNode A)))) ”
  &&  “ (retval = 0) ”
  &&  “ (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) = ((@cons (@DL_Node (@sortedLinkNode A))) (a) (l1))) ”
  &&  “ ((@increasingSortedNode A) l ) ”
  &&  “ (SysTick <> 0) ”
  &&  “ (( &( "g_archTickTimer" ) ) <> 0) ”
  &&  “ (retval = 0) ”
  &&  ((@store_dll (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) &((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink") ((@cons (@DL_Node (@sortedLinkNode A))) (a) (l1)) )
  **  ((( &( "SysTick" ) )) # Ptr  |-> SysTick)
  **  (storeTick ( &( "g_archTickTimer" ) ) SysTick ts att )
.

Definition OsSortLinkGetNextExpireTime_partial_solve_wit_5 :=
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (l: (@list (@DL_Node (@sortedLinkNode A)))) (ts: tickState) (att: archTickTimer) (SysTick: Z) (sortLinkHead: Z) (retval: Z) (a: (@DL_Node (@sortedLinkNode A))) (l1: (@list (@DL_Node (@sortedLinkNode A)))) (retval_2: Z)  (PreH1 : (&((retval_2)  # "SortLinkList" ->ₛ "sortLinkNode") = ((@obtian_first_pointer A) (&((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink")) (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)))))) (PreH2 : (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) <> (@nil (@DL_Node (@sortedLinkNode A))))) (PreH3 : (retval = 0)) (PreH4 : (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) = ((@cons (@DL_Node (@sortedLinkNode A))) (a) (l1)))) (PreH5 : ((@increasingSortedNode A) l )) (PreH6 : (SysTick <> 0)) (PreH7 : (( &( "g_archTickTimer" ) ) <> 0)) (PreH8 : (retval = 0)),
  ((@store_dll (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) &((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink") ((@cons (@DL_Node (@sortedLinkNode A))) (a) (l1)) )
  **  ((( &( "SysTick" ) )) # Ptr  |-> SysTick)
  **  (storeTick ( &( "g_archTickTimer" ) ) SysTick ts att )
|--
  “ (&((retval_2)  # "SortLinkList" ->ₛ "sortLinkNode") = ((@obtian_first_pointer A) (&((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink")) (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l))))) ”
  &&  “ (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) <> (@nil (@DL_Node (@sortedLinkNode A)))) ”
  &&  “ (retval = 0) ”
  &&  “ (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) = ((@cons (@DL_Node (@sortedLinkNode A))) (a) (l1))) ”
  &&  “ ((@increasingSortedNode A) l ) ”
  &&  “ (SysTick <> 0) ”
  &&  “ (( &( "g_archTickTimer" ) ) <> 0) ”
  &&  “ (retval = 0) ”
  &&  ((@store_dll (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) &((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink") ((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) )
  **  ((( &( "SysTick" ) )) # Ptr  |-> SysTick)
  **  (storeTick ( &( "g_archTickTimer" ) ) SysTick ts att )
.

Definition OsSortLinkGetNextExpireTime_partial_solve_wit_6 :=
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (l: (@list (@DL_Node (@sortedLinkNode A)))) (ts: tickState) (att: archTickTimer) (SysTick: Z) (sortLinkHead: Z) (retval: Z) (a: (@DL_Node (@sortedLinkNode A))) (l1: (@list (@DL_Node (@sortedLinkNode A)))) (retval_2: Z) (h: Z)  (PreH1 : (h = ((@obtian_first_pointer A) (&((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink")) (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)))))) (PreH2 : (&((retval_2)  # "SortLinkList" ->ₛ "sortLinkNode") = ((@obtian_first_pointer A) (&((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink")) (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)))))) (PreH3 : (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) <> (@nil (@DL_Node (@sortedLinkNode A))))) (PreH4 : (retval = 0)) (PreH5 : (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) = ((@cons (@DL_Node (@sortedLinkNode A))) (a) (l1)))) (PreH6 : ((@increasingSortedNode A) l )) (PreH7 : (SysTick <> 0)) (PreH8 : (( &( "g_archTickTimer" ) ) <> 0)) (PreH9 : (retval = 0)),
  ((&((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink" .ₛ "pstNext")) # Ptr  |-> h)
  **  ((&((h)  # "LOS_DL_LIST" ->ₛ "pstPrev")) # Ptr  |-> &((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink"))
  **  ((@dllseg_shift_rev (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) h &((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink") ((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) )
  **  ((( &( "SysTick" ) )) # Ptr  |-> SysTick)
  **  (storeTick ( &( "g_archTickTimer" ) ) SysTick ts att )
|--
  “ (SysTick <> 0) ”
  &&  “ (( &( "g_archTickTimer" ) ) <> 0) ”
  &&  “ (h = ((@obtian_first_pointer A) (&((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink")) (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l))))) ”
  &&  “ (&((retval_2)  # "SortLinkList" ->ₛ "sortLinkNode") = ((@obtian_first_pointer A) (&((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink")) (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l))))) ”
  &&  “ (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) <> (@nil (@DL_Node (@sortedLinkNode A)))) ”
  &&  “ (retval = 0) ”
  &&  “ (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) = ((@cons (@DL_Node (@sortedLinkNode A))) (a) (l1))) ”
  &&  “ ((@increasingSortedNode A) l ) ”
  &&  “ (SysTick <> 0) ”
  &&  “ (( &( "g_archTickTimer" ) ) <> 0) ”
  &&  “ (retval = 0) ”
  &&  ((( &( "SysTick" ) )) # Ptr  |-> SysTick)
  **  (storeTick ( &( "g_archTickTimer" ) ) SysTick ts att )
  **  ((&((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink" .ₛ "pstNext")) # Ptr  |-> h)
  **  ((&((h)  # "LOS_DL_LIST" ->ₛ "pstPrev")) # Ptr  |-> &((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink"))
  **  ((@dllseg_shift_rev (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) h &((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink") ((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) )
.

Definition OsSortLinkGetNextExpireTime_partial_solve_wit_7 :=
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (l: (@list (@DL_Node (@sortedLinkNode A)))) (ts: tickState) (att: archTickTimer) (SysTick: Z) (sortLinkHead: Z) (retval: Z) (a: (@DL_Node (@sortedLinkNode A))) (l1: (@list (@DL_Node (@sortedLinkNode A)))) (retval_2: Z) (h: Z) (retval_3: Z) (SysTick_2: Z)  (PreH1 : (SysTick_2 <> 0)) (PreH2 : (( &( "g_archTickTimer" ) ) <> 0)) (PreH3 : (retval_3 = (tick_getcycle_ret (ts)))) (PreH4 : (h = ((@obtian_first_pointer A) (&((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink")) (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)))))) (PreH5 : (&((retval_2)  # "SortLinkList" ->ₛ "sortLinkNode") = ((@obtian_first_pointer A) (&((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink")) (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)))))) (PreH6 : (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) <> (@nil (@DL_Node (@sortedLinkNode A))))) (PreH7 : (retval = 0)) (PreH8 : (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) = ((@cons (@DL_Node (@sortedLinkNode A))) (a) (l1)))) (PreH9 : ((@increasingSortedNode A) l )) (PreH10 : (SysTick <> 0)) (PreH11 : (( &( "g_archTickTimer" ) ) <> 0)) (PreH12 : (retval = 0)),
  ((( &( "SysTick" ) )) # Ptr  |-> SysTick_2)
  **  (storeTick ( &( "g_archTickTimer" ) ) SysTick_2 (timebase_turnover (ts)) att )
  **  ((&((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink" .ₛ "pstNext")) # Ptr  |-> h)
  **  ((&((h)  # "LOS_DL_LIST" ->ₛ "pstPrev")) # Ptr  |-> &((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink"))
  **  ((@dllseg_shift_rev (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) h &((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink") ((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) )
|--
  “ (&((retval_2)  # "SortLinkList" ->ₛ "sortLinkNode") = &((retval_2)  # "SortLinkList" ->ₛ "sortLinkNode")) ”
  &&  “ (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) <> (@nil (@DL_Node (@sortedLinkNode A)))) ”
  &&  “ (SysTick_2 <> 0) ”
  &&  “ (( &( "g_archTickTimer" ) ) <> 0) ”
  &&  “ (retval_3 = (tick_getcycle_ret (ts))) ”
  &&  “ (h = ((@obtian_first_pointer A) (&((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink")) (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l))))) ”
  &&  “ (&((retval_2)  # "SortLinkList" ->ₛ "sortLinkNode") = ((@obtian_first_pointer A) (&((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink")) (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l))))) ”
  &&  “ (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) <> (@nil (@DL_Node (@sortedLinkNode A)))) ”
  &&  “ (retval = 0) ”
  &&  “ (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) = ((@cons (@DL_Node (@sortedLinkNode A))) (a) (l1))) ”
  &&  “ ((@increasingSortedNode A) l ) ”
  &&  “ (SysTick <> 0) ”
  &&  “ (( &( "g_archTickTimer" ) ) <> 0) ”
  &&  “ (retval = 0) ”
  &&  ((@dllseg_shift_rev (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) &((retval_2)  # "SortLinkList" ->ₛ "sortLinkNode") &((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink") ((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) )
  **  ((&((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink" .ₛ "pstNext")) # Ptr  |-> &((retval_2)  # "SortLinkList" ->ₛ "sortLinkNode"))
  **  ((( &( "SysTick" ) )) # Ptr  |-> SysTick_2)
  **  (storeTick ( &( "g_archTickTimer" ) ) SysTick_2 (timebase_turnover (ts)) att )
  **  ((&((h)  # "LOS_DL_LIST" ->ₛ "pstPrev")) # Ptr  |-> &((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink"))
.

Definition OsSortLinkGetNextExpireTime_which_implies_wit_1 :=
(
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (l: (@list (@DL_Node (@sortedLinkNode A)))) (ts: tickState) (att: archTickTimer) (sortLinkHead: Z) ,
  ((@store_sorted_dll A) storeA &((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink") l )
|--
  EX (h: Z)  (pt: Z) ,
  “ ((@increasingSortedNode A) l ) ”
  &&  ((&((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink" .ₛ "pstNext")) # Ptr  |-> h)
  **  ((&((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink" .ₛ "pstPrev")) # Ptr  |-> pt)
  **  ((@dllseg (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) h &((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink") &((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink") pt ((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) )
) \/
(
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (l: (@list (@DL_Node (@sortedLinkNode A)))) (ts: tickState) (att: archTickTimer) (sortLinkHead: Z) ,
  ((@store_sorted_dll A) storeA &((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink") l )
|--
  EX (h: Z)  (pt: Z) ,
  “ ((@increasingSortedNode A) l ) ”
  &&  ((&((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink" .ₛ "pstNext")) # Ptr  |-> h)
  **  ((&((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink" .ₛ "pstPrev")) # Ptr  |-> pt)
  **  ((@dllseg (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) h &((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink") &((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink") pt ((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) )
).

Definition OsSortLinkGetNextExpireTime_which_implies_wit_2 :=
(
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (l: (@list (@DL_Node (@sortedLinkNode A)))) (ts: tickState) (att: archTickTimer) (h: Z) (pt: Z) (sortLinkHead: Z) ,
  ((&((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink" .ₛ "pstNext")) # Ptr  |-> h)
  **  ((&((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink" .ₛ "pstPrev")) # Ptr  |-> pt)
  **  ((@dllseg (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) h &((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink") &((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink") pt ((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) )
|--
  ((@store_dll (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) &((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink") ((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) )
) \/
(
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (l: (@list (@DL_Node (@sortedLinkNode A)))) (ts: tickState) (att: archTickTimer) (h: Z) (pt: Z) (sortLinkHead: Z) ,
  ((&((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink" .ₛ "pstNext")) # Ptr  |-> h)
  **  ((&((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink" .ₛ "pstPrev")) # Ptr  |-> pt)
  **  ((@dllseg (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) h &((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink") &((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink") pt ((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) )
|--
  ((@store_dll (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) &((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink") ((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) )
).

Definition OsSortLinkGetNextExpireTime_which_implies_wit_2_split_goal_spatial :=
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (l: (@list (@DL_Node (@sortedLinkNode A)))) (ts: tickState) (att: archTickTimer) (h: Z) (pt: Z) (sortLinkHead: Z) ,
  ((&((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink" .ₛ "pstNext")) # Ptr  |-> h)
  **  ((&((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink" .ₛ "pstPrev")) # Ptr  |-> pt)
  **  ((@dllseg (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) h &((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink") &((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink") pt ((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) )
|--
  ((@store_dll (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) &((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink") ((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) )
.

Definition OsSortLinkGetNextExpireTime_which_implies_wit_3 :=
(
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (l: (@list (@DL_Node (@sortedLinkNode A)))) (ts: tickState) (att: archTickTimer) (sortLinkHead: Z) ,
  ((@store_dll (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) &((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink") ((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) )
|--
  EX (h: Z) ,
  “ (h = ((@obtian_first_pointer A) (&((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink")) (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l))))) ”
  &&  ((&((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink" .ₛ "pstNext")) # Ptr  |-> h)
  **  ((&((h)  # "LOS_DL_LIST" ->ₛ "pstPrev")) # Ptr  |-> &((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink"))
  **  ((@dllseg_shift_rev (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) h &((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink") ((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) )
) \/
(
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (l: (@list (@DL_Node (@sortedLinkNode A)))) (ts: tickState) (att: archTickTimer) (sortLinkHead: Z) ,
  ((@store_dll (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) &((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink") ((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) )
|--
  ((&((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink" .ₛ "pstNext")) # Ptr  |-> ((@obtian_first_pointer A) (&((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink")) (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)))))
  **  ((&((((@obtian_first_pointer A) (&((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink")) (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)))))  # "LOS_DL_LIST" ->ₛ "pstPrev")) # Ptr  |-> &((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink"))
  **  ((@dllseg_shift_rev (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) ((@obtian_first_pointer A) (&((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink")) (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)))) &((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink") ((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) )
).

Definition OsSortLinkGetNextExpireTime_which_implies_wit_3_split_goal_spatial :=
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (l: (@list (@DL_Node (@sortedLinkNode A)))) (ts: tickState) (att: archTickTimer) (sortLinkHead: Z) ,
  ((@store_dll (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) &((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink") ((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) )
|--
  ((&((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink" .ₛ "pstNext")) # Ptr  |-> ((@obtian_first_pointer A) (&((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink")) (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)))))
  **  ((&((((@obtian_first_pointer A) (&((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink")) (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)))))  # "LOS_DL_LIST" ->ₛ "pstPrev")) # Ptr  |-> &((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink"))
  **  ((@dllseg_shift_rev (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) ((@obtian_first_pointer A) (&((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink")) (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)))) &((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink") ((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) )
.

(* Shallow FunAssertion specs for OsSortLinkGetTargetExpireTime. *)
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
  “ (x_pstNext = &((targetSortList)  # "SortLinkList" ->ₛ "sortLinkNode")) ”
  &&  “ (l <> (@nil (@DL_Node (@sortedLinkNode A)))) ”
  &&  ((@dllseg_shift_rev (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) &((targetSortList)  # "SortLinkList" ->ₛ "sortLinkNode") x l )
  **  ((&((x)  # "LOS_DL_LIST" ->ₛ "pstNext")) # Ptr  |-> x_pstNext)))
  (fun '((_ as currTime), (_ as targetSortList)) retval =>
(orp
  (EX (x_pstNext_2: Z) ,
  “ (((@getFirstNodeResponseTime A) (l)) <= currTime) ”
  &&  “ (retval = 0) ”
  &&  “ (x_pstNext_2 = &((targetSortList)  # "SortLinkList" ->ₛ "sortLinkNode")) ”
  &&  ((@dllseg_shift_rev (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) &((targetSortList)  # "SortLinkList" ->ₛ "sortLinkNode") x l )
  **  ((&((x)  # "LOS_DL_LIST" ->ₛ "pstNext")) # Ptr  |-> x_pstNext_2))
  (EX (x_pstNext_3: Z) ,
  “ (((@getFirstNodeResponseTime A) (l)) > currTime) ”
  &&  “ (retval = (((@getFirstNodeResponseTime A) (l)) - currTime )) ”
  &&  “ (x_pstNext_3 = &((targetSortList)  # "SortLinkList" ->ₛ "sortLinkNode")) ”
  &&  ((@dllseg_shift_rev (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) &((targetSortList)  # "SortLinkList" ->ₛ "sortLinkNode") x l )
  **  ((&((x)  # "LOS_DL_LIST" ->ₛ "pstNext")) # Ptr  |-> x_pstNext_3))))
  F.

Definition OsSortLinkGetTargetExpireTime_highSpec : naive_C_Rules.Spec OsSortLinkGetTargetExpireTime_sig :=
  fun F =>
ALL A : Type,
ALL (storeA: (Z -> (A -> Assertion))),
ALL (a: A),
ALL (t: Z),
HoareFun ([u64;  * struct "SortLinkList"], u64)%ctype
  (fun '((_ as currTime), (_ as targetSortList)) =>
  (((@storesortedLinkNode A) storeA &((targetSortList)  # "SortLinkList" ->ₛ "sortLinkNode") ((@mksortedLinkNode A) (a) (t)) )))
  (fun '((_ as currTime), (_ as targetSortList)) retval =>
(orp
  (“ (currTime < t) ”
  &&  “ (retval = (t - currTime )) ”
  &&  ((@storesortedLinkNode A) storeA &((targetSortList)  # "SortLinkList" ->ₛ "sortLinkNode") ((@mksortedLinkNode A) (a) (t)) ))
  (“ (currTime >= t) ”
  &&  “ (retval = 0) ”
  &&  ((@storesortedLinkNode A) storeA &((targetSortList)  # "SortLinkList" ->ₛ "sortLinkNode") ((@mksortedLinkNode A) (a) (t)) ))))
  F.

Definition OsSortLinkGetTargetExpireTime_highSpec_entail_lSpec :=
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (x: Z) (l: (@list (@DL_Node (@sortedLinkNode A)))) (currTime: Z) (targetSortList: Z) ,
  (EX (x_pstNext: Z) ,
  “ (x_pstNext = &((targetSortList)  # "SortLinkList" ->ₛ "sortLinkNode")) ”
  &&  “ (l <> (@nil (@DL_Node (@sortedLinkNode A)))) ”
  &&  ((@dllseg_shift_rev (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) &((targetSortList)  # "SortLinkList" ->ₛ "sortLinkNode") x l )
  **  ((&((x)  # "LOS_DL_LIST" ->ₛ "pstNext")) # Ptr  |-> x_pstNext))
|--
EX (A_2: Type) (storeA_2: (Z -> (A_2 -> Assertion))) (a: A_2) (t: Z) ,
  (((@storesortedLinkNode A_2) storeA_2 &((targetSortList)  # "SortLinkList" ->ₛ "sortLinkNode") ((@mksortedLinkNode A_2) (a) (t)) ))
  **
  (ALL (retval: Z),
(orp
  (“ (currTime < t) ”
  &&  “ (retval = (t - currTime )) ”
  &&  ((@storesortedLinkNode A_2) storeA_2 &((targetSortList)  # "SortLinkList" ->ₛ "sortLinkNode") ((@mksortedLinkNode A_2) (a) (t)) ))
  (“ (currTime >= t) ”
  &&  “ (retval = 0) ”
  &&  ((@storesortedLinkNode A_2) storeA_2 &((targetSortList)  # "SortLinkList" ->ₛ "sortLinkNode") ((@mksortedLinkNode A_2) (a) (t)) )))
  -*
(orp
  (EX (x_pstNext_2: Z) ,
  “ (((@getFirstNodeResponseTime A) (l)) <= currTime) ”
  &&  “ (retval = 0) ”
  &&  “ (x_pstNext_2 = &((targetSortList)  # "SortLinkList" ->ₛ "sortLinkNode")) ”
  &&  ((@dllseg_shift_rev (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) &((targetSortList)  # "SortLinkList" ->ₛ "sortLinkNode") x l )
  **  ((&((x)  # "LOS_DL_LIST" ->ₛ "pstNext")) # Ptr  |-> x_pstNext_2))
  (EX (x_pstNext_3: Z) ,
  “ (((@getFirstNodeResponseTime A) (l)) > currTime) ”
  &&  “ (retval = (((@getFirstNodeResponseTime A) (l)) - currTime )) ”
  &&  “ (x_pstNext_3 = &((targetSortList)  # "SortLinkList" ->ₛ "sortLinkNode")) ”
  &&  ((@dllseg_shift_rev (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) &((targetSortList)  # "SortLinkList" ->ₛ "sortLinkNode") x l )
  **  ((&((x)  # "LOS_DL_LIST" ->ₛ "pstNext")) # Ptr  |-> x_pstNext_3))))
.

(* Shallow FunAssertion specs for LOS_ListEmpty. *)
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

Definition LOS_ListEmpty_highSpec_entail_getfirstSpec :=
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (l: (@list (@DL_Node A))) (node: Z) ,
  (((@store_dll A) storeA node l ))
|--
EX (A_2: Type) (storeA_2: (Z -> (A_2 -> Assertion))) (l_2: (@list (@DL_Node A_2))) ,
  (((@store_dll A_2) storeA_2 node l_2 ))
  **
  (ALL (retval: Z),
(orp
  (“ (l_2 <> (@nil (@DL_Node A_2))) ”
  &&  “ (retval = 0) ”
  &&  ((@store_dll A_2) storeA_2 node l_2 ))
  (“ (l_2 = (@nil (@DL_Node A_2))) ”
  &&  “ (retval = 1) ”
  &&  ((@store_dll A_2) storeA_2 node l_2 )))
  -*
(orp
  (“ (l = (@nil (@DL_Node A))) ”
  &&  “ (retval = 1) ”
  &&  ((@store_dll A) storeA node l ))
  (EX (a: (@DL_Node A))  (l1: (@list (@DL_Node A))) ,
  “ (l <> (@nil (@DL_Node A))) ”
  &&  “ (retval = 0) ”
  &&  “ (l = ((@cons (@DL_Node A)) (a) (l1))) ”
  &&  ((@store_dll A) storeA node ((@cons (@DL_Node A)) (a) (l1)) ))))
.

Module Type VC_Correct.

Include los_sortlink_Strategy_Correct.

Axiom proof_of_OsSortLinkGetNextExpireTime_safety_wit_1 : OsSortLinkGetNextExpireTime_safety_wit_1.
Axiom proof_of_OsSortLinkGetNextExpireTime_safety_wit_2 : OsSortLinkGetNextExpireTime_safety_wit_2.
Axiom proof_of_OsSortLinkGetNextExpireTime_safety_wit_3 : OsSortLinkGetNextExpireTime_safety_wit_3.
Axiom proof_of_OsSortLinkGetNextExpireTime_entail_wit_1 : OsSortLinkGetNextExpireTime_entail_wit_1.
Axiom proof_of_OsSortLinkGetNextExpireTime_entail_wit_2_1 : OsSortLinkGetNextExpireTime_entail_wit_2_1.
Axiom proof_of_OsSortLinkGetNextExpireTime_entail_wit_2_2 : OsSortLinkGetNextExpireTime_entail_wit_2_2.
Axiom proof_of_OsSortLinkGetNextExpireTime_entail_wit_3_1 : OsSortLinkGetNextExpireTime_entail_wit_3_1.
Axiom proof_of_OsSortLinkGetNextExpireTime_entail_wit_3_2 : OsSortLinkGetNextExpireTime_entail_wit_3_2.
Axiom proof_of_OsSortLinkGetNextExpireTime_return_wit_1 : OsSortLinkGetNextExpireTime_return_wit_1.
Axiom proof_of_OsSortLinkGetNextExpireTime_return_wit_2 : OsSortLinkGetNextExpireTime_return_wit_2.
Axiom proof_of_OsSortLinkGetNextExpireTime_return_wit_3 : OsSortLinkGetNextExpireTime_return_wit_3.
Axiom proof_of_OsSortLinkGetNextExpireTime_partial_solve_wit_1 : OsSortLinkGetNextExpireTime_partial_solve_wit_1.
Axiom proof_of_OsSortLinkGetNextExpireTime_partial_solve_wit_2 : OsSortLinkGetNextExpireTime_partial_solve_wit_2.
Axiom proof_of_OsSortLinkGetNextExpireTime_partial_solve_wit_3 : OsSortLinkGetNextExpireTime_partial_solve_wit_3.
Axiom proof_of_OsSortLinkGetNextExpireTime_partial_solve_wit_4 : OsSortLinkGetNextExpireTime_partial_solve_wit_4.
Axiom proof_of_OsSortLinkGetNextExpireTime_partial_solve_wit_5 : OsSortLinkGetNextExpireTime_partial_solve_wit_5.
Axiom proof_of_OsSortLinkGetNextExpireTime_partial_solve_wit_6 : OsSortLinkGetNextExpireTime_partial_solve_wit_6.
Axiom proof_of_OsSortLinkGetNextExpireTime_partial_solve_wit_7 : OsSortLinkGetNextExpireTime_partial_solve_wit_7.
Axiom proof_of_OsSortLinkGetNextExpireTime_which_implies_wit_1 : OsSortLinkGetNextExpireTime_which_implies_wit_1.
Axiom proof_of_OsSortLinkGetNextExpireTime_which_implies_wit_2 : OsSortLinkGetNextExpireTime_which_implies_wit_2.
Axiom proof_of_OsSortLinkGetNextExpireTime_which_implies_wit_3 : OsSortLinkGetNextExpireTime_which_implies_wit_3.
Axiom proof_of_OsSortLinkGetTargetExpireTime_highSpec_entail_lSpec : OsSortLinkGetTargetExpireTime_highSpec_entail_lSpec.
Axiom proof_of_LOS_ListEmpty_highSpec_entail_getfirstSpec : LOS_ListEmpty_highSpec_entail_getfirstSpec.

End VC_Correct.
