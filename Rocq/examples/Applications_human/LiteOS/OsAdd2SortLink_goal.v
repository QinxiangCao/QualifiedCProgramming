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
Module OsAdd2SortLink.
Definition default : naive_C_Rules.Spec ([ * struct "SortLinkList"; u64; u64; i32], void)%ctype :=
  fun F =>
ALL (a: Z),
ALL (t: Z),
ALL (g: Z),
ALL (sg: StableGlobVars),
ALL (l: (@list (@DL_Node (@sortedLinkNode Z)))),
HoareFun ([ * struct "SortLinkList"; u64; u64; i32], void)%ctype
  (fun '((_ as node), ((_ as startTime), ((_ as waitTicks), (_ as type)))) =>
  (EX (pu: Z)  (un: Z) ,
  “ ((startTime + ((waitTicks * g ) ÷ 100 ) ) <= ULLONG_MAX) ”
  &&  “ ((startTime + ((waitTicks * g ) ÷ 100 ) ) >= 0) ”
  &&  “ ((waitTicks * g ) <= ULLONG_MAX) ”
  &&  “ ((waitTicks * g ) >= 0) ”
  &&  ((&((node)  # "SortLinkList" ->ₛ "sortLinkNode" .ₛ "pstPrev")) # Ptr  |-> pu)
  **  ((&((node)  # "SortLinkList" ->ₛ "sortLinkNode" .ₛ "pstNext")) # Ptr  |-> un)
  **  (storesortedLinkTaskNode task_store sg &((node)  # "SortLinkList" ->ₛ "sortLinkNode") ((@mksortedLinkNode Z) (a) (t)) )
  **  (store_task_sorted_dll sg l )
  **  ((( &( "g_sysClock" ) )) # UInt64  |-> g)))
  (fun '((_ as node), ((_ as startTime), ((_ as waitTicks), (_ as type)))) (_ : unit) =>
  (EX (l1: (@list (@DL_Node (@sortedLinkNode Z))))  (l2: (@list (@DL_Node (@sortedLinkNode Z)))) ,
  “ (l = ((@app (@DL_Node (@sortedLinkNode Z))) (l1) (l2))) ”
  &&  ((( &( "g_sysClock" ) )) # UInt64  |-> g)
  **  (store_task_sorted_dll sg ((@app (@DL_Node (@sortedLinkNode Z))) (l1) (((@cons (@DL_Node (@sortedLinkNode Z))) (((@Build_DL_Node (@sortedLinkNode Z)) (((@mksortedLinkNode Z) (a) ((startTime + ((waitTicks * g ) ÷ 100 ) )))) (node))) (l2)))) )))
  F.
End OsAdd2SortLink.
Module OsAddNode2SortLink.
Definition taskSpec : naive_C_Rules.Spec ([ * struct "SortLinkAttribute";  * struct "SortLinkList"], void)%ctype :=
  fun F =>
ALL (a: Z),
ALL (t: Z),
ALL (sg: StableGlobVars),
ALL (l: (@list (@DL_Node (@sortedLinkNode Z)))),
HoareFun ([ * struct "SortLinkAttribute";  * struct "SortLinkList"], void)%ctype
  (fun '((_ as sortLinkHead), (_ as sortList)) =>
  (EX (pu: Z)  (un: Z) ,
  “ (sortLinkHead = ( &( "g_taskSortLink" ) )) ”
  &&  ((&((sortList)  # "SortLinkList" ->ₛ "sortLinkNode" .ₛ "pstPrev")) # Ptr  |-> pu)
  **  ((&((sortList)  # "SortLinkList" ->ₛ "sortLinkNode" .ₛ "pstNext")) # Ptr  |-> un)
  **  (store_task_sorted_dll sg l )
  **  (storesortedLinkTaskNode task_store sg &((sortList)  # "SortLinkList" ->ₛ "sortLinkNode") ((@mksortedLinkNode Z) (a) (t)) )))
  (fun '((_ as sortLinkHead), (_ as sortList)) (_ : unit) =>
  (EX (l1: (@list (@DL_Node (@sortedLinkNode Z))))  (l2: (@list (@DL_Node (@sortedLinkNode Z)))) ,
  “ (l = ((@app (@DL_Node (@sortedLinkNode Z))) (l1) (l2))) ”
  &&  (store_task_sorted_dll sg ((@app (@DL_Node (@sortedLinkNode Z))) (l1) (((@cons (@DL_Node (@sortedLinkNode Z))) (((@Build_DL_Node (@sortedLinkNode Z)) (((@mksortedLinkNode Z) (a) (t))) (sortList))) (l2)))) )))
  F.
Definition highSpec : naive_C_Rules.Spec ([ * struct "SortLinkAttribute";  * struct "SortLinkList"], void)%ctype :=
  fun F =>
ALL A : Type,
ALL (a: A),
ALL (t: Z),
ALL (storeA: (Z -> (A -> Assertion))),
ALL (l: (@list (@DL_Node (@sortedLinkNode A)))),
HoareFun ([ * struct "SortLinkAttribute";  * struct "SortLinkList"], void)%ctype
  (fun '((_ as sortLinkHead), (_ as sortList)) =>
  (EX (pu: Z)  (un: Z) ,
  ((&((sortList)  # "SortLinkList" ->ₛ "sortLinkNode" .ₛ "pstPrev")) # Ptr  |-> pu)
  **  ((&((sortList)  # "SortLinkList" ->ₛ "sortLinkNode" .ₛ "pstNext")) # Ptr  |-> un)
  **  ((@store_sorted_dll A) storeA &((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink") l )
  **  ((@storesortedLinkNode A) storeA &((sortList)  # "SortLinkList" ->ₛ "sortLinkNode") ((@mksortedLinkNode A) (a) (t)) )))
  (fun '((_ as sortLinkHead), (_ as sortList)) (_ : unit) =>
  (EX (l1: (@list (@DL_Node (@sortedLinkNode A))))  (l2: (@list (@DL_Node (@sortedLinkNode A)))) ,
  “ (l = ((@app (@DL_Node (@sortedLinkNode A))) (l1) (l2))) ”
  &&  ((@store_sorted_dll A) storeA &((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink") ((@app (@DL_Node (@sortedLinkNode A))) (l1) (((@cons (@DL_Node (@sortedLinkNode A))) (((@Build_DL_Node (@sortedLinkNode A)) (((@mksortedLinkNode A) (a) (t))) (sortList))) (l2)))) )))
  F.
End OsAddNode2SortLink.
End Specs.

Module FnPtrSpec.
Module OsAdd2SortLink.
Definition default : Assertion :=
  func_ptr_spec ( &( "OsAdd2SortLink" ) ) Specs.OsAdd2SortLink.default.
End OsAdd2SortLink.
Module OsAddNode2SortLink.
Definition taskSpec : Assertion :=
  func_ptr_spec ( &( "OsAddNode2SortLink" ) ) Specs.OsAddNode2SortLink.taskSpec.
Definition highSpec : Assertion :=
  func_ptr_spec ( &( "OsAddNode2SortLink" ) ) Specs.OsAddNode2SortLink.highSpec.
End OsAddNode2SortLink.
End FnPtrSpec.

(*----- Function OsAdd2SortLink -----*)

Definition OsAdd2SortLink_safety_wit_1 :=
forall (a: Z) (t: Z) (g: Z) (sg: StableGlobVars) (l: (@list (@DL_Node (@sortedLinkNode Z)))) (node: Z) (startTime: Z) (waitTicks: Z) (type: Z) (pu: Z) (un: Z)  (PreH1 : ((startTime + ((waitTicks * g ) ÷ 100 ) ) <= ULLONG_MAX)) (PreH2 : ((startTime + ((waitTicks * g ) ÷ 100 ) ) >= 0)) (PreH3 : ((waitTicks * g ) <= ULLONG_MAX)) (PreH4 : ((waitTicks * g ) >= 0)),
  ((( &( "sortLinkHead" ) )) # Ptr  |-> ( &( "g_taskSortLink" ) ))
  **  ((( &( "node" ) )) # Ptr  |-> node)
  **  (task_store sg &((node)  # "SortLinkList" ->ₛ "sortLinkNode") a )
  **  ((&((node)  # "SortLinkList" ->ₛ "responseTime")) # UInt64  |-> t)
  **  ((( &( "startTime" ) )) # UInt64  |-> startTime)
  **  ((( &( "waitTicks" ) )) # UInt64  |-> waitTicks)
  **  ((( &( "type" ) )) # Int  |-> type)
  **  ((&((node)  # "SortLinkList" ->ₛ "sortLinkNode" .ₛ "pstPrev")) # Ptr  |-> pu)
  **  ((&((node)  # "SortLinkList" ->ₛ "sortLinkNode" .ₛ "pstNext")) # Ptr  |-> un)
  **  (store_task_sorted_dll sg l )
  **  ((( &( "g_sysClock" ) )) # UInt64  |-> g)
|--
  “ (100 <> 0) ”
.

Definition OsAdd2SortLink_safety_wit_2 :=
forall (a: Z) (t: Z) (g: Z) (sg: StableGlobVars) (l: (@list (@DL_Node (@sortedLinkNode Z)))) (node: Z) (startTime: Z) (waitTicks: Z) (type: Z) (pu: Z) (un: Z)  (PreH1 : ((startTime + ((waitTicks * g ) ÷ 100 ) ) <= ULLONG_MAX)) (PreH2 : ((startTime + ((waitTicks * g ) ÷ 100 ) ) >= 0)) (PreH3 : ((waitTicks * g ) <= ULLONG_MAX)) (PreH4 : ((waitTicks * g ) >= 0)),
  ((( &( "sortLinkHead" ) )) # Ptr  |-> ( &( "g_taskSortLink" ) ))
  **  ((( &( "node" ) )) # Ptr  |-> node)
  **  (task_store sg &((node)  # "SortLinkList" ->ₛ "sortLinkNode") a )
  **  ((&((node)  # "SortLinkList" ->ₛ "responseTime")) # UInt64  |-> t)
  **  ((( &( "startTime" ) )) # UInt64  |-> startTime)
  **  ((( &( "waitTicks" ) )) # UInt64  |-> waitTicks)
  **  ((( &( "type" ) )) # Int  |-> type)
  **  ((&((node)  # "SortLinkList" ->ₛ "sortLinkNode" .ₛ "pstPrev")) # Ptr  |-> pu)
  **  ((&((node)  # "SortLinkList" ->ₛ "sortLinkNode" .ₛ "pstNext")) # Ptr  |-> un)
  **  (store_task_sorted_dll sg l )
  **  ((( &( "g_sysClock" ) )) # UInt64  |-> g)
|--
  “ (100 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 100) ”
.

Definition OsAdd2SortLink_return_wit_1 :=
forall (a: Z) (g: Z) (sg: StableGlobVars) (l: (@list (@DL_Node (@sortedLinkNode Z)))) (node: Z) (startTime: Z) (waitTicks: Z) (l1: (@list (@DL_Node (@sortedLinkNode Z)))) (l2: (@list (@DL_Node (@sortedLinkNode Z))))  (PreH1 : (l = ((@app (@DL_Node (@sortedLinkNode Z))) (l1) (l2)))) (PreH2 : ((startTime + ((waitTicks * g ) ÷ 100 ) ) <= ULLONG_MAX)) (PreH3 : ((startTime + ((waitTicks * g ) ÷ 100 ) ) >= 0)) (PreH4 : ((waitTicks * g ) <= ULLONG_MAX)) (PreH5 : ((waitTicks * g ) >= 0)),
  (store_task_sorted_dll sg ((@app (@DL_Node (@sortedLinkNode Z))) (l1) (((@cons (@DL_Node (@sortedLinkNode Z))) (((@Build_DL_Node (@sortedLinkNode Z)) (((@mksortedLinkNode Z) (a) ((startTime + ((waitTicks * g ) ÷ 100 ) )))) (node))) (l2)))) )
  **  ((( &( "g_sysClock" ) )) # UInt64  |-> g)
|--
  EX (l1_2: (@list (@DL_Node (@sortedLinkNode Z))))  (l2_2: (@list (@DL_Node (@sortedLinkNode Z)))) ,
  “ (l = ((@app (@DL_Node (@sortedLinkNode Z))) (l1_2) (l2_2))) ”
  &&  ((( &( "g_sysClock" ) )) # UInt64  |-> g)
  **  (store_task_sorted_dll sg ((@app (@DL_Node (@sortedLinkNode Z))) (l1_2) (((@cons (@DL_Node (@sortedLinkNode Z))) (((@Build_DL_Node (@sortedLinkNode Z)) (((@mksortedLinkNode Z) (a) ((startTime + ((waitTicks * g ) ÷ 100 ) )))) (node))) (l2_2)))) )
.

Definition OsAdd2SortLink_partial_solve_wit_1 :=
forall (a: Z) (t: Z) (g: Z) (sg: StableGlobVars) (l: (@list (@DL_Node (@sortedLinkNode Z)))) (node: Z) (startTime: Z) (waitTicks: Z) (pu: Z) (un: Z)  (PreH1 : ((startTime + ((waitTicks * g ) ÷ 100 ) ) <= ULLONG_MAX)) (PreH2 : ((startTime + ((waitTicks * g ) ÷ 100 ) ) >= 0)) (PreH3 : ((waitTicks * g ) <= ULLONG_MAX)) (PreH4 : ((waitTicks * g ) >= 0)),
  ((&((node)  # "SortLinkList" ->ₛ "sortLinkNode" .ₛ "pstPrev")) # Ptr  |-> pu)
  **  ((&((node)  # "SortLinkList" ->ₛ "sortLinkNode" .ₛ "pstNext")) # Ptr  |-> un)
  **  (storesortedLinkTaskNode task_store sg &((node)  # "SortLinkList" ->ₛ "sortLinkNode") ((@mksortedLinkNode Z) (a) (t)) )
  **  (store_task_sorted_dll sg l )
  **  ((( &( "g_sysClock" ) )) # UInt64  |-> g)
|--
  “ ((startTime + ((waitTicks * g ) ÷ 100 ) ) <= ULLONG_MAX) ”
  &&  “ ((startTime + ((waitTicks * g ) ÷ 100 ) ) >= 0) ”
  &&  “ ((waitTicks * g ) <= ULLONG_MAX) ”
  &&  “ ((waitTicks * g ) >= 0) ”
  &&  (storesortedLinkTaskNode task_store sg &((node)  # "SortLinkList" ->ₛ "sortLinkNode") ((@mksortedLinkNode Z) (a) (t)) )
  **  ((&((node)  # "SortLinkList" ->ₛ "sortLinkNode" .ₛ "pstPrev")) # Ptr  |-> pu)
  **  ((&((node)  # "SortLinkList" ->ₛ "sortLinkNode" .ₛ "pstNext")) # Ptr  |-> un)
  **  (store_task_sorted_dll sg l )
  **  ((( &( "g_sysClock" ) )) # UInt64  |-> g)
.

Definition OsAdd2SortLink_partial_solve_wit_2_pure :=
(
forall (a: Z) (g: Z) (sg: StableGlobVars) (l: (@list (@DL_Node (@sortedLinkNode Z)))) (node: Z) (startTime: Z) (waitTicks: Z) (type: Z) (pu: Z) (un: Z)  (PreH1 : ((startTime + ((waitTicks * g ) ÷ 100 ) ) <= ULLONG_MAX)) (PreH2 : ((startTime + ((waitTicks * g ) ÷ 100 ) ) >= 0)) (PreH3 : ((waitTicks * g ) <= ULLONG_MAX)) (PreH4 : ((waitTicks * g ) >= 0)),
  ((( &( "sortLinkHead" ) )) # Ptr  |-> ( &( "g_taskSortLink" ) ))
  **  ((( &( "node" ) )) # Ptr  |-> node)
  **  (task_store sg &((node)  # "SortLinkList" ->ₛ "sortLinkNode") a )
  **  ((&((node)  # "SortLinkList" ->ₛ "responseTime")) # UInt64  |-> (unsigned_last_nbits ((startTime + ((unsigned_last_nbits ((waitTicks * g )) (64)) ÷ 100 ) )) (64)))
  **  ((( &( "startTime" ) )) # UInt64  |-> startTime)
  **  ((( &( "waitTicks" ) )) # UInt64  |-> waitTicks)
  **  ((( &( "type" ) )) # Int  |-> type)
  **  ((&((node)  # "SortLinkList" ->ₛ "sortLinkNode" .ₛ "pstPrev")) # Ptr  |-> pu)
  **  ((&((node)  # "SortLinkList" ->ₛ "sortLinkNode" .ₛ "pstNext")) # Ptr  |-> un)
  **  (store_task_sorted_dll sg l )
  **  ((( &( "g_sysClock" ) )) # UInt64  |-> g)
|--
  “ ((unsigned_last_nbits ((startTime + ((unsigned_last_nbits ((waitTicks * g )) (64)) ÷ 100 ) )) (64)) = (startTime + ((waitTicks * g ) ÷ 100 ) )) ”
) \/
(
forall (a: Z) (g: Z) (sg: StableGlobVars) (l: (@list (@DL_Node (@sortedLinkNode Z)))) (node: Z) (startTime: Z) (waitTicks: Z) (type: Z) (pu: Z) (un: Z)  (PreH1 : (g <= UINT64_MAX)) (PreH2 : (waitTicks <= UINT64_MAX)) (PreH3 : (startTime <= UINT64_MAX)) (PreH4 : ((unsigned_last_nbits ((startTime + ((unsigned_last_nbits ((waitTicks * g )) (64)) ÷ 100 ) )) (64)) <= UINT64_MAX)) (PreH5 : (g >= 0)) (PreH6 : (waitTicks >= 0)) (PreH7 : (startTime >= 0)) (PreH8 : ((unsigned_last_nbits ((startTime + ((unsigned_last_nbits ((waitTicks * g )) (64)) ÷ 100 ) )) (64)) >= 0)) (PreH9 : (type <= INT_MAX)) (PreH10 : (type >= INT_MIN)) (PreH11 : ((startTime + ((waitTicks * g ) ÷ 100 ) ) <= ULLONG_MAX)) (PreH12 : ((startTime + ((waitTicks * g ) ÷ 100 ) ) >= 0)) (PreH13 : ((waitTicks * g ) <= ULLONG_MAX)) (PreH14 : ((waitTicks * g ) >= 0)),
  ((( &( "sortLinkHead" ) )) # Ptr  |-> ( &( "g_taskSortLink" ) ))
  **  ((( &( "node" ) )) # Ptr  |-> node)
  **  (task_store sg &((node)  # "SortLinkList" ->ₛ "sortLinkNode") a )
  **  ((&((node)  # "SortLinkList" ->ₛ "responseTime")) # UInt64  |-> (unsigned_last_nbits ((startTime + ((unsigned_last_nbits ((waitTicks * g )) (64)) ÷ 100 ) )) (64)))
  **  ((( &( "startTime" ) )) # UInt64  |-> startTime)
  **  ((( &( "waitTicks" ) )) # UInt64  |-> waitTicks)
  **  ((( &( "type" ) )) # Int  |-> type)
  **  ((&((node)  # "SortLinkList" ->ₛ "sortLinkNode" .ₛ "pstPrev")) # Ptr  |-> pu)
  **  ((&((node)  # "SortLinkList" ->ₛ "sortLinkNode" .ₛ "pstNext")) # Ptr  |-> un)
  **  (store_task_sorted_dll sg l )
  **  ((( &( "g_sysClock" ) )) # UInt64  |-> g)
|--
  “ ((unsigned_last_nbits ((startTime + ((unsigned_last_nbits ((waitTicks * g )) (64)) ÷ 100 ) )) (64)) = (startTime + ((waitTicks * g ) ÷ 100 ) )) ”
).

Definition OsAdd2SortLink_partial_solve_wit_2_pure_split_goal_1 :=
forall (a: Z) (g: Z) (sg: StableGlobVars) (l: (@list (@DL_Node (@sortedLinkNode Z)))) (node: Z) (startTime: Z) (waitTicks: Z) (type: Z) (pu: Z) (un: Z)  (PreH1 : (g <= UINT64_MAX)) (PreH2 : (waitTicks <= UINT64_MAX)) (PreH3 : (startTime <= UINT64_MAX)) (PreH4 : ((unsigned_last_nbits ((startTime + ((unsigned_last_nbits ((waitTicks * g )) (64)) ÷ 100 ) )) (64)) <= UINT64_MAX)) (PreH5 : (g >= 0)) (PreH6 : (waitTicks >= 0)) (PreH7 : (startTime >= 0)) (PreH8 : ((unsigned_last_nbits ((startTime + ((unsigned_last_nbits ((waitTicks * g )) (64)) ÷ 100 ) )) (64)) >= 0)) (PreH9 : (type <= INT_MAX)) (PreH10 : (type >= INT_MIN)) (PreH11 : ((startTime + ((waitTicks * g ) ÷ 100 ) ) <= ULLONG_MAX)) (PreH12 : ((startTime + ((waitTicks * g ) ÷ 100 ) ) >= 0)) (PreH13 : ((waitTicks * g ) <= ULLONG_MAX)) (PreH14 : ((waitTicks * g ) >= 0)),
  ((( &( "sortLinkHead" ) )) # Ptr  |-> ( &( "g_taskSortLink" ) ))
  **  ((( &( "node" ) )) # Ptr  |-> node)
  **  (task_store sg &((node)  # "SortLinkList" ->ₛ "sortLinkNode") a )
  **  ((&((node)  # "SortLinkList" ->ₛ "responseTime")) # UInt64  |-> (unsigned_last_nbits ((startTime + ((unsigned_last_nbits ((waitTicks * g )) (64)) ÷ 100 ) )) (64)))
  **  ((( &( "startTime" ) )) # UInt64  |-> startTime)
  **  ((( &( "waitTicks" ) )) # UInt64  |-> waitTicks)
  **  ((( &( "type" ) )) # Int  |-> type)
  **  ((&((node)  # "SortLinkList" ->ₛ "sortLinkNode" .ₛ "pstPrev")) # Ptr  |-> pu)
  **  ((&((node)  # "SortLinkList" ->ₛ "sortLinkNode" .ₛ "pstNext")) # Ptr  |-> un)
  **  (store_task_sorted_dll sg l )
  **  ((( &( "g_sysClock" ) )) # UInt64  |-> g)
|--
  “ ((unsigned_last_nbits ((startTime + ((unsigned_last_nbits ((waitTicks * g )) (64)) ÷ 100 ) )) (64)) = (startTime + ((waitTicks * g ) ÷ 100 ) )) ”
.

Definition OsAdd2SortLink_partial_solve_wit_2_aux :=
forall (a: Z) (g: Z) (sg: StableGlobVars) (l: (@list (@DL_Node (@sortedLinkNode Z)))) (node: Z) (startTime: Z) (waitTicks: Z) (pu: Z) (un: Z)  (PreH1 : ((startTime + ((waitTicks * g ) ÷ 100 ) ) <= ULLONG_MAX)) (PreH2 : ((startTime + ((waitTicks * g ) ÷ 100 ) ) >= 0)) (PreH3 : ((waitTicks * g ) <= ULLONG_MAX)) (PreH4 : ((waitTicks * g ) >= 0)),
  (task_store sg &((node)  # "SortLinkList" ->ₛ "sortLinkNode") a )
  **  ((&((node)  # "SortLinkList" ->ₛ "responseTime")) # UInt64  |-> (unsigned_last_nbits ((startTime + ((unsigned_last_nbits ((waitTicks * g )) (64)) ÷ 100 ) )) (64)))
  **  ((&((node)  # "SortLinkList" ->ₛ "sortLinkNode" .ₛ "pstPrev")) # Ptr  |-> pu)
  **  ((&((node)  # "SortLinkList" ->ₛ "sortLinkNode" .ₛ "pstNext")) # Ptr  |-> un)
  **  (store_task_sorted_dll sg l )
  **  ((( &( "g_sysClock" ) )) # UInt64  |-> g)
|--
  “ ((startTime + ((waitTicks * g ) ÷ 100 ) ) = (startTime + ((waitTicks * g ) ÷ 100 ) )) ”
  &&  “ ((startTime + ((waitTicks * g ) ÷ 100 ) ) <= ULLONG_MAX) ”
  &&  “ ((startTime + ((waitTicks * g ) ÷ 100 ) ) >= 0) ”
  &&  “ ((waitTicks * g ) <= ULLONG_MAX) ”
  &&  “ ((waitTicks * g ) >= 0) ”
  &&  (task_store sg &((node)  # "SortLinkList" ->ₛ "sortLinkNode") a )
  **  ((&((node)  # "SortLinkList" ->ₛ "responseTime")) # UInt64  |-> (startTime + ((waitTicks * g ) ÷ 100 ) ))
  **  ((&((node)  # "SortLinkList" ->ₛ "sortLinkNode" .ₛ "pstPrev")) # Ptr  |-> pu)
  **  ((&((node)  # "SortLinkList" ->ₛ "sortLinkNode" .ₛ "pstNext")) # Ptr  |-> un)
  **  (store_task_sorted_dll sg l )
  **  ((( &( "g_sysClock" ) )) # UInt64  |-> g)
.

Definition OsAdd2SortLink_partial_solve_wit_2 := OsAdd2SortLink_partial_solve_wit_2_pure -> OsAdd2SortLink_partial_solve_wit_2_aux.

Definition OsAdd2SortLink_partial_solve_wit_3 :=
forall (a: Z) (g: Z) (sg: StableGlobVars) (l: (@list (@DL_Node (@sortedLinkNode Z)))) (node: Z) (startTime: Z) (waitTicks: Z) (pu: Z) (un: Z)  (PreH1 : ((startTime + ((waitTicks * g ) ÷ 100 ) ) <= ULLONG_MAX)) (PreH2 : ((startTime + ((waitTicks * g ) ÷ 100 ) ) >= 0)) (PreH3 : ((waitTicks * g ) <= ULLONG_MAX)) (PreH4 : ((waitTicks * g ) >= 0)),
  (storesortedLinkTaskNode task_store sg &((node)  # "SortLinkList" ->ₛ "sortLinkNode") ((@mksortedLinkNode Z) (a) ((startTime + ((waitTicks * g ) ÷ 100 ) ))) )
  **  ((&((node)  # "SortLinkList" ->ₛ "sortLinkNode" .ₛ "pstPrev")) # Ptr  |-> pu)
  **  ((&((node)  # "SortLinkList" ->ₛ "sortLinkNode" .ₛ "pstNext")) # Ptr  |-> un)
  **  (store_task_sorted_dll sg l )
  **  ((( &( "g_sysClock" ) )) # UInt64  |-> g)
|--
  “ (( &( "g_taskSortLink" ) ) = ( &( "g_taskSortLink" ) )) ”
  &&  “ ((startTime + ((waitTicks * g ) ÷ 100 ) ) <= ULLONG_MAX) ”
  &&  “ ((startTime + ((waitTicks * g ) ÷ 100 ) ) >= 0) ”
  &&  “ ((waitTicks * g ) <= ULLONG_MAX) ”
  &&  “ ((waitTicks * g ) >= 0) ”
  &&  ((&((node)  # "SortLinkList" ->ₛ "sortLinkNode" .ₛ "pstPrev")) # Ptr  |-> pu)
  **  ((&((node)  # "SortLinkList" ->ₛ "sortLinkNode" .ₛ "pstNext")) # Ptr  |-> un)
  **  (store_task_sorted_dll sg l )
  **  (storesortedLinkTaskNode task_store sg &((node)  # "SortLinkList" ->ₛ "sortLinkNode") ((@mksortedLinkNode Z) (a) ((startTime + ((waitTicks * g ) ÷ 100 ) ))) )
  **  ((( &( "g_sysClock" ) )) # UInt64  |-> g)
.

Definition OsAdd2SortLink_which_implies_wit_1 :=
(
forall (a: Z) (t: Z) (sg: StableGlobVars) (node: Z) ,
  (storesortedLinkTaskNode task_store sg &((node)  # "SortLinkList" ->ₛ "sortLinkNode") ((@mksortedLinkNode Z) (a) (t)) )
|--
  (task_store sg &((node)  # "SortLinkList" ->ₛ "sortLinkNode") a )
  **  ((&((node)  # "SortLinkList" ->ₛ "responseTime")) # UInt64  |-> t)
) \/
(
forall (a: Z) (t: Z) (sg: StableGlobVars) (node: Z) ,
  (storesortedLinkTaskNode task_store sg &((node)  # "SortLinkList" ->ₛ "sortLinkNode") ((@mksortedLinkNode Z) (a) (t)) )
|--
  (task_store sg &((node)  # "SortLinkList" ->ₛ "sortLinkNode") a )
  **  ((&((node)  # "SortLinkList" ->ₛ "responseTime")) # UInt64  |-> t)
).

Definition OsAdd2SortLink_which_implies_wit_1_split_goal_spatial :=
forall (a: Z) (t: Z) (sg: StableGlobVars) (node: Z) ,
  (storesortedLinkTaskNode task_store sg &((node)  # "SortLinkList" ->ₛ "sortLinkNode") ((@mksortedLinkNode Z) (a) (t)) )
|--
  (task_store sg &((node)  # "SortLinkList" ->ₛ "sortLinkNode") a )
  **  ((&((node)  # "SortLinkList" ->ₛ "responseTime")) # UInt64  |-> t)
.

Definition OsAdd2SortLink_which_implies_wit_2 :=
(
forall (a: Z) (g: Z) (sg: StableGlobVars) (node: Z) (startTime: Z) (waitTicks: Z) (node_responseTime: Z)  (PreH1 : (node_responseTime = (startTime + ((waitTicks * g ) ÷ 100 ) ))),
  (task_store sg &((node)  # "SortLinkList" ->ₛ "sortLinkNode") a )
  **  ((&((node)  # "SortLinkList" ->ₛ "responseTime")) # UInt64  |-> node_responseTime)
|--
  (storesortedLinkTaskNode task_store sg &((node)  # "SortLinkList" ->ₛ "sortLinkNode") ((@mksortedLinkNode Z) (a) ((startTime + ((waitTicks * g ) ÷ 100 ) ))) )
) \/
(
forall (a: Z) (g: Z) (sg: StableGlobVars) (node: Z) (startTime: Z) (waitTicks: Z) (node_responseTime: Z)  (PreH1 : (node_responseTime <= UINT64_MAX)) (PreH2 : (node_responseTime >= 0)) (PreH3 : (node_responseTime = (startTime + ((waitTicks * g ) ÷ 100 ) ))),
  (task_store sg &((node)  # "SortLinkList" ->ₛ "sortLinkNode") a )
  **  ((&((node)  # "SortLinkList" ->ₛ "responseTime")) # UInt64  |-> node_responseTime)
|--
  (storesortedLinkTaskNode task_store sg &((node)  # "SortLinkList" ->ₛ "sortLinkNode") ((@mksortedLinkNode Z) (a) ((startTime + ((waitTicks * g ) ÷ 100 ) ))) )
).

Definition OsAdd2SortLink_which_implies_wit_2_split_goal_spatial :=
forall (a: Z) (g: Z) (sg: StableGlobVars) (node: Z) (startTime: Z) (waitTicks: Z) (node_responseTime: Z)  (PreH1 : (node_responseTime <= UINT64_MAX)) (PreH2 : (node_responseTime >= 0)) (PreH3 : (node_responseTime = (startTime + ((waitTicks * g ) ÷ 100 ) ))),
  (task_store sg &((node)  # "SortLinkList" ->ₛ "sortLinkNode") a )
  **  ((&((node)  # "SortLinkList" ->ₛ "responseTime")) # UInt64  |-> node_responseTime)
|--
  (storesortedLinkTaskNode task_store sg &((node)  # "SortLinkList" ->ₛ "sortLinkNode") ((@mksortedLinkNode Z) (a) ((startTime + ((waitTicks * g ) ÷ 100 ) ))) )
.

(* Shallow FunAssertion specs for OsAddNode2SortLink. *)
Definition OsAddNode2SortLink_sig : FuncSig := ([ * struct "SortLinkAttribute";  * struct "SortLinkList"], void)%ctype.

Definition OsAddNode2SortLink_taskSpec : naive_C_Rules.Spec OsAddNode2SortLink_sig :=
  fun F =>
ALL (a: Z),
ALL (t: Z),
ALL (sg: StableGlobVars),
ALL (l: (@list (@DL_Node (@sortedLinkNode Z)))),
HoareFun ([ * struct "SortLinkAttribute";  * struct "SortLinkList"], void)%ctype
  (fun '((_ as sortLinkHead), (_ as sortList)) =>
  (EX (pu: Z)  (un: Z) ,
  “ (sortLinkHead = ( &( "g_taskSortLink" ) )) ”
  &&  ((&((sortList)  # "SortLinkList" ->ₛ "sortLinkNode" .ₛ "pstPrev")) # Ptr  |-> pu)
  **  ((&((sortList)  # "SortLinkList" ->ₛ "sortLinkNode" .ₛ "pstNext")) # Ptr  |-> un)
  **  (store_task_sorted_dll sg l )
  **  (storesortedLinkTaskNode task_store sg &((sortList)  # "SortLinkList" ->ₛ "sortLinkNode") ((@mksortedLinkNode Z) (a) (t)) )))
  (fun '((_ as sortLinkHead), (_ as sortList)) (_ : unit) =>
  (EX (l1: (@list (@DL_Node (@sortedLinkNode Z))))  (l2: (@list (@DL_Node (@sortedLinkNode Z)))) ,
  “ (l = ((@app (@DL_Node (@sortedLinkNode Z))) (l1) (l2))) ”
  &&  (store_task_sorted_dll sg ((@app (@DL_Node (@sortedLinkNode Z))) (l1) (((@cons (@DL_Node (@sortedLinkNode Z))) (((@Build_DL_Node (@sortedLinkNode Z)) (((@mksortedLinkNode Z) (a) (t))) (sortList))) (l2)))) )))
  F.

Definition OsAddNode2SortLink_highSpec : naive_C_Rules.Spec OsAddNode2SortLink_sig :=
  fun F =>
ALL A : Type,
ALL (a: A),
ALL (t: Z),
ALL (storeA: (Z -> (A -> Assertion))),
ALL (l: (@list (@DL_Node (@sortedLinkNode A)))),
HoareFun ([ * struct "SortLinkAttribute";  * struct "SortLinkList"], void)%ctype
  (fun '((_ as sortLinkHead), (_ as sortList)) =>
  (EX (pu: Z)  (un: Z) ,
  ((&((sortList)  # "SortLinkList" ->ₛ "sortLinkNode" .ₛ "pstPrev")) # Ptr  |-> pu)
  **  ((&((sortList)  # "SortLinkList" ->ₛ "sortLinkNode" .ₛ "pstNext")) # Ptr  |-> un)
  **  ((@store_sorted_dll A) storeA &((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink") l )
  **  ((@storesortedLinkNode A) storeA &((sortList)  # "SortLinkList" ->ₛ "sortLinkNode") ((@mksortedLinkNode A) (a) (t)) )))
  (fun '((_ as sortLinkHead), (_ as sortList)) (_ : unit) =>
  (EX (l1: (@list (@DL_Node (@sortedLinkNode A))))  (l2: (@list (@DL_Node (@sortedLinkNode A)))) ,
  “ (l = ((@app (@DL_Node (@sortedLinkNode A))) (l1) (l2))) ”
  &&  ((@store_sorted_dll A) storeA &((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink") ((@app (@DL_Node (@sortedLinkNode A))) (l1) (((@cons (@DL_Node (@sortedLinkNode A))) (((@Build_DL_Node (@sortedLinkNode A)) (((@mksortedLinkNode A) (a) (t))) (sortList))) (l2)))) )))
  F.

Definition OsAddNode2SortLink_highSpec_entail_taskSpec :=
forall (a: Z) (t: Z) (sg: StableGlobVars) (l: (@list (@DL_Node (@sortedLinkNode Z)))) (sortLinkHead: Z) (sortList: Z) ,
  (EX (pu: Z)  (un: Z) ,
  “ (sortLinkHead = ( &( "g_taskSortLink" ) )) ”
  &&  ((&((sortList)  # "SortLinkList" ->ₛ "sortLinkNode" .ₛ "pstPrev")) # Ptr  |-> pu)
  **  ((&((sortList)  # "SortLinkList" ->ₛ "sortLinkNode" .ₛ "pstNext")) # Ptr  |-> un)
  **  (store_task_sorted_dll sg l )
  **  (storesortedLinkTaskNode task_store sg &((sortList)  # "SortLinkList" ->ₛ "sortLinkNode") ((@mksortedLinkNode Z) (a) (t)) ))
|--
EX (A: Type) (a_2: A) (t_2: Z) (storeA: (Z -> (A -> Assertion))) (l_2: (@list (@DL_Node (@sortedLinkNode A)))) ,
  (EX (pu_2: Z)  (un_2: Z) ,
  ((&((sortList)  # "SortLinkList" ->ₛ "sortLinkNode" .ₛ "pstPrev")) # Ptr  |-> pu_2)
  **  ((&((sortList)  # "SortLinkList" ->ₛ "sortLinkNode" .ₛ "pstNext")) # Ptr  |-> un_2)
  **  ((@store_sorted_dll A) storeA &((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink") l_2 )
  **  ((@storesortedLinkNode A) storeA &((sortList)  # "SortLinkList" ->ₛ "sortLinkNode") ((@mksortedLinkNode A) (a_2) (t_2)) ))
  **
  (  (EX (l1_2: (@list (@DL_Node (@sortedLinkNode A))))  (l2_2: (@list (@DL_Node (@sortedLinkNode A)))) ,
  “ (l_2 = ((@app (@DL_Node (@sortedLinkNode A))) (l1_2) (l2_2))) ”
  &&  ((@store_sorted_dll A) storeA &((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink") ((@app (@DL_Node (@sortedLinkNode A))) (l1_2) (((@cons (@DL_Node (@sortedLinkNode A))) (((@Build_DL_Node (@sortedLinkNode A)) (((@mksortedLinkNode A) (a_2) (t_2))) (sortList))) (l2_2)))) ))
  -*
  (EX (l1: (@list (@DL_Node (@sortedLinkNode Z))))  (l2: (@list (@DL_Node (@sortedLinkNode Z)))) ,
  “ (l = ((@app (@DL_Node (@sortedLinkNode Z))) (l1) (l2))) ”
  &&  (store_task_sorted_dll sg ((@app (@DL_Node (@sortedLinkNode Z))) (l1) (((@cons (@DL_Node (@sortedLinkNode Z))) (((@Build_DL_Node (@sortedLinkNode Z)) (((@mksortedLinkNode Z) (a) (t))) (sortList))) (l2)))) )))
.

Module Type VC_Correct.

Include los_sortlink_Strategy_Correct.

Axiom proof_of_OsAdd2SortLink_safety_wit_1 : OsAdd2SortLink_safety_wit_1.
Axiom proof_of_OsAdd2SortLink_safety_wit_2 : OsAdd2SortLink_safety_wit_2.
Axiom proof_of_OsAdd2SortLink_return_wit_1 : OsAdd2SortLink_return_wit_1.
Axiom proof_of_OsAdd2SortLink_partial_solve_wit_1 : OsAdd2SortLink_partial_solve_wit_1.
Axiom proof_of_OsAdd2SortLink_partial_solve_wit_2_pure : OsAdd2SortLink_partial_solve_wit_2_pure.
Axiom proof_of_OsAdd2SortLink_partial_solve_wit_2 : OsAdd2SortLink_partial_solve_wit_2.
Axiom proof_of_OsAdd2SortLink_partial_solve_wit_3 : OsAdd2SortLink_partial_solve_wit_3.
Axiom proof_of_OsAdd2SortLink_which_implies_wit_1 : OsAdd2SortLink_which_implies_wit_1.
Axiom proof_of_OsAdd2SortLink_which_implies_wit_2 : OsAdd2SortLink_which_implies_wit_2.
Axiom proof_of_OsAddNode2SortLink_highSpec_entail_taskSpec : OsAddNode2SortLink_highSpec_entail_taskSpec.

End VC_Correct.
