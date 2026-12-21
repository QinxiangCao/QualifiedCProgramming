From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.Applications_human.LiteOS Require Import OsDeleteSortLink_c_program.
From SimpleC.EE.Applications_human Require Import los_sortlink_strategy_goal.
From SimpleC.EE.Applications_human Require Import los_sortlink_strategy_proof.
From SimpleC.EE.Applications_human.LiteOS Require Import OsDeleteSortLink_c_program_spec.
Import OsDeleteSortLink_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.glob_vars_and_defs.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.Los_Verify_State_def.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.sortlink.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.dll.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.tick_backup.
Local Open Scope sac_scope.

(*----- Function OsDeleteSortLink -----*)

Definition OsDeleteSortLink_safety_wit_1 :=
forall (A: Type) (x: Z) (t: Z) (o: Z) (g: Z) (storeA: (Z -> (A -> Assertion))) (a: A) (l1: (@list (@DL_Node (@sortedLinkNode A)))) (l2: (@list (@DL_Node (@sortedLinkNode A)))) (node: Z) (v: Z) (v_pstNext: Z) (v_2: Z) (v_pstPrev: Z)  (PreH1 : (v_pstNext = &(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode"))) (PreH2 : (v_pstPrev = &(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode"))) (PreH3 : ((@increasingSortedNode A) ((@app (@DL_Node (@sortedLinkNode A))) (l1) (((@cons (@DL_Node (@sortedLinkNode A))) (((@Build_DL_Node (@sortedLinkNode A)) (((@mksortedLinkNode A) (a) (t))) (node))) (l2)))) )),
  ((( &( "node" ) )) # Ptr  |-> node)
  **  (storeA &(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode") a )
  **  ((&(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "responseTime")) # UInt64  |-> t)
  **  ((&(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode" .ₛ "pstPrev")) # Ptr  |-> v)
  **  ((&(((RE_const (v) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstNext")) # Ptr  |-> v_pstNext)
  **  ((&(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode" .ₛ "pstNext")) # Ptr  |-> v_2)
  **  ((&(((RE_const (v_2) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstPrev")) # Ptr  |-> v_pstPrev)
  **  ((@dllseg_shift_rev (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) v_2 x ((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l2)) )
  **  ((@dllseg_shift (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) x v ((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l1)) )
  **  ((( &( "g_schedResponseTime" ) )) # UInt64  |-> g)
  **  ((( &( "OS_SCHED_MAX_RESPONSE_TIME" ) )) # UInt64  |-> o)
|--
  “ (1 <> (INT_MIN)) ”
.

Definition OsDeleteSortLink_safety_wit_2 :=
forall (A: Type) (x: Z) (t: Z) (o: Z) (g: Z) (storeA: (Z -> (A -> Assertion))) (a: A) (l1: (@list (@DL_Node (@sortedLinkNode A)))) (l2: (@list (@DL_Node (@sortedLinkNode A)))) (node: Z) (v: Z) (v_pstNext: Z) (v_2: Z) (v_pstPrev: Z)  (PreH1 : (v_pstNext = &(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode"))) (PreH2 : (v_pstPrev = &(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode"))) (PreH3 : ((@increasingSortedNode A) ((@app (@DL_Node (@sortedLinkNode A))) (l1) (((@cons (@DL_Node (@sortedLinkNode A))) (((@Build_DL_Node (@sortedLinkNode A)) (((@mksortedLinkNode A) (a) (t))) (node))) (l2)))) )),
  ((( &( "node" ) )) # Ptr  |-> node)
  **  (storeA &(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode") a )
  **  ((&(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "responseTime")) # UInt64  |-> t)
  **  ((&(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode" .ₛ "pstPrev")) # Ptr  |-> v)
  **  ((&(((RE_const (v) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstNext")) # Ptr  |-> v_pstNext)
  **  ((&(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode" .ₛ "pstNext")) # Ptr  |-> v_2)
  **  ((&(((RE_const (v_2) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstPrev")) # Ptr  |-> v_pstPrev)
  **  ((@dllseg_shift_rev (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) v_2 x ((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l2)) )
  **  ((@dllseg_shift (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) x v ((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l1)) )
  **  ((( &( "g_schedResponseTime" ) )) # UInt64  |-> g)
  **  ((( &( "OS_SCHED_MAX_RESPONSE_TIME" ) )) # UInt64  |-> o)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition OsDeleteSortLink_return_wit_1 :=
forall (A: Type) (x: Z) (t: Z) (o: Z) (g: Z) (storeA: (Z -> (A -> Assertion))) (a: A) (l1: (@list (@DL_Node (@sortedLinkNode A)))) (l2: (@list (@DL_Node (@sortedLinkNode A)))) (node: Z) (v_pstNext: Z) (v_pstPrev: Z) (v: Z) (v_2: Z)  (PreH1 : (v = 0)) (PreH2 : (v_2 = 0)) (PreH3 : (t <= g)) (PreH4 : (t <> (unsigned_last_nbits ((-1)) (64)))) (PreH5 : (v_pstNext = &(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode"))) (PreH6 : (v_pstPrev = &(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode"))) (PreH7 : ((@increasingSortedNode A) ((@app (@DL_Node (@sortedLinkNode A))) (l1) (((@cons (@DL_Node (@sortedLinkNode A))) (((@Build_DL_Node (@sortedLinkNode A)) (((@mksortedLinkNode A) (a) (t))) (node))) (l2)))) )),
  ((&(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode" .ₛ "pstPrev")) # Ptr  |-> v)
  **  ((&(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode" .ₛ "pstNext")) # Ptr  |-> v_2)
  **  ((@storesortedLinkNode A) storeA &(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode") ((@mksortedLinkNode A) (a) ((unsigned_last_nbits ((-1)) (64)))) )
  **  ((@store_sorted_dll A) storeA x ((@app (@DL_Node (@sortedLinkNode A))) (l1) (l2)) )
  **  ((( &( "g_schedResponseTime" ) )) # UInt64  |-> o)
  **  ((( &( "OS_SCHED_MAX_RESPONSE_TIME" ) )) # UInt64  |-> o)
|--
  EX (v_3: Z)  (v_4: Z) ,
  “ (t <> (unsigned_last_nbits ((-1)) (64))) ”
  &&  “ (t <= g) ”
  &&  “ (v_3 = 0) ”
  &&  “ (v_4 = 0) ”
  &&  ((( &( "g_schedResponseTime" ) )) # UInt64  |-> o)
  **  ((&(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode" .ₛ "pstPrev")) # Ptr  |-> v_3)
  **  ((&(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode" .ₛ "pstNext")) # Ptr  |-> v_4)
  **  ((@storesortedLinkNode A) storeA &(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode") ((@mksortedLinkNode A) (a) ((unsigned_last_nbits ((-1)) (64)))) )
  **  ((@store_sorted_dll A) storeA x ((@app (@DL_Node (@sortedLinkNode A))) (l1) (l2)) )
  **  ((( &( "OS_SCHED_MAX_RESPONSE_TIME" ) )) # UInt64  |-> o)
.

Definition OsDeleteSortLink_return_wit_2 :=
forall (A: Type) (x: Z) (t: Z) (o: Z) (g: Z) (storeA: (Z -> (A -> Assertion))) (a: A) (l1: (@list (@DL_Node (@sortedLinkNode A)))) (l2: (@list (@DL_Node (@sortedLinkNode A)))) (node: Z) (v_pstNext: Z) (v_pstPrev: Z) (v: Z) (v_2: Z)  (PreH1 : (v = 0)) (PreH2 : (v_2 = 0)) (PreH3 : (t > g)) (PreH4 : (t <> (unsigned_last_nbits ((-1)) (64)))) (PreH5 : (v_pstNext = &(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode"))) (PreH6 : (v_pstPrev = &(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode"))) (PreH7 : ((@increasingSortedNode A) ((@app (@DL_Node (@sortedLinkNode A))) (l1) (((@cons (@DL_Node (@sortedLinkNode A))) (((@Build_DL_Node (@sortedLinkNode A)) (((@mksortedLinkNode A) (a) (t))) (node))) (l2)))) )),
  ((&(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode" .ₛ "pstPrev")) # Ptr  |-> v)
  **  ((&(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode" .ₛ "pstNext")) # Ptr  |-> v_2)
  **  ((@storesortedLinkNode A) storeA &(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode") ((@mksortedLinkNode A) (a) ((unsigned_last_nbits ((-1)) (64)))) )
  **  ((@store_sorted_dll A) storeA x ((@app (@DL_Node (@sortedLinkNode A))) (l1) (l2)) )
  **  ((( &( "g_schedResponseTime" ) )) # UInt64  |-> g)
  **  ((( &( "OS_SCHED_MAX_RESPONSE_TIME" ) )) # UInt64  |-> o)
|--
  EX (v_3: Z)  (v_4: Z) ,
  “ (t <> (unsigned_last_nbits ((-1)) (64))) ”
  &&  “ (t > g) ”
  &&  “ (v_3 = 0) ”
  &&  “ (v_4 = 0) ”
  &&  ((( &( "g_schedResponseTime" ) )) # UInt64  |-> g)
  **  ((&(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode" .ₛ "pstPrev")) # Ptr  |-> v_3)
  **  ((&(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode" .ₛ "pstNext")) # Ptr  |-> v_4)
  **  ((@storesortedLinkNode A) storeA &(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode") ((@mksortedLinkNode A) (a) ((unsigned_last_nbits ((-1)) (64)))) )
  **  ((@store_sorted_dll A) storeA x ((@app (@DL_Node (@sortedLinkNode A))) (l1) (l2)) )
  **  ((( &( "OS_SCHED_MAX_RESPONSE_TIME" ) )) # UInt64  |-> o)
.

Definition OsDeleteSortLink_return_wit_3 :=
(
forall (A: Type) (x: Z) (t: Z) (o: Z) (g: Z) (storeA: (Z -> (A -> Assertion))) (a: A) (l1: (@list (@DL_Node (@sortedLinkNode A)))) (l2: (@list (@DL_Node (@sortedLinkNode A)))) (node: Z) (v: Z) (v_pstNext: Z) (v_2: Z) (v_pstPrev: Z)  (PreH1 : (t = (unsigned_last_nbits ((-1)) (64)))) (PreH2 : (v_pstNext = &(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode"))) (PreH3 : (v_pstPrev = &(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode"))) (PreH4 : ((@increasingSortedNode A) ((@app (@DL_Node (@sortedLinkNode A))) (l1) (((@cons (@DL_Node (@sortedLinkNode A))) (((@Build_DL_Node (@sortedLinkNode A)) (((@mksortedLinkNode A) (a) (t))) (node))) (l2)))) )),
  (storeA &(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode") a )
  **  ((&(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "responseTime")) # UInt64  |-> t)
  **  ((&(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode" .ₛ "pstPrev")) # Ptr  |-> v)
  **  ((&(((RE_const (v) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstNext")) # Ptr  |-> v_pstNext)
  **  ((&(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode" .ₛ "pstNext")) # Ptr  |-> v_2)
  **  ((&(((RE_const (v_2) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstPrev")) # Ptr  |-> v_pstPrev)
  **  ((@dllseg_shift_rev (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) v_2 x ((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l2)) )
  **  ((@dllseg_shift (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) x v ((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l1)) )
  **  ((( &( "g_schedResponseTime" ) )) # UInt64  |-> g)
  **  ((( &( "OS_SCHED_MAX_RESPONSE_TIME" ) )) # UInt64  |-> o)
|--
  “ (t = (unsigned_last_nbits ((-1)) (64))) ”
  &&  ((@store_sorted_dll A) storeA x ((@app (@DL_Node (@sortedLinkNode A))) (l1) (((@cons (@DL_Node (@sortedLinkNode A))) (((@Build_DL_Node (@sortedLinkNode A)) (((@mksortedLinkNode A) (a) (t))) (node))) (l2)))) )
  **  ((( &( "g_schedResponseTime" ) )) # UInt64  |-> g)
  **  ((( &( "OS_SCHED_MAX_RESPONSE_TIME" ) )) # UInt64  |-> o)
) \/
(
forall (A: Type) (x: Z) (t: Z) (storeA: (Z -> (A -> Assertion))) (a: A) (l1: (@list (@DL_Node (@sortedLinkNode A)))) (l2: (@list (@DL_Node (@sortedLinkNode A)))) (node: Z) (v: Z) (v_pstNext: Z) (v_2: Z) (v_pstPrev: Z)  (PreH1 : (t <= UINT64_MAX)) (PreH2 : (t >= 0)) (PreH3 : (t = (unsigned_last_nbits ((-1)) (64)))) (PreH4 : (v_pstNext = &(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode"))) (PreH5 : (v_pstPrev = &(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode"))) (PreH6 : ((@increasingSortedNode A) ((@app (@DL_Node (@sortedLinkNode A))) (l1) (((@cons (@DL_Node (@sortedLinkNode A))) (((@Build_DL_Node (@sortedLinkNode A)) (((@mksortedLinkNode A) (a) (t))) (node))) (l2)))) )),
  (storeA &(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode") a )
  **  ((&(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "responseTime")) # UInt64  |-> t)
  **  ((&(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode" .ₛ "pstPrev")) # Ptr  |-> v)
  **  ((&(((RE_const (v) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstNext")) # Ptr  |-> v_pstNext)
  **  ((&(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode" .ₛ "pstNext")) # Ptr  |-> v_2)
  **  ((&(((RE_const (v_2) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstPrev")) # Ptr  |-> v_pstPrev)
  **  ((@dllseg_shift_rev (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) v_2 x ((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l2)) )
  **  ((@dllseg_shift (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) x v ((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l1)) )
|--
  ((@store_sorted_dll A) storeA x ((@app (@DL_Node (@sortedLinkNode A))) (l1) (((@cons (@DL_Node (@sortedLinkNode A))) (((@Build_DL_Node (@sortedLinkNode A)) (((@mksortedLinkNode A) (a) (t))) (node))) (l2)))) )
).

Definition OsDeleteSortLink_return_wit_3_split_goal_spatial :=
forall (A: Type) (x: Z) (t: Z) (storeA: (Z -> (A -> Assertion))) (a: A) (l1: (@list (@DL_Node (@sortedLinkNode A)))) (l2: (@list (@DL_Node (@sortedLinkNode A)))) (node: Z) (v: Z) (v_pstNext: Z) (v_2: Z) (v_pstPrev: Z)  (PreH1 : (t <= UINT64_MAX)) (PreH2 : (t >= 0)) (PreH3 : (t = (unsigned_last_nbits ((-1)) (64)))) (PreH4 : (v_pstNext = &(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode"))) (PreH5 : (v_pstPrev = &(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode"))) (PreH6 : ((@increasingSortedNode A) ((@app (@DL_Node (@sortedLinkNode A))) (l1) (((@cons (@DL_Node (@sortedLinkNode A))) (((@Build_DL_Node (@sortedLinkNode A)) (((@mksortedLinkNode A) (a) (t))) (node))) (l2)))) )),
  (storeA &(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode") a )
  **  ((&(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "responseTime")) # UInt64  |-> t)
  **  ((&(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode" .ₛ "pstPrev")) # Ptr  |-> v)
  **  ((&(((RE_const (v) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstNext")) # Ptr  |-> v_pstNext)
  **  ((&(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode" .ₛ "pstNext")) # Ptr  |-> v_2)
  **  ((&(((RE_const (v_2) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstPrev")) # Ptr  |-> v_pstPrev)
  **  ((@dllseg_shift_rev (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) v_2 x ((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l2)) )
  **  ((@dllseg_shift (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) x v ((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l1)) )
|--
  ((@store_sorted_dll A) storeA x ((@app (@DL_Node (@sortedLinkNode A))) (l1) (((@cons (@DL_Node (@sortedLinkNode A))) (((@Build_DL_Node (@sortedLinkNode A)) (((@mksortedLinkNode A) (a) (t))) (node))) (l2)))) )
.

Definition OsDeleteSortLink_partial_solve_wit_1 :=
forall (A: Type) (x: Z) (t: Z) (o: Z) (g: Z) (storeA: (Z -> (A -> Assertion))) (a: A) (l1: (@list (@DL_Node (@sortedLinkNode A)))) (l2: (@list (@DL_Node (@sortedLinkNode A)))) (node: Z) ,
  ((( &( "g_schedResponseTime" ) )) # UInt64  |-> g)
  **  ((( &( "OS_SCHED_MAX_RESPONSE_TIME" ) )) # UInt64  |-> o)
  **  ((@store_sorted_dll A) storeA x ((@app (@DL_Node (@sortedLinkNode A))) (l1) (((@cons (@DL_Node (@sortedLinkNode A))) (((@Build_DL_Node (@sortedLinkNode A)) (((@mksortedLinkNode A) (a) (t))) (node))) (l2)))) )
|--
  ((@store_sorted_dll A) storeA x ((@app (@DL_Node (@sortedLinkNode A))) (l1) (((@cons (@DL_Node (@sortedLinkNode A))) (((@Build_DL_Node (@sortedLinkNode A)) (((@mksortedLinkNode A) (a) (t))) (node))) (l2)))) )
  **  ((( &( "g_schedResponseTime" ) )) # UInt64  |-> g)
  **  ((( &( "OS_SCHED_MAX_RESPONSE_TIME" ) )) # UInt64  |-> o)
.

Definition OsDeleteSortLink_partial_solve_wit_2 :=
forall (A: Type) (x: Z) (t: Z) (o: Z) (g: Z) (storeA: (Z -> (A -> Assertion))) (a: A) (l1: (@list (@DL_Node (@sortedLinkNode A)))) (l2: (@list (@DL_Node (@sortedLinkNode A)))) (node: Z)  (PreH1 : ((@increasingSortedNode A) ((@app (@DL_Node (@sortedLinkNode A))) (l1) (((@cons (@DL_Node (@sortedLinkNode A))) (((@Build_DL_Node (@sortedLinkNode A)) (((@mksortedLinkNode A) (a) (t))) (node))) (l2)))) )),
  ((@store_dll (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) x ((@app (@DL_Node (@sortedLinkNode A))) (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l1))) (((@cons (@DL_Node (@sortedLinkNode A))) (((@Build_DL_Node (@sortedLinkNode A)) (((@mksortedLinkNode A) (a) (t))) (&(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode")))) (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l2)))))) )
  **  ((( &( "g_schedResponseTime" ) )) # UInt64  |-> g)
  **  ((( &( "OS_SCHED_MAX_RESPONSE_TIME" ) )) # UInt64  |-> o)
|--
  “ ((@increasingSortedNode A) ((@app (@DL_Node (@sortedLinkNode A))) (l1) (((@cons (@DL_Node (@sortedLinkNode A))) (((@Build_DL_Node (@sortedLinkNode A)) (((@mksortedLinkNode A) (a) (t))) (node))) (l2)))) ) ”
  &&  ((@store_dll (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) x ((@app (@DL_Node (@sortedLinkNode A))) (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l1))) (((@cons (@DL_Node (@sortedLinkNode A))) (((@Build_DL_Node (@sortedLinkNode A)) (((@mksortedLinkNode A) (a) (t))) (&(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode")))) (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l2)))))) )
  **  ((( &( "g_schedResponseTime" ) )) # UInt64  |-> g)
  **  ((( &( "OS_SCHED_MAX_RESPONSE_TIME" ) )) # UInt64  |-> o)
.

Definition OsDeleteSortLink_partial_solve_wit_3 :=
forall (A: Type) (x: Z) (t: Z) (o: Z) (g: Z) (storeA: (Z -> (A -> Assertion))) (a: A) (l1: (@list (@DL_Node (@sortedLinkNode A)))) (l2: (@list (@DL_Node (@sortedLinkNode A)))) (node: Z) (v: Z) (v_pstNext: Z) (v_2: Z) (v_pstPrev: Z)  (PreH1 : (v_pstNext = &(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode"))) (PreH2 : (v_pstPrev = &(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode"))) (PreH3 : ((@increasingSortedNode A) ((@app (@DL_Node (@sortedLinkNode A))) (l1) (((@cons (@DL_Node (@sortedLinkNode A))) (((@Build_DL_Node (@sortedLinkNode A)) (((@mksortedLinkNode A) (a) (t))) (node))) (l2)))) )),
  ((&(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode" .ₛ "pstPrev")) # Ptr  |-> v)
  **  ((&(((RE_const (v) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstNext")) # Ptr  |-> v_pstNext)
  **  ((&(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode" .ₛ "pstNext")) # Ptr  |-> v_2)
  **  ((&(((RE_const (v_2) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstPrev")) # Ptr  |-> v_pstPrev)
  **  ((@dllseg_shift_rev (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) v_2 x ((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l2)) )
  **  ((@dllseg_shift (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) x v ((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l1)) )
  **  ((@storesortedLinkNode A) storeA &(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode") ((@mksortedLinkNode A) (a) (t)) )
  **  ((( &( "g_schedResponseTime" ) )) # UInt64  |-> g)
  **  ((( &( "OS_SCHED_MAX_RESPONSE_TIME" ) )) # UInt64  |-> o)
|--
  “ (v_pstNext = &(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode")) ”
  &&  “ (v_pstPrev = &(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode")) ”
  &&  “ ((@increasingSortedNode A) ((@app (@DL_Node (@sortedLinkNode A))) (l1) (((@cons (@DL_Node (@sortedLinkNode A))) (((@Build_DL_Node (@sortedLinkNode A)) (((@mksortedLinkNode A) (a) (t))) (node))) (l2)))) ) ”
  &&  ((@storesortedLinkNode A) storeA &(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode") ((@mksortedLinkNode A) (a) (t)) )
  **  ((&(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode" .ₛ "pstPrev")) # Ptr  |-> v)
  **  ((&(((RE_const (v) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstNext")) # Ptr  |-> v_pstNext)
  **  ((&(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode" .ₛ "pstNext")) # Ptr  |-> v_2)
  **  ((&(((RE_const (v_2) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstPrev")) # Ptr  |-> v_pstPrev)
  **  ((@dllseg_shift_rev (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) v_2 x ((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l2)) )
  **  ((@dllseg_shift (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) x v ((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l1)) )
  **  ((( &( "g_schedResponseTime" ) )) # UInt64  |-> g)
  **  ((( &( "OS_SCHED_MAX_RESPONSE_TIME" ) )) # UInt64  |-> o)
.

Definition OsDeleteSortLink_partial_solve_wit_4 :=
forall (A: Type) (x: Z) (t: Z) (o: Z) (g: Z) (storeA: (Z -> (A -> Assertion))) (a: A) (l1: (@list (@DL_Node (@sortedLinkNode A)))) (l2: (@list (@DL_Node (@sortedLinkNode A)))) (node: Z) (v: Z) (v_pstNext: Z) (v_2: Z) (v_pstPrev: Z)  (PreH1 : (t > g)) (PreH2 : (t <> (unsigned_last_nbits ((-1)) (64)))) (PreH3 : (v_pstNext = &(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode"))) (PreH4 : (v_pstPrev = &(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode"))) (PreH5 : ((@increasingSortedNode A) ((@app (@DL_Node (@sortedLinkNode A))) (l1) (((@cons (@DL_Node (@sortedLinkNode A))) (((@Build_DL_Node (@sortedLinkNode A)) (((@mksortedLinkNode A) (a) (t))) (node))) (l2)))) )),
  (storeA &(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode") a )
  **  ((&(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "responseTime")) # UInt64  |-> t)
  **  ((&(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode" .ₛ "pstPrev")) # Ptr  |-> v)
  **  ((&(((RE_const (v) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstNext")) # Ptr  |-> v_pstNext)
  **  ((&(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode" .ₛ "pstNext")) # Ptr  |-> v_2)
  **  ((&(((RE_const (v_2) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstPrev")) # Ptr  |-> v_pstPrev)
  **  ((@dllseg_shift_rev (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) v_2 x ((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l2)) )
  **  ((@dllseg_shift (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) x v ((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l1)) )
  **  ((( &( "g_schedResponseTime" ) )) # UInt64  |-> g)
  **  ((( &( "OS_SCHED_MAX_RESPONSE_TIME" ) )) # UInt64  |-> o)
|--
  “ ((@increasingSortedNode A) ((@app (@DL_Node (@sortedLinkNode A))) (l1) (((@cons (@DL_Node (@sortedLinkNode A))) (((@Build_DL_Node (@sortedLinkNode A)) (((@mksortedLinkNode A) (a) (t))) (node))) (l2)))) ) ”
  &&  “ (&(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode") = &(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode")) ”
  &&  “ (&(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode") = &(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode")) ”
  &&  “ (t > g) ”
  &&  “ (t <> (unsigned_last_nbits ((-1)) (64))) ”
  &&  “ (v_pstNext = &(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode")) ”
  &&  “ (v_pstPrev = &(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode")) ”
  &&  “ ((@increasingSortedNode A) ((@app (@DL_Node (@sortedLinkNode A))) (l1) (((@cons (@DL_Node (@sortedLinkNode A))) (((@Build_DL_Node (@sortedLinkNode A)) (((@mksortedLinkNode A) (a) (t))) (node))) (l2)))) ) ”
  &&  ((&(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode" .ₛ "pstPrev")) # Ptr  |-> v)
  **  ((&(((RE_const (v) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstNext")) # Ptr  |-> &(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode"))
  **  ((&(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode" .ₛ "pstNext")) # Ptr  |-> v_2)
  **  ((&(((RE_const (v_2) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstPrev")) # Ptr  |-> &(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode"))
  **  ((&(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "responseTime")) # UInt64  |-> t)
  **  ((@dllseg_shift_rev (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) v_2 x ((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l2)) )
  **  ((@dllseg_shift (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) x v ((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l1)) )
  **  (storeA &(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode") a )
  **  ((( &( "g_schedResponseTime" ) )) # UInt64  |-> g)
  **  ((( &( "OS_SCHED_MAX_RESPONSE_TIME" ) )) # UInt64  |-> o)
.

Definition OsDeleteSortLink_partial_solve_wit_5 :=
forall (A: Type) (x: Z) (t: Z) (o: Z) (g: Z) (storeA: (Z -> (A -> Assertion))) (a: A) (l1: (@list (@DL_Node (@sortedLinkNode A)))) (l2: (@list (@DL_Node (@sortedLinkNode A)))) (node: Z) (v: Z) (v_pstNext: Z) (v_2: Z) (v_pstPrev: Z)  (PreH1 : (t <= g)) (PreH2 : (t <> (unsigned_last_nbits ((-1)) (64)))) (PreH3 : (v_pstNext = &(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode"))) (PreH4 : (v_pstPrev = &(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode"))) (PreH5 : ((@increasingSortedNode A) ((@app (@DL_Node (@sortedLinkNode A))) (l1) (((@cons (@DL_Node (@sortedLinkNode A))) (((@Build_DL_Node (@sortedLinkNode A)) (((@mksortedLinkNode A) (a) (t))) (node))) (l2)))) )),
  (storeA &(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode") a )
  **  ((&(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "responseTime")) # UInt64  |-> t)
  **  ((&(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode" .ₛ "pstPrev")) # Ptr  |-> v)
  **  ((&(((RE_const (v) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstNext")) # Ptr  |-> v_pstNext)
  **  ((&(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode" .ₛ "pstNext")) # Ptr  |-> v_2)
  **  ((&(((RE_const (v_2) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstPrev")) # Ptr  |-> v_pstPrev)
  **  ((@dllseg_shift_rev (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) v_2 x ((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l2)) )
  **  ((@dllseg_shift (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) x v ((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l1)) )
  **  ((( &( "g_schedResponseTime" ) )) # UInt64  |-> o)
  **  ((( &( "OS_SCHED_MAX_RESPONSE_TIME" ) )) # UInt64  |-> o)
|--
  “ ((@increasingSortedNode A) ((@app (@DL_Node (@sortedLinkNode A))) (l1) (((@cons (@DL_Node (@sortedLinkNode A))) (((@Build_DL_Node (@sortedLinkNode A)) (((@mksortedLinkNode A) (a) (t))) (node))) (l2)))) ) ”
  &&  “ (&(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode") = &(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode")) ”
  &&  “ (&(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode") = &(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode")) ”
  &&  “ (t <= g) ”
  &&  “ (t <> (unsigned_last_nbits ((-1)) (64))) ”
  &&  “ (v_pstNext = &(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode")) ”
  &&  “ (v_pstPrev = &(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode")) ”
  &&  “ ((@increasingSortedNode A) ((@app (@DL_Node (@sortedLinkNode A))) (l1) (((@cons (@DL_Node (@sortedLinkNode A))) (((@Build_DL_Node (@sortedLinkNode A)) (((@mksortedLinkNode A) (a) (t))) (node))) (l2)))) ) ”
  &&  ((&(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode" .ₛ "pstPrev")) # Ptr  |-> v)
  **  ((&(((RE_const (v) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstNext")) # Ptr  |-> &(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode"))
  **  ((&(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode" .ₛ "pstNext")) # Ptr  |-> v_2)
  **  ((&(((RE_const (v_2) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstPrev")) # Ptr  |-> &(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode"))
  **  ((&(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "responseTime")) # UInt64  |-> t)
  **  ((@dllseg_shift_rev (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) v_2 x ((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l2)) )
  **  ((@dllseg_shift (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) x v ((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l1)) )
  **  (storeA &(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode") a )
  **  ((( &( "g_schedResponseTime" ) )) # UInt64  |-> o)
  **  ((( &( "OS_SCHED_MAX_RESPONSE_TIME" ) )) # UInt64  |-> o)
.

Definition OsDeleteSortLink_partial_solve_wit_6 :=
forall (A: Type) (x: Z) (t: Z) (o: Z) (g: Z) (storeA: (Z -> (A -> Assertion))) (a: A) (l1: (@list (@DL_Node (@sortedLinkNode A)))) (l2: (@list (@DL_Node (@sortedLinkNode A)))) (node: Z) (v_pstNext: Z) (v_pstPrev: Z)  (PreH1 : (t <= g)) (PreH2 : (t <> (unsigned_last_nbits ((-1)) (64)))) (PreH3 : (v_pstNext = &(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode"))) (PreH4 : (v_pstPrev = &(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode"))) (PreH5 : ((@increasingSortedNode A) ((@app (@DL_Node (@sortedLinkNode A))) (l1) (((@cons (@DL_Node (@sortedLinkNode A))) (((@Build_DL_Node (@sortedLinkNode A)) (((@mksortedLinkNode A) (a) (t))) (node))) (l2)))) )),
  ((@store_sorted_dll A) storeA x ((@app (@DL_Node (@sortedLinkNode A))) (l1) (((@cons (@DL_Node (@sortedLinkNode A))) (((@Build_DL_Node (@sortedLinkNode A)) (((@mksortedLinkNode A) (a) (t))) (node))) (l2)))) )
  **  ((( &( "g_schedResponseTime" ) )) # UInt64  |-> o)
  **  ((( &( "OS_SCHED_MAX_RESPONSE_TIME" ) )) # UInt64  |-> o)
|--
  “ (t <= g) ”
  &&  “ (t <> (unsigned_last_nbits ((-1)) (64))) ”
  &&  “ (v_pstNext = &(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode")) ”
  &&  “ (v_pstPrev = &(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode")) ”
  &&  “ ((@increasingSortedNode A) ((@app (@DL_Node (@sortedLinkNode A))) (l1) (((@cons (@DL_Node (@sortedLinkNode A))) (((@Build_DL_Node (@sortedLinkNode A)) (((@mksortedLinkNode A) (a) (t))) (node))) (l2)))) ) ”
  &&  ((@store_sorted_dll A) storeA x ((@app (@DL_Node (@sortedLinkNode A))) (l1) (((@cons (@DL_Node (@sortedLinkNode A))) (((@Build_DL_Node (@sortedLinkNode A)) (((@mksortedLinkNode A) (a) (t))) (node))) (l2)))) )
  **  ((( &( "g_schedResponseTime" ) )) # UInt64  |-> o)
  **  ((( &( "OS_SCHED_MAX_RESPONSE_TIME" ) )) # UInt64  |-> o)
.

Definition OsDeleteSortLink_partial_solve_wit_7 :=
forall (A: Type) (x: Z) (t: Z) (o: Z) (g: Z) (storeA: (Z -> (A -> Assertion))) (a: A) (l1: (@list (@DL_Node (@sortedLinkNode A)))) (l2: (@list (@DL_Node (@sortedLinkNode A)))) (node: Z) (v_pstNext: Z) (v_pstPrev: Z)  (PreH1 : (t > g)) (PreH2 : (t <> (unsigned_last_nbits ((-1)) (64)))) (PreH3 : (v_pstNext = &(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode"))) (PreH4 : (v_pstPrev = &(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode"))) (PreH5 : ((@increasingSortedNode A) ((@app (@DL_Node (@sortedLinkNode A))) (l1) (((@cons (@DL_Node (@sortedLinkNode A))) (((@Build_DL_Node (@sortedLinkNode A)) (((@mksortedLinkNode A) (a) (t))) (node))) (l2)))) )),
  ((@store_sorted_dll A) storeA x ((@app (@DL_Node (@sortedLinkNode A))) (l1) (((@cons (@DL_Node (@sortedLinkNode A))) (((@Build_DL_Node (@sortedLinkNode A)) (((@mksortedLinkNode A) (a) (t))) (node))) (l2)))) )
  **  ((( &( "g_schedResponseTime" ) )) # UInt64  |-> g)
  **  ((( &( "OS_SCHED_MAX_RESPONSE_TIME" ) )) # UInt64  |-> o)
|--
  “ (t > g) ”
  &&  “ (t <> (unsigned_last_nbits ((-1)) (64))) ”
  &&  “ (v_pstNext = &(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode")) ”
  &&  “ (v_pstPrev = &(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode")) ”
  &&  “ ((@increasingSortedNode A) ((@app (@DL_Node (@sortedLinkNode A))) (l1) (((@cons (@DL_Node (@sortedLinkNode A))) (((@Build_DL_Node (@sortedLinkNode A)) (((@mksortedLinkNode A) (a) (t))) (node))) (l2)))) ) ”
  &&  ((@store_sorted_dll A) storeA x ((@app (@DL_Node (@sortedLinkNode A))) (l1) (((@cons (@DL_Node (@sortedLinkNode A))) (((@Build_DL_Node (@sortedLinkNode A)) (((@mksortedLinkNode A) (a) (t))) (node))) (l2)))) )
  **  ((( &( "g_schedResponseTime" ) )) # UInt64  |-> g)
  **  ((( &( "OS_SCHED_MAX_RESPONSE_TIME" ) )) # UInt64  |-> o)
.

Definition OsDeleteSortLink_which_implies_wit_1 :=
(
forall (A: Type) (x: Z) (t: Z) (storeA: (Z -> (A -> Assertion))) (a: A) (l1: (@list (@DL_Node (@sortedLinkNode A)))) (l2: (@list (@DL_Node (@sortedLinkNode A)))) (node: Z) ,
  ((@store_sorted_dll A) storeA x ((@app (@DL_Node (@sortedLinkNode A))) (l1) (((@cons (@DL_Node (@sortedLinkNode A))) (((@Build_DL_Node (@sortedLinkNode A)) (((@mksortedLinkNode A) (a) (t))) (node))) (l2)))) )
|--
  “ ((@increasingSortedNode A) ((@app (@DL_Node (@sortedLinkNode A))) (l1) (((@cons (@DL_Node (@sortedLinkNode A))) (((@Build_DL_Node (@sortedLinkNode A)) (((@mksortedLinkNode A) (a) (t))) (node))) (l2)))) ) ”
  &&  ((@store_dll (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) x ((@app (@DL_Node (@sortedLinkNode A))) (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l1))) (((@cons (@DL_Node (@sortedLinkNode A))) (((@Build_DL_Node (@sortedLinkNode A)) (((@mksortedLinkNode A) (a) (t))) (&(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode")))) (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l2)))))) )
) \/
(
forall (A: Type) (x: Z) (t: Z) (storeA: (Z -> (A -> Assertion))) (a: A) (l1: (@list (@DL_Node (@sortedLinkNode A)))) (l2: (@list (@DL_Node (@sortedLinkNode A)))) (node: Z) ,
  ((@store_sorted_dll A) storeA x ((@app (@DL_Node (@sortedLinkNode A))) (l1) (((@cons (@DL_Node (@sortedLinkNode A))) (((@Build_DL_Node (@sortedLinkNode A)) (((@mksortedLinkNode A) (a) (t))) (node))) (l2)))) )
|--
  “ ((@increasingSortedNode A) ((@app (@DL_Node (@sortedLinkNode A))) (l1) (((@cons (@DL_Node (@sortedLinkNode A))) (((@Build_DL_Node (@sortedLinkNode A)) (((@mksortedLinkNode A) (a) (t))) (node))) (l2)))) ) ”
  &&  ((@store_dll (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) x ((@app (@DL_Node (@sortedLinkNode A))) (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l1))) (((@cons (@DL_Node (@sortedLinkNode A))) (((@Build_DL_Node (@sortedLinkNode A)) (((@mksortedLinkNode A) (a) (t))) (&(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode")))) (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l2)))))) )
).

Definition OsDeleteSortLink_which_implies_wit_1_split_goal_1 :=
forall (A: Type) (x: Z) (t: Z) (storeA: (Z -> (A -> Assertion))) (a: A) (l1: (@list (@DL_Node (@sortedLinkNode A)))) (l2: (@list (@DL_Node (@sortedLinkNode A)))) (node: Z) ,
  ((@store_sorted_dll A) storeA x ((@app (@DL_Node (@sortedLinkNode A))) (l1) (((@cons (@DL_Node (@sortedLinkNode A))) (((@Build_DL_Node (@sortedLinkNode A)) (((@mksortedLinkNode A) (a) (t))) (node))) (l2)))) )
|--
  “ ((@increasingSortedNode A) ((@app (@DL_Node (@sortedLinkNode A))) (l1) (((@cons (@DL_Node (@sortedLinkNode A))) (((@Build_DL_Node (@sortedLinkNode A)) (((@mksortedLinkNode A) (a) (t))) (node))) (l2)))) ) ”
.

Definition OsDeleteSortLink_which_implies_wit_1_split_goal_spatial :=
forall (A: Type) (x: Z) (t: Z) (storeA: (Z -> (A -> Assertion))) (a: A) (l1: (@list (@DL_Node (@sortedLinkNode A)))) (l2: (@list (@DL_Node (@sortedLinkNode A)))) (node: Z) ,
  ((@store_sorted_dll A) storeA x ((@app (@DL_Node (@sortedLinkNode A))) (l1) (((@cons (@DL_Node (@sortedLinkNode A))) (((@Build_DL_Node (@sortedLinkNode A)) (((@mksortedLinkNode A) (a) (t))) (node))) (l2)))) )
|--
  ((@store_dll (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) x ((@app (@DL_Node (@sortedLinkNode A))) (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l1))) (((@cons (@DL_Node (@sortedLinkNode A))) (((@Build_DL_Node (@sortedLinkNode A)) (((@mksortedLinkNode A) (a) (t))) (&(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode")))) (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l2)))))) )
.

Definition OsDeleteSortLink_which_implies_wit_2 :=
(
forall (A: Type) (x: Z) (t: Z) (storeA: (Z -> (A -> Assertion))) (a: A) (l1: (@list (@DL_Node (@sortedLinkNode A)))) (l2: (@list (@DL_Node (@sortedLinkNode A)))) (node: Z) ,
  ((@store_dll (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) x ((@app (@DL_Node (@sortedLinkNode A))) (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l1))) (((@cons (@DL_Node (@sortedLinkNode A))) (((@Build_DL_Node (@sortedLinkNode A)) (((@mksortedLinkNode A) (a) (t))) (&(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode")))) (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l2)))))) )
|--
  EX (v: Z)  (v_pstNext: Z)  (v_2: Z)  (v_pstPrev: Z) ,
  “ (v_pstNext = &(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode")) ”
  &&  “ (v_pstPrev = &(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode")) ”
  &&  ((&(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode" .ₛ "pstPrev")) # Ptr  |-> v)
  **  ((&(((RE_const (v) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstNext")) # Ptr  |-> v_pstNext)
  **  ((&(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode" .ₛ "pstNext")) # Ptr  |-> v_2)
  **  ((&(((RE_const (v_2) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstPrev")) # Ptr  |-> v_pstPrev)
  **  ((@dllseg_shift_rev (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) v_2 x ((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l2)) )
  **  ((@dllseg_shift (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) x v ((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l1)) )
  **  ((@storesortedLinkNode A) storeA &(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode") ((@mksortedLinkNode A) (a) (t)) )
) \/
(
forall (A: Type) (x: Z) (t: Z) (storeA: (Z -> (A -> Assertion))) (a: A) (l1: (@list (@DL_Node (@sortedLinkNode A)))) (l2: (@list (@DL_Node (@sortedLinkNode A)))) (node: Z) ,
  ((@store_dll (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) x ((@app (@DL_Node (@sortedLinkNode A))) (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l1))) (((@cons (@DL_Node (@sortedLinkNode A))) (((@Build_DL_Node (@sortedLinkNode A)) (((@mksortedLinkNode A) (a) (t))) (&(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode")))) (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l2)))))) )
|--
  EX (v: Z)  (v_2: Z) ,
  ((&(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode" .ₛ "pstPrev")) # Ptr  |-> v)
  **  ((&(((RE_const (v) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstNext")) # Ptr  |-> &(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode"))
  **  ((&(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode" .ₛ "pstNext")) # Ptr  |-> v_2)
  **  ((&(((RE_const (v_2) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstPrev")) # Ptr  |-> &(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode"))
  **  ((@dllseg_shift_rev (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) v_2 x ((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l2)) )
  **  ((@dllseg_shift (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) x v ((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l1)) )
  **  ((@storesortedLinkNode A) storeA &(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode") ((@mksortedLinkNode A) (a) (t)) )
).

Definition OsDeleteSortLink_which_implies_wit_3 :=
(
forall (A: Type) (t: Z) (storeA: (Z -> (A -> Assertion))) (a: A) (node: Z) ,
  ((@storesortedLinkNode A) storeA &(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode") ((@mksortedLinkNode A) (a) (t)) )
|--
  (storeA &(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode") a )
  **  ((&(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "responseTime")) # UInt64  |-> t)
) \/
(
forall (A: Type) (t: Z) (storeA: (Z -> (A -> Assertion))) (a: A) (node: Z) ,
  ((@storesortedLinkNode A) storeA &(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode") ((@mksortedLinkNode A) (a) (t)) )
|--
  (storeA &(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode") a )
  **  ((&(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "responseTime")) # UInt64  |-> t)
).

Definition OsDeleteSortLink_which_implies_wit_3_split_goal_spatial :=
forall (A: Type) (t: Z) (storeA: (Z -> (A -> Assertion))) (a: A) (node: Z) ,
  ((@storesortedLinkNode A) storeA &(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode") ((@mksortedLinkNode A) (a) (t)) )
|--
  (storeA &(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode") a )
  **  ((&(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "responseTime")) # UInt64  |-> t)
.

Definition OsDeleteSortLink_which_implies_wit_4 :=
(
forall (A: Type) (x: Z) (t: Z) (storeA: (Z -> (A -> Assertion))) (a: A) (l1: (@list (@DL_Node (@sortedLinkNode A)))) (l2: (@list (@DL_Node (@sortedLinkNode A)))) (node: Z) (v: Z) (v_pstNext: Z) (v_2: Z) (v_pstPrev: Z)  (PreH1 : ((@increasingSortedNode A) ((@app (@DL_Node (@sortedLinkNode A))) (l1) (((@cons (@DL_Node (@sortedLinkNode A))) (((@Build_DL_Node (@sortedLinkNode A)) (((@mksortedLinkNode A) (a) (t))) (node))) (l2)))) )) (PreH2 : (v_pstNext = &(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode"))) (PreH3 : (v_pstPrev = &(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode"))),
  ((&(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode" .ₛ "pstPrev")) # Ptr  |-> v)
  **  ((&(((RE_const (v) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstNext")) # Ptr  |-> v_pstNext)
  **  ((&(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode" .ₛ "pstNext")) # Ptr  |-> v_2)
  **  ((&(((RE_const (v_2) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstPrev")) # Ptr  |-> v_pstPrev)
  **  ((&(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "responseTime")) # UInt64  |-> t)
  **  ((@dllseg_shift_rev (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) v_2 x ((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l2)) )
  **  ((@dllseg_shift (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) x v ((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l1)) )
  **  (storeA &(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode") a )
|--
  ((@store_sorted_dll A) storeA x ((@app (@DL_Node (@sortedLinkNode A))) (l1) (((@cons (@DL_Node (@sortedLinkNode A))) (((@Build_DL_Node (@sortedLinkNode A)) (((@mksortedLinkNode A) (a) (t))) (node))) (l2)))) )
) \/
(
forall (A: Type) (x: Z) (t: Z) (storeA: (Z -> (A -> Assertion))) (a: A) (l1: (@list (@DL_Node (@sortedLinkNode A)))) (l2: (@list (@DL_Node (@sortedLinkNode A)))) (node: Z) (v: Z) (v_pstNext: Z) (v_2: Z) (v_pstPrev: Z)  (PreH1 : (t <= UINT64_MAX)) (PreH2 : (t >= 0)) (PreH3 : ((@increasingSortedNode A) ((@app (@DL_Node (@sortedLinkNode A))) (l1) (((@cons (@DL_Node (@sortedLinkNode A))) (((@Build_DL_Node (@sortedLinkNode A)) (((@mksortedLinkNode A) (a) (t))) (node))) (l2)))) )) (PreH4 : (v_pstNext = &(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode"))) (PreH5 : (v_pstPrev = &(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode"))),
  ((&(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode" .ₛ "pstPrev")) # Ptr  |-> v)
  **  ((&(((RE_const (v) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstNext")) # Ptr  |-> v_pstNext)
  **  ((&(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode" .ₛ "pstNext")) # Ptr  |-> v_2)
  **  ((&(((RE_const (v_2) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstPrev")) # Ptr  |-> v_pstPrev)
  **  ((&(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "responseTime")) # UInt64  |-> t)
  **  ((@dllseg_shift_rev (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) v_2 x ((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l2)) )
  **  ((@dllseg_shift (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) x v ((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l1)) )
  **  (storeA &(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode") a )
|--
  ((@store_sorted_dll A) storeA x ((@app (@DL_Node (@sortedLinkNode A))) (l1) (((@cons (@DL_Node (@sortedLinkNode A))) (((@Build_DL_Node (@sortedLinkNode A)) (((@mksortedLinkNode A) (a) (t))) (node))) (l2)))) )
).

Definition OsDeleteSortLink_which_implies_wit_4_split_goal_spatial :=
forall (A: Type) (x: Z) (t: Z) (storeA: (Z -> (A -> Assertion))) (a: A) (l1: (@list (@DL_Node (@sortedLinkNode A)))) (l2: (@list (@DL_Node (@sortedLinkNode A)))) (node: Z) (v: Z) (v_pstNext: Z) (v_2: Z) (v_pstPrev: Z)  (PreH1 : (t <= UINT64_MAX)) (PreH2 : (t >= 0)) (PreH3 : ((@increasingSortedNode A) ((@app (@DL_Node (@sortedLinkNode A))) (l1) (((@cons (@DL_Node (@sortedLinkNode A))) (((@Build_DL_Node (@sortedLinkNode A)) (((@mksortedLinkNode A) (a) (t))) (node))) (l2)))) )) (PreH4 : (v_pstNext = &(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode"))) (PreH5 : (v_pstPrev = &(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode"))),
  ((&(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode" .ₛ "pstPrev")) # Ptr  |-> v)
  **  ((&(((RE_const (v) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstNext")) # Ptr  |-> v_pstNext)
  **  ((&(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode" .ₛ "pstNext")) # Ptr  |-> v_2)
  **  ((&(((RE_const (v_2) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstPrev")) # Ptr  |-> v_pstPrev)
  **  ((&(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "responseTime")) # UInt64  |-> t)
  **  ((@dllseg_shift_rev (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) v_2 x ((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l2)) )
  **  ((@dllseg_shift (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) x v ((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l1)) )
  **  (storeA &(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode") a )
|--
  ((@store_sorted_dll A) storeA x ((@app (@DL_Node (@sortedLinkNode A))) (l1) (((@cons (@DL_Node (@sortedLinkNode A))) (((@Build_DL_Node (@sortedLinkNode A)) (((@mksortedLinkNode A) (a) (t))) (node))) (l2)))) )
.

Module Type VC_Correct.

Include los_sortlink_Strategy_Correct.

Axiom proof_of_OsDeleteSortLink_safety_wit_1 : OsDeleteSortLink_safety_wit_1.
Axiom proof_of_OsDeleteSortLink_safety_wit_2 : OsDeleteSortLink_safety_wit_2.
Axiom proof_of_OsDeleteSortLink_return_wit_1 : OsDeleteSortLink_return_wit_1.
Axiom proof_of_OsDeleteSortLink_return_wit_2 : OsDeleteSortLink_return_wit_2.
Axiom proof_of_OsDeleteSortLink_return_wit_3 : OsDeleteSortLink_return_wit_3.
Axiom proof_of_OsDeleteSortLink_partial_solve_wit_1 : OsDeleteSortLink_partial_solve_wit_1.
Axiom proof_of_OsDeleteSortLink_partial_solve_wit_2 : OsDeleteSortLink_partial_solve_wit_2.
Axiom proof_of_OsDeleteSortLink_partial_solve_wit_3 : OsDeleteSortLink_partial_solve_wit_3.
Axiom proof_of_OsDeleteSortLink_partial_solve_wit_4 : OsDeleteSortLink_partial_solve_wit_4.
Axiom proof_of_OsDeleteSortLink_partial_solve_wit_5 : OsDeleteSortLink_partial_solve_wit_5.
Axiom proof_of_OsDeleteSortLink_partial_solve_wit_6 : OsDeleteSortLink_partial_solve_wit_6.
Axiom proof_of_OsDeleteSortLink_partial_solve_wit_7 : OsDeleteSortLink_partial_solve_wit_7.
Axiom proof_of_OsDeleteSortLink_which_implies_wit_1 : OsDeleteSortLink_which_implies_wit_1.
Axiom proof_of_OsDeleteSortLink_which_implies_wit_2 : OsDeleteSortLink_which_implies_wit_2.
Axiom proof_of_OsDeleteSortLink_which_implies_wit_3 : OsDeleteSortLink_which_implies_wit_3.
Axiom proof_of_OsDeleteSortLink_which_implies_wit_4 : OsDeleteSortLink_which_implies_wit_4.

End VC_Correct.
