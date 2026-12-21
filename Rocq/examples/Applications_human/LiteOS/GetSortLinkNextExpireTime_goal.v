From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.Applications_human.LiteOS Require Import GetSortLinkNextExpireTime_c_program.
From SimpleC.EE.Applications_human Require Import los_sortlink_strategy_goal.
From SimpleC.EE.Applications_human Require Import los_sortlink_strategy_proof.
From SimpleC.EE.Applications_human.LiteOS Require Import GetSortLinkNextExpireTime_c_program_spec.
Import GetSortLinkNextExpireTime_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.glob_vars_and_defs.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.Los_Verify_State_def.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.sortlink.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.dll.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.tick_backup.
Local Open Scope sac_scope.

(*----- Function GetSortLinkNextExpireTime -----*)

Definition GetSortLinkNextExpireTime_safety_wit_1 :=
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (l: (@list (@DL_Node (@sortedLinkNode A)))) (sortHead: Z) (startTime: Z) (tickPrecision: Z) (retval: Z)  (PreH1 : (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) = (@nil (@DL_Node (@sortedLinkNode A))))) (PreH2 : (retval = 1)) (PreH3 : ((@increasingSortedNode A) l )) (PreH4 : ((startTime + tickPrecision ) <= ULLONG_MAX)) (PreH5 : (startTime >= 0)) (PreH6 : (startTime <= ULLONG_MAX)) (PreH7 : (tickPrecision >= 0)) (PreH8 : (tickPrecision <= ULLONG_MAX)) (PreH9 : (retval = 0)),
  ((@store_dll (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) &(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink") ((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) )
  **  ((( &( "sortHead" ) )) # Ptr  |-> sortHead)
  **  ((( &( "list" ) )) # Ptr  |-> ((@obtian_first_pointer A) (&(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink")) (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)))))
  **  ((( &( "head" ) )) # Ptr  |-> &(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink"))
  **  ((( &( "startTime" ) )) # UInt64  |-> startTime)
  **  ((( &( "tickPrecision" ) )) # UInt64  |-> tickPrecision)
  **  ((( &( "OS_SORT_LINK_UINT64_MAX" ) )) # UInt64  |-> ((2^64) - 1 ))
|--
  “ False ”
.

Definition GetSortLinkNextExpireTime_safety_wit_2 :=
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (l: (@list (@DL_Node (@sortedLinkNode A)))) (sortHead: Z) (startTime: Z) (tickPrecision: Z) (retval: Z) (a: (@DL_Node (@sortedLinkNode A))) (l1: (@list (@DL_Node (@sortedLinkNode A))))  (PreH1 : (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) <> (@nil (@DL_Node (@sortedLinkNode A))))) (PreH2 : (retval = 0)) (PreH3 : (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) = ((@cons (@DL_Node (@sortedLinkNode A))) (a) (l1)))) (PreH4 : ((@increasingSortedNode A) l )) (PreH5 : ((startTime + tickPrecision ) <= ULLONG_MAX)) (PreH6 : (startTime >= 0)) (PreH7 : (startTime <= ULLONG_MAX)) (PreH8 : (tickPrecision >= 0)) (PreH9 : (tickPrecision <= ULLONG_MAX)) (PreH10 : (retval <> 0)),
  ((@store_dll (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) &(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink") ((@cons (@DL_Node (@sortedLinkNode A))) (a) (l1)) )
  **  ((( &( "sortHead" ) )) # Ptr  |-> sortHead)
  **  ((( &( "list" ) )) # Ptr  |-> ((@obtian_first_pointer A) (&(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink")) (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)))))
  **  ((( &( "head" ) )) # Ptr  |-> &(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink"))
  **  ((( &( "startTime" ) )) # UInt64  |-> startTime)
  **  ((( &( "tickPrecision" ) )) # UInt64  |-> tickPrecision)
  **  ((( &( "OS_SORT_LINK_UINT64_MAX" ) )) # UInt64  |-> ((2^64) - 1 ))
|--
  “ False ”
.

Definition GetSortLinkNextExpireTime_entail_wit_1 :=
(
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (l: (@list (@DL_Node (@sortedLinkNode A)))) (sortHead: Z) (startTime: Z) (tickPrecision: Z) (pt: Z) (h: Z)  (PreH1 : ((@increasingSortedNode A) l )) (PreH2 : ((startTime + tickPrecision ) <= ULLONG_MAX)) (PreH3 : (startTime >= 0)) (PreH4 : (startTime <= ULLONG_MAX)) (PreH5 : (tickPrecision >= 0)) (PreH6 : (tickPrecision <= ULLONG_MAX)),
  ((( &( "list" ) )) # Ptr  |-> h)
  **  ((&(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink" .ₛ "pstNext")) # Ptr  |-> h)
  **  ((&(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink" .ₛ "pstPrev")) # Ptr  |-> pt)
  **  ((@dllseg (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) h &(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink") &(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink") pt ((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) )
  **  ((( &( "OS_SORT_LINK_UINT64_MAX" ) )) # UInt64  |-> ((2^64) - 1 ))
|--
  “ (((@obtian_first_pointer A) (&(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink")) (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)))) = ((@obtian_first_pointer A) (&(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink")) (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l))))) ”
  &&  “ ((@increasingSortedNode A) l ) ”
  &&  “ ((startTime + tickPrecision ) <= ULLONG_MAX) ”
  &&  “ (startTime >= 0) ”
  &&  “ (startTime <= ULLONG_MAX) ”
  &&  “ (tickPrecision >= 0) ”
  &&  “ (tickPrecision <= ULLONG_MAX) ”
  &&  ((( &( "list" ) )) # Ptr  |-> ((@obtian_first_pointer A) (&(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink")) (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)))))
  **  ((&(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink" .ₛ "pstNext")) # Ptr  |-> h)
  **  ((&(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink" .ₛ "pstPrev")) # Ptr  |-> pt)
  **  ((@dllseg (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) h &(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink") &(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink") pt ((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) )
  **  ((( &( "OS_SORT_LINK_UINT64_MAX" ) )) # UInt64  |-> ((2^64) - 1 ))
) \/
(
forall (A: Type) (l: (@list (@DL_Node (@sortedLinkNode A)))) (sortHead: Z) (startTime: Z) (tickPrecision: Z) (h: Z)  (PreH1 : ((@increasingSortedNode A) l )) (PreH2 : ((startTime + tickPrecision ) <= ULLONG_MAX)) (PreH3 : (startTime >= 0)) (PreH4 : (startTime <= ULLONG_MAX)) (PreH5 : (tickPrecision >= 0)) (PreH6 : (tickPrecision <= ULLONG_MAX)),
  TT && emp 
|--
  “ (h = ((@obtian_first_pointer A) (&(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink")) (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l))))) ”
  &&  emp
).

Definition GetSortLinkNextExpireTime_entail_wit_1_split_goal_1 :=
forall (A: Type) (l: (@list (@DL_Node (@sortedLinkNode A)))) (sortHead: Z) (startTime: Z) (tickPrecision: Z) (h: Z)  (PreH1 : ((@increasingSortedNode A) l )) (PreH2 : ((startTime + tickPrecision ) <= ULLONG_MAX)) (PreH3 : (startTime >= 0)) (PreH4 : (startTime <= ULLONG_MAX)) (PreH5 : (tickPrecision >= 0)) (PreH6 : (tickPrecision <= ULLONG_MAX)),
  (h = ((@obtian_first_pointer A) (&(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink")) (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)))))
.

Definition GetSortLinkNextExpireTime_entail_wit_2_1 :=
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (l: (@list (@DL_Node (@sortedLinkNode A)))) (sortHead: Z) (startTime: Z) (tickPrecision: Z) (retval: Z)  (PreH1 : (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) = (@nil (@DL_Node (@sortedLinkNode A))))) (PreH2 : (retval = 1)) (PreH3 : ((@increasingSortedNode A) l )) (PreH4 : ((startTime + tickPrecision ) <= ULLONG_MAX)) (PreH5 : (startTime >= 0)) (PreH6 : (startTime <= ULLONG_MAX)) (PreH7 : (tickPrecision >= 0)) (PreH8 : (tickPrecision <= ULLONG_MAX)) (PreH9 : (retval = 0)),
  ((@store_dll (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) &(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink") ((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) )
  **  ((( &( "OS_SORT_LINK_UINT64_MAX" ) )) # UInt64  |-> ((2^64) - 1 ))
|--
  EX (a: (@DL_Node (@sortedLinkNode A)))  (l1: (@list (@DL_Node (@sortedLinkNode A)))) ,
  “ (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) <> (@nil (@DL_Node (@sortedLinkNode A)))) ”
  &&  “ (retval = 0) ”
  &&  “ (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) = ((@cons (@DL_Node (@sortedLinkNode A))) (a) (l1))) ”
  &&  “ ((@increasingSortedNode A) l ) ”
  &&  “ ((startTime + tickPrecision ) <= ULLONG_MAX) ”
  &&  “ (startTime >= 0) ”
  &&  “ (startTime <= ULLONG_MAX) ”
  &&  “ (tickPrecision >= 0) ”
  &&  “ (tickPrecision <= ULLONG_MAX) ”
  &&  “ (retval = 0) ”
  &&  ((@store_dll (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) &(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink") ((@cons (@DL_Node (@sortedLinkNode A))) (a) (l1)) )
  **  ((( &( "OS_SORT_LINK_UINT64_MAX" ) )) # UInt64  |-> ((2^64) - 1 ))
.

Definition GetSortLinkNextExpireTime_entail_wit_2_2 :=
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (l: (@list (@DL_Node (@sortedLinkNode A)))) (sortHead: Z) (startTime: Z) (tickPrecision: Z) (retval: Z) (a: (@DL_Node (@sortedLinkNode A))) (l1: (@list (@DL_Node (@sortedLinkNode A))))  (PreH1 : (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) <> (@nil (@DL_Node (@sortedLinkNode A))))) (PreH2 : (retval = 0)) (PreH3 : (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) = ((@cons (@DL_Node (@sortedLinkNode A))) (a) (l1)))) (PreH4 : ((@increasingSortedNode A) l )) (PreH5 : ((startTime + tickPrecision ) <= ULLONG_MAX)) (PreH6 : (startTime >= 0)) (PreH7 : (startTime <= ULLONG_MAX)) (PreH8 : (tickPrecision >= 0)) (PreH9 : (tickPrecision <= ULLONG_MAX)) (PreH10 : (retval = 0)),
  ((@store_dll (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) &(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink") ((@cons (@DL_Node (@sortedLinkNode A))) (a) (l1)) )
  **  ((( &( "OS_SORT_LINK_UINT64_MAX" ) )) # UInt64  |-> ((2^64) - 1 ))
|--
  “ (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) <> (@nil (@DL_Node (@sortedLinkNode A)))) ”
  &&  “ (retval = 0) ”
  &&  “ (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) = ((@cons (@DL_Node (@sortedLinkNode A))) (a) (l1))) ”
  &&  “ ((@increasingSortedNode A) l ) ”
  &&  “ ((startTime + tickPrecision ) <= ULLONG_MAX) ”
  &&  “ (startTime >= 0) ”
  &&  “ (startTime <= ULLONG_MAX) ”
  &&  “ (tickPrecision >= 0) ”
  &&  “ (tickPrecision <= ULLONG_MAX) ”
  &&  “ (retval = 0) ”
  &&  ((@store_dll (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) &(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink") ((@cons (@DL_Node (@sortedLinkNode A))) (a) (l1)) )
  **  ((( &( "OS_SORT_LINK_UINT64_MAX" ) )) # UInt64  |-> ((2^64) - 1 ))
.

Definition GetSortLinkNextExpireTime_entail_wit_3_1 :=
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (l: (@list (@DL_Node (@sortedLinkNode A)))) (sortHead: Z) (startTime: Z) (tickPrecision: Z) (retval: Z)  (PreH1 : (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) = (@nil (@DL_Node (@sortedLinkNode A))))) (PreH2 : (retval = 1)) (PreH3 : ((@increasingSortedNode A) l )) (PreH4 : ((startTime + tickPrecision ) <= ULLONG_MAX)) (PreH5 : (startTime >= 0)) (PreH6 : (startTime <= ULLONG_MAX)) (PreH7 : (tickPrecision >= 0)) (PreH8 : (tickPrecision <= ULLONG_MAX)) (PreH9 : (retval <> 0)),
  ((@store_dll (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) &(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink") ((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) )
  **  ((( &( "OS_SORT_LINK_UINT64_MAX" ) )) # UInt64  |-> ((2^64) - 1 ))
|--
  “ (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) = (@nil (@DL_Node (@sortedLinkNode A)))) ”
  &&  “ (retval = 1) ”
  &&  “ ((@increasingSortedNode A) l ) ”
  &&  “ ((startTime + tickPrecision ) <= ULLONG_MAX) ”
  &&  “ (startTime >= 0) ”
  &&  “ (startTime <= ULLONG_MAX) ”
  &&  “ (tickPrecision >= 0) ”
  &&  “ (tickPrecision <= ULLONG_MAX) ”
  &&  “ (retval <> 0) ”
  &&  ((@store_dll (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) &(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink") ((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) )
  **  ((( &( "OS_SORT_LINK_UINT64_MAX" ) )) # UInt64  |-> ((2^64) - 1 ))
.

Definition GetSortLinkNextExpireTime_entail_wit_3_2 :=
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (l: (@list (@DL_Node (@sortedLinkNode A)))) (sortHead: Z) (startTime: Z) (tickPrecision: Z) (retval: Z) (a: (@DL_Node (@sortedLinkNode A))) (l1: (@list (@DL_Node (@sortedLinkNode A))))  (PreH1 : (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) <> (@nil (@DL_Node (@sortedLinkNode A))))) (PreH2 : (retval = 0)) (PreH3 : (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) = ((@cons (@DL_Node (@sortedLinkNode A))) (a) (l1)))) (PreH4 : ((@increasingSortedNode A) l )) (PreH5 : ((startTime + tickPrecision ) <= ULLONG_MAX)) (PreH6 : (startTime >= 0)) (PreH7 : (startTime <= ULLONG_MAX)) (PreH8 : (tickPrecision >= 0)) (PreH9 : (tickPrecision <= ULLONG_MAX)) (PreH10 : (retval <> 0)),
  ((@store_dll (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) &(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink") ((@cons (@DL_Node (@sortedLinkNode A))) (a) (l1)) )
  **  ((( &( "OS_SORT_LINK_UINT64_MAX" ) )) # UInt64  |-> ((2^64) - 1 ))
|--
  “ (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) = (@nil (@DL_Node (@sortedLinkNode A)))) ”
  &&  “ (retval = 1) ”
  &&  “ ((@increasingSortedNode A) l ) ”
  &&  “ ((startTime + tickPrecision ) <= ULLONG_MAX) ”
  &&  “ (startTime >= 0) ”
  &&  “ (startTime <= ULLONG_MAX) ”
  &&  “ (tickPrecision >= 0) ”
  &&  “ (tickPrecision <= ULLONG_MAX) ”
  &&  “ (retval <> 0) ”
  &&  ((@store_dll (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) &(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink") ((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) )
  **  ((( &( "OS_SORT_LINK_UINT64_MAX" ) )) # UInt64  |-> ((2^64) - 1 ))
.

Definition GetSortLinkNextExpireTime_return_wit_1 :=
(
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (l: (@list (@DL_Node (@sortedLinkNode A)))) (sortHead: Z) (startTime: Z) (tickPrecision: Z) (retval: Z) (a: (@DL_Node (@sortedLinkNode A))) (l1: (@list (@DL_Node (@sortedLinkNode A)))) (retval_2: Z) (pl: Z) (pt: Z)  (PreH1 : (((@responseTime A) (((@data (@sortedLinkNode A)) (a)))) > (unsigned_last_nbits ((startTime + tickPrecision )) (64)))) (PreH2 : (&(((RE_const (retval_2) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode") = ((@obtian_first_pointer A) (&(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink")) (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)))))) (PreH3 : (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) <> (@nil (@DL_Node (@sortedLinkNode A))))) (PreH4 : (retval = 0)) (PreH5 : (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) = ((@cons (@DL_Node (@sortedLinkNode A))) (a) (l1)))) (PreH6 : ((@increasingSortedNode A) l )) (PreH7 : ((startTime + tickPrecision ) <= ULLONG_MAX)) (PreH8 : (startTime >= 0)) (PreH9 : (startTime <= ULLONG_MAX)) (PreH10 : (tickPrecision >= 0)) (PreH11 : (tickPrecision <= ULLONG_MAX)) (PreH12 : (retval = 0)),
  (storeA &(((RE_const (retval_2) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode") ((@sl_data A) (((@data (@sortedLinkNode A)) (a)))) )
  **  ((&(((RE_const (retval_2) (FET_struct "SortLinkList"))) ->ₛ "responseTime")) # UInt64  |-> ((@responseTime A) (((@data (@sortedLinkNode A)) (a)))))
  **  ((&(((RE_const (retval_2) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode" .ₛ "pstNext")) # Ptr  |-> pl)
  **  ((&(((RE_const (retval_2) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode" .ₛ "pstPrev")) # Ptr  |-> &(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink"))
  **  ((&(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink" .ₛ "pstNext")) # Ptr  |-> &(((RE_const (retval_2) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode"))
  **  ((&(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink" .ₛ "pstPrev")) # Ptr  |-> pt)
  **  ((@dllseg (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) pl &(((RE_const (retval_2) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode") &(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink") pt l1 )
  **  ((( &( "OS_SORT_LINK_UINT64_MAX" ) )) # UInt64  |-> ((2^64) - 1 ))
|--
  “ (((@responseTime A) (((@data (@sortedLinkNode A)) (a)))) = ((@getFirstNodeExpireTime A) (l) (startTime) (tickPrecision))) ”
  &&  ((@store_sorted_dll A) storeA &(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink") l )
  **  ((( &( "OS_SORT_LINK_UINT64_MAX" ) )) # UInt64  |-> ((2^64) - 1 ))
) \/
(
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (l: (@list (@DL_Node (@sortedLinkNode A)))) (sortHead: Z) (startTime: Z) (tickPrecision: Z) (retval: Z) (a: (@DL_Node (@sortedLinkNode A))) (l1: (@list (@DL_Node (@sortedLinkNode A)))) (retval_2: Z) (pl: Z) (pt: Z)  (PreH1 : (((@responseTime A) (((@data (@sortedLinkNode A)) (a)))) <= UINT64_MAX)) (PreH2 : (((@responseTime A) (((@data (@sortedLinkNode A)) (a)))) >= 0)) (PreH3 : (((@responseTime A) (((@data (@sortedLinkNode A)) (a)))) > (unsigned_last_nbits ((startTime + tickPrecision )) (64)))) (PreH4 : (&(((RE_const (retval_2) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode") = ((@obtian_first_pointer A) (&(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink")) (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)))))) (PreH5 : (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) <> (@nil (@DL_Node (@sortedLinkNode A))))) (PreH6 : (retval = 0)) (PreH7 : (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) = ((@cons (@DL_Node (@sortedLinkNode A))) (a) (l1)))) (PreH8 : ((@increasingSortedNode A) l )) (PreH9 : ((startTime + tickPrecision ) <= ULLONG_MAX)) (PreH10 : (startTime >= 0)) (PreH11 : (startTime <= ULLONG_MAX)) (PreH12 : (tickPrecision >= 0)) (PreH13 : (tickPrecision <= ULLONG_MAX)) (PreH14 : (retval = 0)),
  (storeA &(((RE_const (retval_2) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode") ((@sl_data A) (((@data (@sortedLinkNode A)) (a)))) )
  **  ((&(((RE_const (retval_2) (FET_struct "SortLinkList"))) ->ₛ "responseTime")) # UInt64  |-> ((@responseTime A) (((@data (@sortedLinkNode A)) (a)))))
  **  ((&(((RE_const (retval_2) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode" .ₛ "pstNext")) # Ptr  |-> pl)
  **  ((&(((RE_const (retval_2) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode" .ₛ "pstPrev")) # Ptr  |-> &(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink"))
  **  ((&(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink" .ₛ "pstNext")) # Ptr  |-> &(((RE_const (retval_2) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode"))
  **  ((&(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink" .ₛ "pstPrev")) # Ptr  |-> pt)
  **  ((@dllseg (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) pl &(((RE_const (retval_2) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode") &(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink") pt l1 )
|--
  “ (((@responseTime A) (((@data (@sortedLinkNode A)) (a)))) = ((@getFirstNodeExpireTime A) (l) (startTime) (tickPrecision))) ”
  &&  ((@store_sorted_dll A) storeA &(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink") l )
).

Definition GetSortLinkNextExpireTime_return_wit_1_split_goal_1 :=
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (l: (@list (@DL_Node (@sortedLinkNode A)))) (sortHead: Z) (startTime: Z) (tickPrecision: Z) (retval: Z) (a: (@DL_Node (@sortedLinkNode A))) (l1: (@list (@DL_Node (@sortedLinkNode A)))) (retval_2: Z) (pl: Z) (pt: Z)  (PreH1 : (((@responseTime A) (((@data (@sortedLinkNode A)) (a)))) <= UINT64_MAX)) (PreH2 : (((@responseTime A) (((@data (@sortedLinkNode A)) (a)))) >= 0)) (PreH3 : (((@responseTime A) (((@data (@sortedLinkNode A)) (a)))) > (unsigned_last_nbits ((startTime + tickPrecision )) (64)))) (PreH4 : (&(((RE_const (retval_2) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode") = ((@obtian_first_pointer A) (&(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink")) (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)))))) (PreH5 : (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) <> (@nil (@DL_Node (@sortedLinkNode A))))) (PreH6 : (retval = 0)) (PreH7 : (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) = ((@cons (@DL_Node (@sortedLinkNode A))) (a) (l1)))) (PreH8 : ((@increasingSortedNode A) l )) (PreH9 : ((startTime + tickPrecision ) <= ULLONG_MAX)) (PreH10 : (startTime >= 0)) (PreH11 : (startTime <= ULLONG_MAX)) (PreH12 : (tickPrecision >= 0)) (PreH13 : (tickPrecision <= ULLONG_MAX)) (PreH14 : (retval = 0)),
  (storeA &(((RE_const (retval_2) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode") ((@sl_data A) (((@data (@sortedLinkNode A)) (a)))) )
  **  ((&(((RE_const (retval_2) (FET_struct "SortLinkList"))) ->ₛ "responseTime")) # UInt64  |-> ((@responseTime A) (((@data (@sortedLinkNode A)) (a)))))
  **  ((&(((RE_const (retval_2) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode" .ₛ "pstNext")) # Ptr  |-> pl)
  **  ((&(((RE_const (retval_2) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode" .ₛ "pstPrev")) # Ptr  |-> &(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink"))
  **  ((&(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink" .ₛ "pstNext")) # Ptr  |-> &(((RE_const (retval_2) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode"))
  **  ((&(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink" .ₛ "pstPrev")) # Ptr  |-> pt)
  **  ((@dllseg (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) pl &(((RE_const (retval_2) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode") &(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink") pt l1 )
|--
  “ (((@responseTime A) (((@data (@sortedLinkNode A)) (a)))) = ((@getFirstNodeExpireTime A) (l) (startTime) (tickPrecision))) ”
.

Definition GetSortLinkNextExpireTime_return_wit_1_split_goal_spatial :=
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (l: (@list (@DL_Node (@sortedLinkNode A)))) (sortHead: Z) (startTime: Z) (tickPrecision: Z) (retval: Z) (a: (@DL_Node (@sortedLinkNode A))) (l1: (@list (@DL_Node (@sortedLinkNode A)))) (retval_2: Z) (pl: Z) (pt: Z)  (PreH1 : (((@responseTime A) (((@data (@sortedLinkNode A)) (a)))) <= UINT64_MAX)) (PreH2 : (((@responseTime A) (((@data (@sortedLinkNode A)) (a)))) >= 0)) (PreH3 : (((@responseTime A) (((@data (@sortedLinkNode A)) (a)))) > (unsigned_last_nbits ((startTime + tickPrecision )) (64)))) (PreH4 : (&(((RE_const (retval_2) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode") = ((@obtian_first_pointer A) (&(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink")) (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)))))) (PreH5 : (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) <> (@nil (@DL_Node (@sortedLinkNode A))))) (PreH6 : (retval = 0)) (PreH7 : (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) = ((@cons (@DL_Node (@sortedLinkNode A))) (a) (l1)))) (PreH8 : ((@increasingSortedNode A) l )) (PreH9 : ((startTime + tickPrecision ) <= ULLONG_MAX)) (PreH10 : (startTime >= 0)) (PreH11 : (startTime <= ULLONG_MAX)) (PreH12 : (tickPrecision >= 0)) (PreH13 : (tickPrecision <= ULLONG_MAX)) (PreH14 : (retval = 0)),
  (storeA &(((RE_const (retval_2) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode") ((@sl_data A) (((@data (@sortedLinkNode A)) (a)))) )
  **  ((&(((RE_const (retval_2) (FET_struct "SortLinkList"))) ->ₛ "responseTime")) # UInt64  |-> ((@responseTime A) (((@data (@sortedLinkNode A)) (a)))))
  **  ((&(((RE_const (retval_2) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode" .ₛ "pstNext")) # Ptr  |-> pl)
  **  ((&(((RE_const (retval_2) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode" .ₛ "pstPrev")) # Ptr  |-> &(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink"))
  **  ((&(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink" .ₛ "pstNext")) # Ptr  |-> &(((RE_const (retval_2) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode"))
  **  ((&(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink" .ₛ "pstPrev")) # Ptr  |-> pt)
  **  ((@dllseg (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) pl &(((RE_const (retval_2) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode") &(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink") pt l1 )
|--
  ((@store_sorted_dll A) storeA &(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink") l )
.

Definition GetSortLinkNextExpireTime_return_wit_2 :=
(
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (l: (@list (@DL_Node (@sortedLinkNode A)))) (sortHead: Z) (startTime: Z) (tickPrecision: Z) (retval: Z) (a: (@DL_Node (@sortedLinkNode A))) (l1: (@list (@DL_Node (@sortedLinkNode A)))) (retval_2: Z) (pl: Z) (pt: Z)  (PreH1 : (((@responseTime A) (((@data (@sortedLinkNode A)) (a)))) <= (unsigned_last_nbits ((startTime + tickPrecision )) (64)))) (PreH2 : (&(((RE_const (retval_2) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode") = ((@obtian_first_pointer A) (&(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink")) (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)))))) (PreH3 : (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) <> (@nil (@DL_Node (@sortedLinkNode A))))) (PreH4 : (retval = 0)) (PreH5 : (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) = ((@cons (@DL_Node (@sortedLinkNode A))) (a) (l1)))) (PreH6 : ((@increasingSortedNode A) l )) (PreH7 : ((startTime + tickPrecision ) <= ULLONG_MAX)) (PreH8 : (startTime >= 0)) (PreH9 : (startTime <= ULLONG_MAX)) (PreH10 : (tickPrecision >= 0)) (PreH11 : (tickPrecision <= ULLONG_MAX)) (PreH12 : (retval = 0)),
  (storeA &(((RE_const (retval_2) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode") ((@sl_data A) (((@data (@sortedLinkNode A)) (a)))) )
  **  ((&(((RE_const (retval_2) (FET_struct "SortLinkList"))) ->ₛ "responseTime")) # UInt64  |-> ((@responseTime A) (((@data (@sortedLinkNode A)) (a)))))
  **  ((&(((RE_const (retval_2) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode" .ₛ "pstNext")) # Ptr  |-> pl)
  **  ((&(((RE_const (retval_2) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode" .ₛ "pstPrev")) # Ptr  |-> &(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink"))
  **  ((&(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink" .ₛ "pstNext")) # Ptr  |-> &(((RE_const (retval_2) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode"))
  **  ((&(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink" .ₛ "pstPrev")) # Ptr  |-> pt)
  **  ((@dllseg (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) pl &(((RE_const (retval_2) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode") &(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink") pt l1 )
  **  ((( &( "OS_SORT_LINK_UINT64_MAX" ) )) # UInt64  |-> ((2^64) - 1 ))
|--
  “ ((unsigned_last_nbits ((startTime + tickPrecision )) (64)) = ((@getFirstNodeExpireTime A) (l) (startTime) (tickPrecision))) ”
  &&  ((@store_sorted_dll A) storeA &(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink") l )
  **  ((( &( "OS_SORT_LINK_UINT64_MAX" ) )) # UInt64  |-> ((2^64) - 1 ))
) \/
(
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (l: (@list (@DL_Node (@sortedLinkNode A)))) (sortHead: Z) (startTime: Z) (tickPrecision: Z) (retval: Z) (a: (@DL_Node (@sortedLinkNode A))) (l1: (@list (@DL_Node (@sortedLinkNode A)))) (retval_2: Z) (pl: Z) (pt: Z)  (PreH1 : (((@responseTime A) (((@data (@sortedLinkNode A)) (a)))) <= UINT64_MAX)) (PreH2 : (((@responseTime A) (((@data (@sortedLinkNode A)) (a)))) >= 0)) (PreH3 : (((@responseTime A) (((@data (@sortedLinkNode A)) (a)))) <= (unsigned_last_nbits ((startTime + tickPrecision )) (64)))) (PreH4 : (&(((RE_const (retval_2) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode") = ((@obtian_first_pointer A) (&(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink")) (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)))))) (PreH5 : (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) <> (@nil (@DL_Node (@sortedLinkNode A))))) (PreH6 : (retval = 0)) (PreH7 : (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) = ((@cons (@DL_Node (@sortedLinkNode A))) (a) (l1)))) (PreH8 : ((@increasingSortedNode A) l )) (PreH9 : ((startTime + tickPrecision ) <= ULLONG_MAX)) (PreH10 : (startTime >= 0)) (PreH11 : (startTime <= ULLONG_MAX)) (PreH12 : (tickPrecision >= 0)) (PreH13 : (tickPrecision <= ULLONG_MAX)) (PreH14 : (retval = 0)),
  (storeA &(((RE_const (retval_2) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode") ((@sl_data A) (((@data (@sortedLinkNode A)) (a)))) )
  **  ((&(((RE_const (retval_2) (FET_struct "SortLinkList"))) ->ₛ "responseTime")) # UInt64  |-> ((@responseTime A) (((@data (@sortedLinkNode A)) (a)))))
  **  ((&(((RE_const (retval_2) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode" .ₛ "pstNext")) # Ptr  |-> pl)
  **  ((&(((RE_const (retval_2) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode" .ₛ "pstPrev")) # Ptr  |-> &(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink"))
  **  ((&(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink" .ₛ "pstNext")) # Ptr  |-> &(((RE_const (retval_2) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode"))
  **  ((&(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink" .ₛ "pstPrev")) # Ptr  |-> pt)
  **  ((@dllseg (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) pl &(((RE_const (retval_2) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode") &(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink") pt l1 )
|--
  “ ((unsigned_last_nbits ((startTime + tickPrecision )) (64)) = ((@getFirstNodeExpireTime A) (l) (startTime) (tickPrecision))) ”
  &&  ((@store_sorted_dll A) storeA &(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink") l )
).

Definition GetSortLinkNextExpireTime_return_wit_2_split_goal_1 :=
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (l: (@list (@DL_Node (@sortedLinkNode A)))) (sortHead: Z) (startTime: Z) (tickPrecision: Z) (retval: Z) (a: (@DL_Node (@sortedLinkNode A))) (l1: (@list (@DL_Node (@sortedLinkNode A)))) (retval_2: Z) (pl: Z) (pt: Z)  (PreH1 : (((@responseTime A) (((@data (@sortedLinkNode A)) (a)))) <= UINT64_MAX)) (PreH2 : (((@responseTime A) (((@data (@sortedLinkNode A)) (a)))) >= 0)) (PreH3 : (((@responseTime A) (((@data (@sortedLinkNode A)) (a)))) <= (unsigned_last_nbits ((startTime + tickPrecision )) (64)))) (PreH4 : (&(((RE_const (retval_2) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode") = ((@obtian_first_pointer A) (&(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink")) (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)))))) (PreH5 : (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) <> (@nil (@DL_Node (@sortedLinkNode A))))) (PreH6 : (retval = 0)) (PreH7 : (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) = ((@cons (@DL_Node (@sortedLinkNode A))) (a) (l1)))) (PreH8 : ((@increasingSortedNode A) l )) (PreH9 : ((startTime + tickPrecision ) <= ULLONG_MAX)) (PreH10 : (startTime >= 0)) (PreH11 : (startTime <= ULLONG_MAX)) (PreH12 : (tickPrecision >= 0)) (PreH13 : (tickPrecision <= ULLONG_MAX)) (PreH14 : (retval = 0)),
  (storeA &(((RE_const (retval_2) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode") ((@sl_data A) (((@data (@sortedLinkNode A)) (a)))) )
  **  ((&(((RE_const (retval_2) (FET_struct "SortLinkList"))) ->ₛ "responseTime")) # UInt64  |-> ((@responseTime A) (((@data (@sortedLinkNode A)) (a)))))
  **  ((&(((RE_const (retval_2) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode" .ₛ "pstNext")) # Ptr  |-> pl)
  **  ((&(((RE_const (retval_2) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode" .ₛ "pstPrev")) # Ptr  |-> &(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink"))
  **  ((&(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink" .ₛ "pstNext")) # Ptr  |-> &(((RE_const (retval_2) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode"))
  **  ((&(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink" .ₛ "pstPrev")) # Ptr  |-> pt)
  **  ((@dllseg (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) pl &(((RE_const (retval_2) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode") &(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink") pt l1 )
|--
  “ ((unsigned_last_nbits ((startTime + tickPrecision )) (64)) = ((@getFirstNodeExpireTime A) (l) (startTime) (tickPrecision))) ”
.

Definition GetSortLinkNextExpireTime_return_wit_2_split_goal_spatial :=
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (l: (@list (@DL_Node (@sortedLinkNode A)))) (sortHead: Z) (startTime: Z) (tickPrecision: Z) (retval: Z) (a: (@DL_Node (@sortedLinkNode A))) (l1: (@list (@DL_Node (@sortedLinkNode A)))) (retval_2: Z) (pl: Z) (pt: Z)  (PreH1 : (((@responseTime A) (((@data (@sortedLinkNode A)) (a)))) <= UINT64_MAX)) (PreH2 : (((@responseTime A) (((@data (@sortedLinkNode A)) (a)))) >= 0)) (PreH3 : (((@responseTime A) (((@data (@sortedLinkNode A)) (a)))) <= (unsigned_last_nbits ((startTime + tickPrecision )) (64)))) (PreH4 : (&(((RE_const (retval_2) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode") = ((@obtian_first_pointer A) (&(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink")) (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)))))) (PreH5 : (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) <> (@nil (@DL_Node (@sortedLinkNode A))))) (PreH6 : (retval = 0)) (PreH7 : (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) = ((@cons (@DL_Node (@sortedLinkNode A))) (a) (l1)))) (PreH8 : ((@increasingSortedNode A) l )) (PreH9 : ((startTime + tickPrecision ) <= ULLONG_MAX)) (PreH10 : (startTime >= 0)) (PreH11 : (startTime <= ULLONG_MAX)) (PreH12 : (tickPrecision >= 0)) (PreH13 : (tickPrecision <= ULLONG_MAX)) (PreH14 : (retval = 0)),
  (storeA &(((RE_const (retval_2) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode") ((@sl_data A) (((@data (@sortedLinkNode A)) (a)))) )
  **  ((&(((RE_const (retval_2) (FET_struct "SortLinkList"))) ->ₛ "responseTime")) # UInt64  |-> ((@responseTime A) (((@data (@sortedLinkNode A)) (a)))))
  **  ((&(((RE_const (retval_2) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode" .ₛ "pstNext")) # Ptr  |-> pl)
  **  ((&(((RE_const (retval_2) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode" .ₛ "pstPrev")) # Ptr  |-> &(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink"))
  **  ((&(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink" .ₛ "pstNext")) # Ptr  |-> &(((RE_const (retval_2) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode"))
  **  ((&(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink" .ₛ "pstPrev")) # Ptr  |-> pt)
  **  ((@dllseg (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) pl &(((RE_const (retval_2) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode") &(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink") pt l1 )
|--
  ((@store_sorted_dll A) storeA &(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink") l )
.

Definition GetSortLinkNextExpireTime_return_wit_3 :=
(
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (l: (@list (@DL_Node (@sortedLinkNode A)))) (sortHead: Z) (startTime: Z) (tickPrecision: Z) (retval: Z)  (PreH1 : (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) = (@nil (@DL_Node (@sortedLinkNode A))))) (PreH2 : (retval = 1)) (PreH3 : ((@increasingSortedNode A) l )) (PreH4 : ((startTime + tickPrecision ) <= ULLONG_MAX)) (PreH5 : (startTime >= 0)) (PreH6 : (startTime <= ULLONG_MAX)) (PreH7 : (tickPrecision >= 0)) (PreH8 : (tickPrecision <= ULLONG_MAX)) (PreH9 : (retval <> 0)),
  ((@store_dll (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) &(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink") ((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) )
  **  ((( &( "OS_SORT_LINK_UINT64_MAX" ) )) # UInt64  |-> ((2^64) - 1 ))
|--
  “ ((((2^64) - 1 ) - tickPrecision ) = ((@getFirstNodeExpireTime A) (l) (startTime) (tickPrecision))) ”
  &&  ((@store_sorted_dll A) storeA &(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink") l )
  **  ((( &( "OS_SORT_LINK_UINT64_MAX" ) )) # UInt64  |-> ((2^64) - 1 ))
) \/
(
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (l: (@list (@DL_Node (@sortedLinkNode A)))) (sortHead: Z) (startTime: Z) (tickPrecision: Z) (retval: Z)  (PreH1 : (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) = (@nil (@DL_Node (@sortedLinkNode A))))) (PreH2 : (retval = 1)) (PreH3 : ((@increasingSortedNode A) l )) (PreH4 : ((startTime + tickPrecision ) <= ULLONG_MAX)) (PreH5 : (startTime >= 0)) (PreH6 : (startTime <= ULLONG_MAX)) (PreH7 : (tickPrecision >= 0)) (PreH8 : (tickPrecision <= ULLONG_MAX)) (PreH9 : (retval <> 0)),
  ((@store_dll (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) &(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink") ((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) )
|--
  “ ((((2^64) - 1 ) - tickPrecision ) = ((@getFirstNodeExpireTime A) (l) (startTime) (tickPrecision))) ”
  &&  ((@store_sorted_dll A) storeA &(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink") l )
).

Definition GetSortLinkNextExpireTime_return_wit_3_split_goal_1 :=
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (l: (@list (@DL_Node (@sortedLinkNode A)))) (sortHead: Z) (startTime: Z) (tickPrecision: Z) (retval: Z)  (PreH1 : (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) = (@nil (@DL_Node (@sortedLinkNode A))))) (PreH2 : (retval = 1)) (PreH3 : ((@increasingSortedNode A) l )) (PreH4 : ((startTime + tickPrecision ) <= ULLONG_MAX)) (PreH5 : (startTime >= 0)) (PreH6 : (startTime <= ULLONG_MAX)) (PreH7 : (tickPrecision >= 0)) (PreH8 : (tickPrecision <= ULLONG_MAX)) (PreH9 : (retval <> 0)),
  ((@store_dll (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) &(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink") ((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) )
|--
  “ ((((2^64) - 1 ) - tickPrecision ) = ((@getFirstNodeExpireTime A) (l) (startTime) (tickPrecision))) ”
.

Definition GetSortLinkNextExpireTime_return_wit_3_split_goal_spatial :=
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (l: (@list (@DL_Node (@sortedLinkNode A)))) (sortHead: Z) (startTime: Z) (tickPrecision: Z) (retval: Z)  (PreH1 : (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) = (@nil (@DL_Node (@sortedLinkNode A))))) (PreH2 : (retval = 1)) (PreH3 : ((@increasingSortedNode A) l )) (PreH4 : ((startTime + tickPrecision ) <= ULLONG_MAX)) (PreH5 : (startTime >= 0)) (PreH6 : (startTime <= ULLONG_MAX)) (PreH7 : (tickPrecision >= 0)) (PreH8 : (tickPrecision <= ULLONG_MAX)) (PreH9 : (retval <> 0)),
  ((@store_dll (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) &(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink") ((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) )
|--
  ((@store_sorted_dll A) storeA &(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink") l )
.

Definition GetSortLinkNextExpireTime_partial_solve_wit_1 :=
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (l: (@list (@DL_Node (@sortedLinkNode A)))) (sortHead: Z) (startTime: Z) (tickPrecision: Z)  (PreH1 : ((startTime + tickPrecision ) <= ULLONG_MAX)) (PreH2 : (startTime >= 0)) (PreH3 : (startTime <= ULLONG_MAX)) (PreH4 : (tickPrecision >= 0)) (PreH5 : (tickPrecision <= ULLONG_MAX)),
  ((@store_sorted_dll A) storeA &(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink") l )
  **  ((( &( "OS_SORT_LINK_UINT64_MAX" ) )) # UInt64  |-> ((2^64) - 1 ))
|--
  “ ((startTime + tickPrecision ) <= ULLONG_MAX) ”
  &&  “ (startTime >= 0) ”
  &&  “ (startTime <= ULLONG_MAX) ”
  &&  “ (tickPrecision >= 0) ”
  &&  “ (tickPrecision <= ULLONG_MAX) ”
  &&  ((@store_sorted_dll A) storeA &(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink") l )
  **  ((( &( "OS_SORT_LINK_UINT64_MAX" ) )) # UInt64  |-> ((2^64) - 1 ))
.

Definition GetSortLinkNextExpireTime_partial_solve_wit_2 :=
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (l: (@list (@DL_Node (@sortedLinkNode A)))) (sortHead: Z) (startTime: Z) (tickPrecision: Z) (pt: Z) (h: Z)  (PreH1 : (((@obtian_first_pointer A) (&(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink")) (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)))) = ((@obtian_first_pointer A) (&(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink")) (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)))))) (PreH2 : ((@increasingSortedNode A) l )) (PreH3 : ((startTime + tickPrecision ) <= ULLONG_MAX)) (PreH4 : (startTime >= 0)) (PreH5 : (startTime <= ULLONG_MAX)) (PreH6 : (tickPrecision >= 0)) (PreH7 : (tickPrecision <= ULLONG_MAX)),
  ((&(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink" .ₛ "pstNext")) # Ptr  |-> h)
  **  ((&(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink" .ₛ "pstPrev")) # Ptr  |-> pt)
  **  ((@dllseg (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) h &(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink") &(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink") pt ((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) )
  **  ((( &( "OS_SORT_LINK_UINT64_MAX" ) )) # UInt64  |-> ((2^64) - 1 ))
|--
  “ ((@increasingSortedNode A) l ) ”
  &&  “ ((startTime + tickPrecision ) <= ULLONG_MAX) ”
  &&  “ (startTime >= 0) ”
  &&  “ (startTime <= ULLONG_MAX) ”
  &&  “ (tickPrecision >= 0) ”
  &&  “ (tickPrecision <= ULLONG_MAX) ”
  &&  ((&(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink" .ₛ "pstNext")) # Ptr  |-> h)
  **  ((&(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink" .ₛ "pstPrev")) # Ptr  |-> pt)
  **  ((@dllseg (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) h &(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink") &(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink") pt ((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) )
  **  ((( &( "OS_SORT_LINK_UINT64_MAX" ) )) # UInt64  |-> ((2^64) - 1 ))
.

Definition GetSortLinkNextExpireTime_partial_solve_wit_3 :=
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (l: (@list (@DL_Node (@sortedLinkNode A)))) (sortHead: Z) (startTime: Z) (tickPrecision: Z)  (PreH1 : ((@increasingSortedNode A) l )) (PreH2 : ((startTime + tickPrecision ) <= ULLONG_MAX)) (PreH3 : (startTime >= 0)) (PreH4 : (startTime <= ULLONG_MAX)) (PreH5 : (tickPrecision >= 0)) (PreH6 : (tickPrecision <= ULLONG_MAX)),
  ((@store_dll (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) &(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink") ((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) )
  **  ((( &( "OS_SORT_LINK_UINT64_MAX" ) )) # UInt64  |-> ((2^64) - 1 ))
|--
  “ ((@increasingSortedNode A) l ) ”
  &&  “ ((startTime + tickPrecision ) <= ULLONG_MAX) ”
  &&  “ (startTime >= 0) ”
  &&  “ (startTime <= ULLONG_MAX) ”
  &&  “ (tickPrecision >= 0) ”
  &&  “ (tickPrecision <= ULLONG_MAX) ”
  &&  ((@store_dll (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) &(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink") ((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) )
  **  ((( &( "OS_SORT_LINK_UINT64_MAX" ) )) # UInt64  |-> ((2^64) - 1 ))
.

Definition GetSortLinkNextExpireTime_partial_solve_wit_4 :=
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (l: (@list (@DL_Node (@sortedLinkNode A)))) (sortHead: Z) (startTime: Z) (tickPrecision: Z) (retval: Z) (a: (@DL_Node (@sortedLinkNode A))) (l1: (@list (@DL_Node (@sortedLinkNode A))))  (PreH1 : (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) <> (@nil (@DL_Node (@sortedLinkNode A))))) (PreH2 : (retval = 0)) (PreH3 : (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) = ((@cons (@DL_Node (@sortedLinkNode A))) (a) (l1)))) (PreH4 : ((@increasingSortedNode A) l )) (PreH5 : ((startTime + tickPrecision ) <= ULLONG_MAX)) (PreH6 : (startTime >= 0)) (PreH7 : (startTime <= ULLONG_MAX)) (PreH8 : (tickPrecision >= 0)) (PreH9 : (tickPrecision <= ULLONG_MAX)) (PreH10 : (retval = 0)),
  ((@store_dll (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) &(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink") ((@cons (@DL_Node (@sortedLinkNode A))) (a) (l1)) )
  **  ((( &( "OS_SORT_LINK_UINT64_MAX" ) )) # UInt64  |-> ((2^64) - 1 ))
|--
  “ (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) <> (@nil (@DL_Node (@sortedLinkNode A)))) ”
  &&  “ (retval = 0) ”
  &&  “ (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) = ((@cons (@DL_Node (@sortedLinkNode A))) (a) (l1))) ”
  &&  “ ((@increasingSortedNode A) l ) ”
  &&  “ ((startTime + tickPrecision ) <= ULLONG_MAX) ”
  &&  “ (startTime >= 0) ”
  &&  “ (startTime <= ULLONG_MAX) ”
  &&  “ (tickPrecision >= 0) ”
  &&  “ (tickPrecision <= ULLONG_MAX) ”
  &&  “ (retval = 0) ”
  &&  ((@store_dll (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) &(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink") ((@cons (@DL_Node (@sortedLinkNode A))) (a) (l1)) )
  **  ((( &( "OS_SORT_LINK_UINT64_MAX" ) )) # UInt64  |-> ((2^64) - 1 ))
.

Definition GetSortLinkNextExpireTime_partial_solve_wit_5_pure :=
(
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (l: (@list (@DL_Node (@sortedLinkNode A)))) (sortHead: Z) (startTime: Z) (tickPrecision: Z) (retval: Z) (a: (@DL_Node (@sortedLinkNode A))) (l1: (@list (@DL_Node (@sortedLinkNode A)))) (retval_2: Z)  (PreH1 : (&(((RE_const (retval_2) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode") = ((@obtian_first_pointer A) (&(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink")) (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)))))) (PreH2 : (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) <> (@nil (@DL_Node (@sortedLinkNode A))))) (PreH3 : (retval = 0)) (PreH4 : (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) = ((@cons (@DL_Node (@sortedLinkNode A))) (a) (l1)))) (PreH5 : ((@increasingSortedNode A) l )) (PreH6 : ((startTime + tickPrecision ) <= ULLONG_MAX)) (PreH7 : (startTime >= 0)) (PreH8 : (startTime <= ULLONG_MAX)) (PreH9 : (tickPrecision >= 0)) (PreH10 : (tickPrecision <= ULLONG_MAX)) (PreH11 : (retval = 0)),
  ((( &( "listSorted" ) )) # Ptr  |-> retval_2)
  **  ((@store_dll (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) &(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink") ((@cons (@DL_Node (@sortedLinkNode A))) (a) (l1)) )
  **  ((( &( "sortHead" ) )) # Ptr  |-> sortHead)
  **  ((( &( "list" ) )) # Ptr  |-> ((@obtian_first_pointer A) (&(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink")) (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)))))
  **  ((( &( "head" ) )) # Ptr  |-> &(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink"))
  **  ((( &( "startTime" ) )) # UInt64  |-> startTime)
  **  ((( &( "tickPrecision" ) )) # UInt64  |-> tickPrecision)
  **  ((( &( "OS_SORT_LINK_UINT64_MAX" ) )) # UInt64  |-> ((2^64) - 1 ))
|--
  “ (&(((RE_const (retval_2) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode") = ((@ptr (@sortedLinkNode A)) (a))) ”
) \/
(
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (l: (@list (@DL_Node (@sortedLinkNode A)))) (sortHead: Z) (startTime: Z) (tickPrecision: Z) (retval: Z) (a: (@DL_Node (@sortedLinkNode A))) (l1: (@list (@DL_Node (@sortedLinkNode A)))) (retval_2: Z)  (PreH1 : (((2^64) - 1 ) <= UINT64_MAX)) (PreH2 : (tickPrecision <= UINT64_MAX)) (PreH3 : (startTime <= UINT64_MAX)) (PreH4 : (((2^64) - 1 ) >= 0)) (PreH5 : (&(((RE_const (retval_2) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode") = ((@obtian_first_pointer A) (&(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink")) (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)))))) (PreH6 : (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) <> (@nil (@DL_Node (@sortedLinkNode A))))) (PreH7 : (retval = 0)) (PreH8 : (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) = ((@cons (@DL_Node (@sortedLinkNode A))) (a) (l1)))) (PreH9 : ((@increasingSortedNode A) l )) (PreH10 : ((startTime + tickPrecision ) <= ULLONG_MAX)) (PreH11 : (startTime >= 0)) (PreH12 : (startTime <= ULLONG_MAX)) (PreH13 : (tickPrecision >= 0)) (PreH14 : (tickPrecision <= ULLONG_MAX)) (PreH15 : (retval = 0)),
  ((( &( "listSorted" ) )) # Ptr  |-> retval_2)
  **  ((@store_dll (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) &(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink") ((@cons (@DL_Node (@sortedLinkNode A))) (a) (l1)) )
  **  ((( &( "sortHead" ) )) # Ptr  |-> sortHead)
  **  ((( &( "list" ) )) # Ptr  |-> ((@obtian_first_pointer A) (&(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink")) (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)))))
  **  ((( &( "head" ) )) # Ptr  |-> &(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink"))
  **  ((( &( "startTime" ) )) # UInt64  |-> startTime)
  **  ((( &( "tickPrecision" ) )) # UInt64  |-> tickPrecision)
  **  ((( &( "OS_SORT_LINK_UINT64_MAX" ) )) # UInt64  |-> ((2^64) - 1 ))
|--
  “ (&(((RE_const (retval_2) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode") = ((@ptr (@sortedLinkNode A)) (a))) ”
).

Definition GetSortLinkNextExpireTime_partial_solve_wit_5_pure_split_goal_1 :=
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (l: (@list (@DL_Node (@sortedLinkNode A)))) (sortHead: Z) (startTime: Z) (tickPrecision: Z) (retval: Z) (a: (@DL_Node (@sortedLinkNode A))) (l1: (@list (@DL_Node (@sortedLinkNode A)))) (retval_2: Z)  (PreH1 : (((2^64) - 1 ) <= UINT64_MAX)) (PreH2 : (tickPrecision <= UINT64_MAX)) (PreH3 : (startTime <= UINT64_MAX)) (PreH4 : (((2^64) - 1 ) >= 0)) (PreH5 : (&(((RE_const (retval_2) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode") = ((@obtian_first_pointer A) (&(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink")) (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)))))) (PreH6 : (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) <> (@nil (@DL_Node (@sortedLinkNode A))))) (PreH7 : (retval = 0)) (PreH8 : (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) = ((@cons (@DL_Node (@sortedLinkNode A))) (a) (l1)))) (PreH9 : ((@increasingSortedNode A) l )) (PreH10 : ((startTime + tickPrecision ) <= ULLONG_MAX)) (PreH11 : (startTime >= 0)) (PreH12 : (startTime <= ULLONG_MAX)) (PreH13 : (tickPrecision >= 0)) (PreH14 : (tickPrecision <= ULLONG_MAX)) (PreH15 : (retval = 0)),
  ((( &( "listSorted" ) )) # Ptr  |-> retval_2)
  **  ((@store_dll (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) &(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink") ((@cons (@DL_Node (@sortedLinkNode A))) (a) (l1)) )
  **  ((( &( "sortHead" ) )) # Ptr  |-> sortHead)
  **  ((( &( "list" ) )) # Ptr  |-> ((@obtian_first_pointer A) (&(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink")) (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)))))
  **  ((( &( "head" ) )) # Ptr  |-> &(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink"))
  **  ((( &( "startTime" ) )) # UInt64  |-> startTime)
  **  ((( &( "tickPrecision" ) )) # UInt64  |-> tickPrecision)
  **  ((( &( "OS_SORT_LINK_UINT64_MAX" ) )) # UInt64  |-> ((2^64) - 1 ))
|--
  “ (&(((RE_const (retval_2) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode") = ((@ptr (@sortedLinkNode A)) (a))) ”
.

Definition GetSortLinkNextExpireTime_partial_solve_wit_5_aux :=
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (l: (@list (@DL_Node (@sortedLinkNode A)))) (sortHead: Z) (startTime: Z) (tickPrecision: Z) (retval: Z) (a: (@DL_Node (@sortedLinkNode A))) (l1: (@list (@DL_Node (@sortedLinkNode A)))) (retval_2: Z)  (PreH1 : (&(((RE_const (retval_2) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode") = ((@obtian_first_pointer A) (&(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink")) (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)))))) (PreH2 : (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) <> (@nil (@DL_Node (@sortedLinkNode A))))) (PreH3 : (retval = 0)) (PreH4 : (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) = ((@cons (@DL_Node (@sortedLinkNode A))) (a) (l1)))) (PreH5 : ((@increasingSortedNode A) l )) (PreH6 : ((startTime + tickPrecision ) <= ULLONG_MAX)) (PreH7 : (startTime >= 0)) (PreH8 : (startTime <= ULLONG_MAX)) (PreH9 : (tickPrecision >= 0)) (PreH10 : (tickPrecision <= ULLONG_MAX)) (PreH11 : (retval = 0)),
  ((@store_dll (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) &(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink") ((@cons (@DL_Node (@sortedLinkNode A))) (a) (l1)) )
  **  ((( &( "OS_SORT_LINK_UINT64_MAX" ) )) # UInt64  |-> ((2^64) - 1 ))
|--
  “ (&(((RE_const (retval_2) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode") = ((@obtian_first_pointer A) (&(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink")) (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l))))) ”
  &&  “ (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) <> (@nil (@DL_Node (@sortedLinkNode A)))) ”
  &&  “ (retval = 0) ”
  &&  “ (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) = ((@cons (@DL_Node (@sortedLinkNode A))) (a) (l1))) ”
  &&  “ ((@increasingSortedNode A) l ) ”
  &&  “ ((startTime + tickPrecision ) <= ULLONG_MAX) ”
  &&  “ (startTime >= 0) ”
  &&  “ (startTime <= ULLONG_MAX) ”
  &&  “ (tickPrecision >= 0) ”
  &&  “ (tickPrecision <= ULLONG_MAX) ”
  &&  “ (retval = 0) ”
  &&  ((@store_dll (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) &(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink") ((@cons (@DL_Node (@sortedLinkNode A))) (((@Build_DL_Node (@sortedLinkNode A)) (((@mksortedLinkNode A) (((@sl_data A) (((@data (@sortedLinkNode A)) (a))))) (((@responseTime A) (((@data (@sortedLinkNode A)) (a))))))) (&(((RE_const (retval_2) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode")))) (l1)) )
  **  ((( &( "OS_SORT_LINK_UINT64_MAX" ) )) # UInt64  |-> ((2^64) - 1 ))
.

Definition GetSortLinkNextExpireTime_partial_solve_wit_5 := GetSortLinkNextExpireTime_partial_solve_wit_5_pure -> GetSortLinkNextExpireTime_partial_solve_wit_5_aux.

Definition GetSortLinkNextExpireTime_partial_solve_wit_6 :=
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (l: (@list (@DL_Node (@sortedLinkNode A)))) (sortHead: Z) (startTime: Z) (tickPrecision: Z) (retval: Z) (a: (@DL_Node (@sortedLinkNode A))) (l1: (@list (@DL_Node (@sortedLinkNode A)))) (retval_2: Z) (pl: Z) (pt: Z)  (PreH1 : (&(((RE_const (retval_2) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode") = ((@obtian_first_pointer A) (&(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink")) (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)))))) (PreH2 : (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) <> (@nil (@DL_Node (@sortedLinkNode A))))) (PreH3 : (retval = 0)) (PreH4 : (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) = ((@cons (@DL_Node (@sortedLinkNode A))) (a) (l1)))) (PreH5 : ((@increasingSortedNode A) l )) (PreH6 : ((startTime + tickPrecision ) <= ULLONG_MAX)) (PreH7 : (startTime >= 0)) (PreH8 : (startTime <= ULLONG_MAX)) (PreH9 : (tickPrecision >= 0)) (PreH10 : (tickPrecision <= ULLONG_MAX)) (PreH11 : (retval = 0)),
  ((&(((RE_const (retval_2) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode" .ₛ "pstNext")) # Ptr  |-> pl)
  **  ((&(((RE_const (retval_2) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode" .ₛ "pstPrev")) # Ptr  |-> &(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink"))
  **  ((&(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink" .ₛ "pstNext")) # Ptr  |-> &(((RE_const (retval_2) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode"))
  **  ((&(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink" .ₛ "pstPrev")) # Ptr  |-> pt)
  **  ((@dllseg (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) pl &(((RE_const (retval_2) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode") &(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink") pt l1 )
  **  ((@storesortedLinkNode A) storeA &(((RE_const (retval_2) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode") ((@mksortedLinkNode A) (((@sl_data A) (((@data (@sortedLinkNode A)) (a))))) (((@responseTime A) (((@data (@sortedLinkNode A)) (a)))))) )
  **  ((( &( "OS_SORT_LINK_UINT64_MAX" ) )) # UInt64  |-> ((2^64) - 1 ))
|--
  “ (&(((RE_const (retval_2) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode") = ((@obtian_first_pointer A) (&(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink")) (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l))))) ”
  &&  “ (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) <> (@nil (@DL_Node (@sortedLinkNode A)))) ”
  &&  “ (retval = 0) ”
  &&  “ (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) = ((@cons (@DL_Node (@sortedLinkNode A))) (a) (l1))) ”
  &&  “ ((@increasingSortedNode A) l ) ”
  &&  “ ((startTime + tickPrecision ) <= ULLONG_MAX) ”
  &&  “ (startTime >= 0) ”
  &&  “ (startTime <= ULLONG_MAX) ”
  &&  “ (tickPrecision >= 0) ”
  &&  “ (tickPrecision <= ULLONG_MAX) ”
  &&  “ (retval = 0) ”
  &&  ((@storesortedLinkNode A) storeA &(((RE_const (retval_2) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode") ((@mksortedLinkNode A) (((@sl_data A) (((@data (@sortedLinkNode A)) (a))))) (((@responseTime A) (((@data (@sortedLinkNode A)) (a)))))) )
  **  ((&(((RE_const (retval_2) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode" .ₛ "pstNext")) # Ptr  |-> pl)
  **  ((&(((RE_const (retval_2) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode" .ₛ "pstPrev")) # Ptr  |-> &(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink"))
  **  ((&(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink" .ₛ "pstNext")) # Ptr  |-> &(((RE_const (retval_2) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode"))
  **  ((&(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink" .ₛ "pstPrev")) # Ptr  |-> pt)
  **  ((@dllseg (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) pl &(((RE_const (retval_2) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode") &(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink") pt l1 )
  **  ((( &( "OS_SORT_LINK_UINT64_MAX" ) )) # UInt64  |-> ((2^64) - 1 ))
.

Definition GetSortLinkNextExpireTime_which_implies_wit_1 :=
(
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (l: (@list (@DL_Node (@sortedLinkNode A)))) (sortHead: Z) ,
  ((@store_sorted_dll A) storeA &(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink") l )
|--
  EX (pt: Z)  (h: Z) ,
  “ ((@increasingSortedNode A) l ) ”
  &&  ((&(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink" .ₛ "pstNext")) # Ptr  |-> h)
  **  ((&(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink" .ₛ "pstPrev")) # Ptr  |-> pt)
  **  ((@dllseg (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) h &(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink") &(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink") pt ((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) )
) \/
(
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (l: (@list (@DL_Node (@sortedLinkNode A)))) (sortHead: Z) ,
  ((@store_sorted_dll A) storeA &(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink") l )
|--
  EX (pt: Z)  (h: Z) ,
  “ ((@increasingSortedNode A) l ) ”
  &&  ((&(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink" .ₛ "pstNext")) # Ptr  |-> h)
  **  ((&(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink" .ₛ "pstPrev")) # Ptr  |-> pt)
  **  ((@dllseg (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) h &(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink") &(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink") pt ((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) )
).

Definition GetSortLinkNextExpireTime_which_implies_wit_2 :=
(
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (l: (@list (@DL_Node (@sortedLinkNode A)))) (h: Z) (pt: Z) (sortHead: Z) ,
  ((&(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink" .ₛ "pstNext")) # Ptr  |-> h)
  **  ((&(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink" .ₛ "pstPrev")) # Ptr  |-> pt)
  **  ((@dllseg (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) h &(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink") &(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink") pt ((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) )
|--
  ((@store_dll (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) &(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink") ((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) )
) \/
(
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (l: (@list (@DL_Node (@sortedLinkNode A)))) (h: Z) (pt: Z) (sortHead: Z) ,
  ((&(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink" .ₛ "pstNext")) # Ptr  |-> h)
  **  ((&(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink" .ₛ "pstPrev")) # Ptr  |-> pt)
  **  ((@dllseg (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) h &(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink") &(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink") pt ((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) )
|--
  ((@store_dll (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) &(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink") ((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) )
).

Definition GetSortLinkNextExpireTime_which_implies_wit_2_split_goal_spatial :=
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (l: (@list (@DL_Node (@sortedLinkNode A)))) (h: Z) (pt: Z) (sortHead: Z) ,
  ((&(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink" .ₛ "pstNext")) # Ptr  |-> h)
  **  ((&(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink" .ₛ "pstPrev")) # Ptr  |-> pt)
  **  ((@dllseg (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) h &(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink") &(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink") pt ((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) )
|--
  ((@store_dll (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) &(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink") ((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l)) )
.

Definition GetSortLinkNextExpireTime_which_implies_wit_3 :=
(
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (al: A) (t: Z) (l1: (@list (@DL_Node (@sortedLinkNode A)))) (listSorted: Z) (sortHead: Z) ,
  ((@store_dll (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) &(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink") ((@cons (@DL_Node (@sortedLinkNode A))) (((@Build_DL_Node (@sortedLinkNode A)) (((@mksortedLinkNode A) (al) (t))) (&(((RE_const (listSorted) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode")))) (l1)) )
|--
  EX (pl: Z)  (pt: Z) ,
  ((&(((RE_const (listSorted) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode" .ₛ "pstNext")) # Ptr  |-> pl)
  **  ((&(((RE_const (listSorted) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode" .ₛ "pstPrev")) # Ptr  |-> &(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink"))
  **  ((&(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink" .ₛ "pstNext")) # Ptr  |-> &(((RE_const (listSorted) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode"))
  **  ((&(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink" .ₛ "pstPrev")) # Ptr  |-> pt)
  **  ((@dllseg (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) pl &(((RE_const (listSorted) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode") &(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink") pt l1 )
  **  ((@storesortedLinkNode A) storeA &(((RE_const (listSorted) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode") ((@mksortedLinkNode A) (al) (t)) )
) \/
(
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (al: A) (t: Z) (l1: (@list (@DL_Node (@sortedLinkNode A)))) (listSorted: Z) (sortHead: Z) ,
  ((@store_dll (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) &(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink") ((@cons (@DL_Node (@sortedLinkNode A))) (((@Build_DL_Node (@sortedLinkNode A)) (((@mksortedLinkNode A) (al) (t))) (&(((RE_const (listSorted) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode")))) (l1)) )
|--
  EX (pl: Z)  (pt: Z) ,
  ((&(((RE_const (listSorted) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode" .ₛ "pstNext")) # Ptr  |-> pl)
  **  ((&(((RE_const (listSorted) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode" .ₛ "pstPrev")) # Ptr  |-> &(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink"))
  **  ((&(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink" .ₛ "pstNext")) # Ptr  |-> &(((RE_const (listSorted) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode"))
  **  ((&(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink" .ₛ "pstPrev")) # Ptr  |-> pt)
  **  ((@dllseg (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) pl &(((RE_const (listSorted) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode") &(((RE_const (sortHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink") pt l1 )
  **  ((@storesortedLinkNode A) storeA &(((RE_const (listSorted) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode") ((@mksortedLinkNode A) (al) (t)) )
).

Definition GetSortLinkNextExpireTime_which_implies_wit_4 :=
(
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (al: A) (t: Z) (listSorted: Z) ,
  ((@storesortedLinkNode A) storeA &(((RE_const (listSorted) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode") ((@mksortedLinkNode A) (al) (t)) )
|--
  (storeA &(((RE_const (listSorted) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode") al )
  **  ((&(((RE_const (listSorted) (FET_struct "SortLinkList"))) ->ₛ "responseTime")) # UInt64  |-> t)
) \/
(
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (al: A) (t: Z) (listSorted: Z) ,
  ((@storesortedLinkNode A) storeA &(((RE_const (listSorted) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode") ((@mksortedLinkNode A) (al) (t)) )
|--
  (storeA &(((RE_const (listSorted) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode") al )
  **  ((&(((RE_const (listSorted) (FET_struct "SortLinkList"))) ->ₛ "responseTime")) # UInt64  |-> t)
).

Definition GetSortLinkNextExpireTime_which_implies_wit_4_split_goal_spatial :=
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (al: A) (t: Z) (listSorted: Z) ,
  ((@storesortedLinkNode A) storeA &(((RE_const (listSorted) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode") ((@mksortedLinkNode A) (al) (t)) )
|--
  (storeA &(((RE_const (listSorted) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode") al )
  **  ((&(((RE_const (listSorted) (FET_struct "SortLinkList"))) ->ₛ "responseTime")) # UInt64  |-> t)
.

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

Axiom proof_of_GetSortLinkNextExpireTime_safety_wit_1 : GetSortLinkNextExpireTime_safety_wit_1.
Axiom proof_of_GetSortLinkNextExpireTime_safety_wit_2 : GetSortLinkNextExpireTime_safety_wit_2.
Axiom proof_of_GetSortLinkNextExpireTime_entail_wit_1 : GetSortLinkNextExpireTime_entail_wit_1.
Axiom proof_of_GetSortLinkNextExpireTime_entail_wit_2_1 : GetSortLinkNextExpireTime_entail_wit_2_1.
Axiom proof_of_GetSortLinkNextExpireTime_entail_wit_2_2 : GetSortLinkNextExpireTime_entail_wit_2_2.
Axiom proof_of_GetSortLinkNextExpireTime_entail_wit_3_1 : GetSortLinkNextExpireTime_entail_wit_3_1.
Axiom proof_of_GetSortLinkNextExpireTime_entail_wit_3_2 : GetSortLinkNextExpireTime_entail_wit_3_2.
Axiom proof_of_GetSortLinkNextExpireTime_return_wit_1 : GetSortLinkNextExpireTime_return_wit_1.
Axiom proof_of_GetSortLinkNextExpireTime_return_wit_2 : GetSortLinkNextExpireTime_return_wit_2.
Axiom proof_of_GetSortLinkNextExpireTime_return_wit_3 : GetSortLinkNextExpireTime_return_wit_3.
Axiom proof_of_GetSortLinkNextExpireTime_partial_solve_wit_1 : GetSortLinkNextExpireTime_partial_solve_wit_1.
Axiom proof_of_GetSortLinkNextExpireTime_partial_solve_wit_2 : GetSortLinkNextExpireTime_partial_solve_wit_2.
Axiom proof_of_GetSortLinkNextExpireTime_partial_solve_wit_3 : GetSortLinkNextExpireTime_partial_solve_wit_3.
Axiom proof_of_GetSortLinkNextExpireTime_partial_solve_wit_4 : GetSortLinkNextExpireTime_partial_solve_wit_4.
Axiom proof_of_GetSortLinkNextExpireTime_partial_solve_wit_5_pure : GetSortLinkNextExpireTime_partial_solve_wit_5_pure.
Axiom proof_of_GetSortLinkNextExpireTime_partial_solve_wit_5 : GetSortLinkNextExpireTime_partial_solve_wit_5.
Axiom proof_of_GetSortLinkNextExpireTime_partial_solve_wit_6 : GetSortLinkNextExpireTime_partial_solve_wit_6.
Axiom proof_of_GetSortLinkNextExpireTime_which_implies_wit_1 : GetSortLinkNextExpireTime_which_implies_wit_1.
Axiom proof_of_GetSortLinkNextExpireTime_which_implies_wit_2 : GetSortLinkNextExpireTime_which_implies_wit_2.
Axiom proof_of_GetSortLinkNextExpireTime_which_implies_wit_3 : GetSortLinkNextExpireTime_which_implies_wit_3.
Axiom proof_of_GetSortLinkNextExpireTime_which_implies_wit_4 : GetSortLinkNextExpireTime_which_implies_wit_4.
Axiom proof_of_LOS_ListEmpty_highSpec_entail_getfirstSpec : LOS_ListEmpty_highSpec_entail_getfirstSpec.

End VC_Correct.
