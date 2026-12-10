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
Module OsDeleteNodeSortLink.
Definition default : naive_C_Rules.Spec ([ * struct "SortLinkList"], void)%ctype :=
  fun F =>
ALL A : Type,
ALL (x: Z),
ALL (t: Z),
ALL (storeA: (Z -> (A -> Assertion))),
ALL (a: A),
ALL (l1: (@list (@DL_Node (@sortedLinkNode A)))),
ALL (l2: (@list (@DL_Node (@sortedLinkNode A)))),
HoareFun ([ * struct "SortLinkList"], void)%ctype
  (fun sortList =>
  (((@store_sorted_dll A) storeA x ((@app (@DL_Node (@sortedLinkNode A))) (l1) (((@cons (@DL_Node (@sortedLinkNode A))) (((@Build_DL_Node (@sortedLinkNode A)) (((@mksortedLinkNode A) (a) (t))) (sortList))) (l2)))) )))
  (fun sortList (_ : unit) =>
  (EX (v: Z)  (v_2: Z) ,
  “ (v = 0) ”
  &&  “ (v_2 = 0) ”
  &&  ((&((sortList)  # "SortLinkList" ->ₛ "sortLinkNode" .ₛ "pstPrev")) # Ptr  |-> v)
  **  ((&((sortList)  # "SortLinkList" ->ₛ "sortLinkNode" .ₛ "pstNext")) # Ptr  |-> v_2)
  **  ((@storesortedLinkNode A) storeA &((sortList)  # "SortLinkList" ->ₛ "sortLinkNode") ((@mksortedLinkNode A) (a) ((unsigned_last_nbits ((-1)) (64)))) )
  **  ((@store_sorted_dll A) storeA x ((@app (@DL_Node (@sortedLinkNode A))) (l1) (l2)) )))
  F.
End OsDeleteNodeSortLink.
Module LOS_ListDelete.
Definition default : naive_C_Rules.Spec ([ * struct "LOS_DL_LIST"], void)%ctype :=
  fun F =>
ALL A : Type,
ALL (x: Z),
ALL (storeA: (Z -> (A -> Assertion))),
ALL (a: A),
ALL (l1: (@list (@DL_Node A))),
ALL (l2: (@list (@DL_Node A))),
HoareFun ([ * struct "LOS_DL_LIST"], void)%ctype
  (fun node =>
  (((@store_dll A) storeA x ((@app (@DL_Node A)) (l1) (((@cons (@DL_Node A)) (((@Build_DL_Node A) (a) (node))) (l2)))) )))
  (fun node (_ : unit) =>
  (EX (node_pstPrev: Z)  (node_pstNext: Z) ,
  “ (node_pstPrev = 0) ”
  &&  “ (node_pstNext = 0) ”
  &&  ((&((node)  # "LOS_DL_LIST" ->ₛ "pstPrev")) # Ptr  |-> node_pstPrev)
  **  ((&((node)  # "LOS_DL_LIST" ->ₛ "pstNext")) # Ptr  |-> node_pstNext)
  **  (storeA node a )
  **  ((@store_dll A) storeA x ((@app (@DL_Node A)) (l1) (l2)) )))
  F.
End LOS_ListDelete.
End Specs.

Module FnPtrSpec.
Module OsDeleteNodeSortLink.
Definition default : Assertion :=
  func_ptr_spec ( &( "OsDeleteNodeSortLink" ) ) Specs.OsDeleteNodeSortLink.default.
End OsDeleteNodeSortLink.
Module LOS_ListDelete.
Definition default : Assertion :=
  func_ptr_spec ( &( "LOS_ListDelete" ) ) Specs.LOS_ListDelete.default.
End LOS_ListDelete.
End FnPtrSpec.

(*----- Function OsDeleteNodeSortLink -----*)

Definition OsDeleteNodeSortLink_safety_wit_1 :=
forall (A: Type) (x: Z) (t: Z) (storeA: (Z -> (A -> Assertion))) (a: A) (l1: (@list (@DL_Node (@sortedLinkNode A)))) (l2: (@list (@DL_Node (@sortedLinkNode A)))) (sortList: Z) (node_pstPrev: Z) (node_pstNext: Z)  (PreH1 : (node_pstPrev = 0)) (PreH2 : (node_pstNext = 0)) (PreH3 : ((@increasingSortedNode A) ((@app (@DL_Node (@sortedLinkNode A))) (l1) (((@cons (@DL_Node (@sortedLinkNode A))) (((@Build_DL_Node (@sortedLinkNode A)) (((@mksortedLinkNode A) (a) (t))) (sortList))) (l2)))) )),
  ((( &( "sortList" ) )) # Ptr  |-> sortList)
  **  (storeA &((sortList)  # "SortLinkList" ->ₛ "sortLinkNode") a )
  **  ((&((sortList)  # "SortLinkList" ->ₛ "responseTime")) # UInt64  |-> t)
  **  ((&((sortList)  # "SortLinkList" ->ₛ "sortLinkNode" .ₛ "pstPrev")) # Ptr  |-> node_pstPrev)
  **  ((&((sortList)  # "SortLinkList" ->ₛ "sortLinkNode" .ₛ "pstNext")) # Ptr  |-> node_pstNext)
  **  ((@store_dll (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) x ((@app (@DL_Node (@sortedLinkNode A))) (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l1))) (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l2)))) )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition OsDeleteNodeSortLink_safety_wit_2 :=
forall (A: Type) (x: Z) (t: Z) (storeA: (Z -> (A -> Assertion))) (a: A) (l1: (@list (@DL_Node (@sortedLinkNode A)))) (l2: (@list (@DL_Node (@sortedLinkNode A)))) (sortList: Z) (node_pstPrev: Z) (node_pstNext: Z)  (PreH1 : (node_pstPrev = 0)) (PreH2 : (node_pstNext = 0)) (PreH3 : ((@increasingSortedNode A) ((@app (@DL_Node (@sortedLinkNode A))) (l1) (((@cons (@DL_Node (@sortedLinkNode A))) (((@Build_DL_Node (@sortedLinkNode A)) (((@mksortedLinkNode A) (a) (t))) (sortList))) (l2)))) )),
  ((( &( "sortList" ) )) # Ptr  |-> sortList)
  **  (storeA &((sortList)  # "SortLinkList" ->ₛ "sortLinkNode") a )
  **  ((&((sortList)  # "SortLinkList" ->ₛ "responseTime")) # UInt64  |-> t)
  **  ((&((sortList)  # "SortLinkList" ->ₛ "sortLinkNode" .ₛ "pstPrev")) # Ptr  |-> node_pstPrev)
  **  ((&((sortList)  # "SortLinkList" ->ₛ "sortLinkNode" .ₛ "pstNext")) # Ptr  |-> node_pstNext)
  **  ((@store_dll (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) x ((@app (@DL_Node (@sortedLinkNode A))) (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l1))) (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l2)))) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition OsDeleteNodeSortLink_return_wit_1 :=
(
forall (A: Type) (x: Z) (t: Z) (storeA: (Z -> (A -> Assertion))) (a: A) (l1: (@list (@DL_Node (@sortedLinkNode A)))) (l2: (@list (@DL_Node (@sortedLinkNode A)))) (sortList: Z) (node_pstPrev: Z) (node_pstNext: Z)  (PreH1 : (node_pstPrev = 0)) (PreH2 : (node_pstNext = 0)) (PreH3 : ((@increasingSortedNode A) ((@app (@DL_Node (@sortedLinkNode A))) (l1) (((@cons (@DL_Node (@sortedLinkNode A))) (((@Build_DL_Node (@sortedLinkNode A)) (((@mksortedLinkNode A) (a) (t))) (sortList))) (l2)))) )),
  (storeA &((sortList)  # "SortLinkList" ->ₛ "sortLinkNode") a )
  **  ((&((sortList)  # "SortLinkList" ->ₛ "responseTime")) # UInt64  |-> (unsigned_last_nbits ((-1)) (64)))
  **  ((&((sortList)  # "SortLinkList" ->ₛ "sortLinkNode" .ₛ "pstPrev")) # Ptr  |-> node_pstPrev)
  **  ((&((sortList)  # "SortLinkList" ->ₛ "sortLinkNode" .ₛ "pstNext")) # Ptr  |-> node_pstNext)
  **  ((@store_dll (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) x ((@app (@DL_Node (@sortedLinkNode A))) (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l1))) (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l2)))) )
|--
  EX (v: Z)  (v_2: Z) ,
  “ (v = 0) ”
  &&  “ (v_2 = 0) ”
  &&  ((&((sortList)  # "SortLinkList" ->ₛ "sortLinkNode" .ₛ "pstPrev")) # Ptr  |-> v)
  **  ((&((sortList)  # "SortLinkList" ->ₛ "sortLinkNode" .ₛ "pstNext")) # Ptr  |-> v_2)
  **  ((@storesortedLinkNode A) storeA &((sortList)  # "SortLinkList" ->ₛ "sortLinkNode") ((@mksortedLinkNode A) (a) ((unsigned_last_nbits ((-1)) (64)))) )
  **  ((@store_sorted_dll A) storeA x ((@app (@DL_Node (@sortedLinkNode A))) (l1) (l2)) )
) \/
(
forall (A: Type) (x: Z) (t: Z) (storeA: (Z -> (A -> Assertion))) (a: A) (l1: (@list (@DL_Node (@sortedLinkNode A)))) (l2: (@list (@DL_Node (@sortedLinkNode A)))) (sortList: Z) (node_pstPrev: Z) (node_pstNext: Z)  (PreH1 : ((unsigned_last_nbits ((-1)) (64)) <= UINT64_MAX)) (PreH2 : ((unsigned_last_nbits ((-1)) (64)) >= 0)) (PreH3 : (node_pstPrev = 0)) (PreH4 : (node_pstNext = 0)) (PreH5 : ((@increasingSortedNode A) ((@app (@DL_Node (@sortedLinkNode A))) (l1) (((@cons (@DL_Node (@sortedLinkNode A))) (((@Build_DL_Node (@sortedLinkNode A)) (((@mksortedLinkNode A) (a) (t))) (sortList))) (l2)))) )),
  (storeA &((sortList)  # "SortLinkList" ->ₛ "sortLinkNode") a )
  **  ((&((sortList)  # "SortLinkList" ->ₛ "responseTime")) # UInt64  |-> (unsigned_last_nbits ((-1)) (64)))
  **  ((@store_dll (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) x ((@app (@DL_Node (@sortedLinkNode A))) (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l1))) (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l2)))) )
|--
  ((@storesortedLinkNode A) storeA &((sortList)  # "SortLinkList" ->ₛ "sortLinkNode") ((@mksortedLinkNode A) (a) ((unsigned_last_nbits ((-1)) (64)))) )
  **  ((@store_sorted_dll A) storeA x ((@app (@DL_Node (@sortedLinkNode A))) (l1) (l2)) )
).

Definition OsDeleteNodeSortLink_return_wit_1_split_goal_spatial :=
forall (A: Type) (x: Z) (t: Z) (storeA: (Z -> (A -> Assertion))) (a: A) (l1: (@list (@DL_Node (@sortedLinkNode A)))) (l2: (@list (@DL_Node (@sortedLinkNode A)))) (sortList: Z) (node_pstPrev: Z) (node_pstNext: Z)  (PreH1 : ((unsigned_last_nbits ((-1)) (64)) <= UINT64_MAX)) (PreH2 : ((unsigned_last_nbits ((-1)) (64)) >= 0)) (PreH3 : (node_pstPrev = 0)) (PreH4 : (node_pstNext = 0)) (PreH5 : ((@increasingSortedNode A) ((@app (@DL_Node (@sortedLinkNode A))) (l1) (((@cons (@DL_Node (@sortedLinkNode A))) (((@Build_DL_Node (@sortedLinkNode A)) (((@mksortedLinkNode A) (a) (t))) (sortList))) (l2)))) )),
  (storeA &((sortList)  # "SortLinkList" ->ₛ "sortLinkNode") a )
  **  ((&((sortList)  # "SortLinkList" ->ₛ "responseTime")) # UInt64  |-> (unsigned_last_nbits ((-1)) (64)))
  **  ((@store_dll (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) x ((@app (@DL_Node (@sortedLinkNode A))) (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l1))) (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l2)))) )
|--
  ((@storesortedLinkNode A) storeA &((sortList)  # "SortLinkList" ->ₛ "sortLinkNode") ((@mksortedLinkNode A) (a) ((unsigned_last_nbits ((-1)) (64)))) )
  **  ((@store_sorted_dll A) storeA x ((@app (@DL_Node (@sortedLinkNode A))) (l1) (l2)) )
.

Definition OsDeleteNodeSortLink_partial_solve_wit_1 :=
forall (A: Type) (x: Z) (t: Z) (storeA: (Z -> (A -> Assertion))) (a: A) (l1: (@list (@DL_Node (@sortedLinkNode A)))) (l2: (@list (@DL_Node (@sortedLinkNode A)))) (sortList: Z) ,
  ((@store_sorted_dll A) storeA x ((@app (@DL_Node (@sortedLinkNode A))) (l1) (((@cons (@DL_Node (@sortedLinkNode A))) (((@Build_DL_Node (@sortedLinkNode A)) (((@mksortedLinkNode A) (a) (t))) (sortList))) (l2)))) )
|--
  ((@store_sorted_dll A) storeA x ((@app (@DL_Node (@sortedLinkNode A))) (l1) (((@cons (@DL_Node (@sortedLinkNode A))) (((@Build_DL_Node (@sortedLinkNode A)) (((@mksortedLinkNode A) (a) (t))) (sortList))) (l2)))) )
.

Definition OsDeleteNodeSortLink_partial_solve_wit_2 :=
forall (A: Type) (x: Z) (t: Z) (storeA: (Z -> (A -> Assertion))) (a: A) (l1: (@list (@DL_Node (@sortedLinkNode A)))) (l2: (@list (@DL_Node (@sortedLinkNode A)))) (sortList: Z)  (PreH1 : ((@increasingSortedNode A) ((@app (@DL_Node (@sortedLinkNode A))) (l1) (((@cons (@DL_Node (@sortedLinkNode A))) (((@Build_DL_Node (@sortedLinkNode A)) (((@mksortedLinkNode A) (a) (t))) (sortList))) (l2)))) )),
  ((@store_dll (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) x ((@app (@DL_Node (@sortedLinkNode A))) (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l1))) (((@cons (@DL_Node (@sortedLinkNode A))) (((@Build_DL_Node (@sortedLinkNode A)) (((@mksortedLinkNode A) (a) (t))) (&((sortList)  # "SortLinkList" ->ₛ "sortLinkNode")))) (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l2)))))) )
|--
  “ ((@increasingSortedNode A) ((@app (@DL_Node (@sortedLinkNode A))) (l1) (((@cons (@DL_Node (@sortedLinkNode A))) (((@Build_DL_Node (@sortedLinkNode A)) (((@mksortedLinkNode A) (a) (t))) (sortList))) (l2)))) ) ”
  &&  ((@store_dll (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) x ((@app (@DL_Node (@sortedLinkNode A))) (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l1))) (((@cons (@DL_Node (@sortedLinkNode A))) (((@Build_DL_Node (@sortedLinkNode A)) (((@mksortedLinkNode A) (a) (t))) (&((sortList)  # "SortLinkList" ->ₛ "sortLinkNode")))) (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l2)))))) )
.

Definition OsDeleteNodeSortLink_partial_solve_wit_3 :=
forall (A: Type) (x: Z) (t: Z) (storeA: (Z -> (A -> Assertion))) (a: A) (l1: (@list (@DL_Node (@sortedLinkNode A)))) (l2: (@list (@DL_Node (@sortedLinkNode A)))) (sortList: Z) (node_pstPrev: Z) (node_pstNext: Z)  (PreH1 : (node_pstPrev = 0)) (PreH2 : (node_pstNext = 0)) (PreH3 : ((@increasingSortedNode A) ((@app (@DL_Node (@sortedLinkNode A))) (l1) (((@cons (@DL_Node (@sortedLinkNode A))) (((@Build_DL_Node (@sortedLinkNode A)) (((@mksortedLinkNode A) (a) (t))) (sortList))) (l2)))) )),
  ((&((sortList)  # "SortLinkList" ->ₛ "sortLinkNode" .ₛ "pstPrev")) # Ptr  |-> node_pstPrev)
  **  ((&((sortList)  # "SortLinkList" ->ₛ "sortLinkNode" .ₛ "pstNext")) # Ptr  |-> node_pstNext)
  **  ((@storesortedLinkNode A) storeA &((sortList)  # "SortLinkList" ->ₛ "sortLinkNode") ((@mksortedLinkNode A) (a) (t)) )
  **  ((@store_dll (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) x ((@app (@DL_Node (@sortedLinkNode A))) (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l1))) (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l2)))) )
|--
  “ (node_pstPrev = 0) ”
  &&  “ (node_pstNext = 0) ”
  &&  “ ((@increasingSortedNode A) ((@app (@DL_Node (@sortedLinkNode A))) (l1) (((@cons (@DL_Node (@sortedLinkNode A))) (((@Build_DL_Node (@sortedLinkNode A)) (((@mksortedLinkNode A) (a) (t))) (sortList))) (l2)))) ) ”
  &&  ((@storesortedLinkNode A) storeA &((sortList)  # "SortLinkList" ->ₛ "sortLinkNode") ((@mksortedLinkNode A) (a) (t)) )
  **  ((&((sortList)  # "SortLinkList" ->ₛ "sortLinkNode" .ₛ "pstPrev")) # Ptr  |-> node_pstPrev)
  **  ((&((sortList)  # "SortLinkList" ->ₛ "sortLinkNode" .ₛ "pstNext")) # Ptr  |-> node_pstNext)
  **  ((@store_dll (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) x ((@app (@DL_Node (@sortedLinkNode A))) (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l1))) (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l2)))) )
.

Definition OsDeleteNodeSortLink_which_implies_wit_1 :=
(
forall (A: Type) (x: Z) (t: Z) (storeA: (Z -> (A -> Assertion))) (a: A) (l1: (@list (@DL_Node (@sortedLinkNode A)))) (l2: (@list (@DL_Node (@sortedLinkNode A)))) (sortList: Z) ,
  ((@store_sorted_dll A) storeA x ((@app (@DL_Node (@sortedLinkNode A))) (l1) (((@cons (@DL_Node (@sortedLinkNode A))) (((@Build_DL_Node (@sortedLinkNode A)) (((@mksortedLinkNode A) (a) (t))) (sortList))) (l2)))) )
|--
  “ ((@increasingSortedNode A) ((@app (@DL_Node (@sortedLinkNode A))) (l1) (((@cons (@DL_Node (@sortedLinkNode A))) (((@Build_DL_Node (@sortedLinkNode A)) (((@mksortedLinkNode A) (a) (t))) (sortList))) (l2)))) ) ”
  &&  ((@store_dll (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) x ((@app (@DL_Node (@sortedLinkNode A))) (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l1))) (((@cons (@DL_Node (@sortedLinkNode A))) (((@Build_DL_Node (@sortedLinkNode A)) (((@mksortedLinkNode A) (a) (t))) (&((sortList)  # "SortLinkList" ->ₛ "sortLinkNode")))) (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l2)))))) )
) \/
(
forall (A: Type) (x: Z) (t: Z) (storeA: (Z -> (A -> Assertion))) (a: A) (l1: (@list (@DL_Node (@sortedLinkNode A)))) (l2: (@list (@DL_Node (@sortedLinkNode A)))) (sortList: Z) ,
  ((@store_sorted_dll A) storeA x ((@app (@DL_Node (@sortedLinkNode A))) (l1) (((@cons (@DL_Node (@sortedLinkNode A))) (((@Build_DL_Node (@sortedLinkNode A)) (((@mksortedLinkNode A) (a) (t))) (sortList))) (l2)))) )
|--
  “ ((@increasingSortedNode A) ((@app (@DL_Node (@sortedLinkNode A))) (l1) (((@cons (@DL_Node (@sortedLinkNode A))) (((@Build_DL_Node (@sortedLinkNode A)) (((@mksortedLinkNode A) (a) (t))) (sortList))) (l2)))) ) ”
  &&  ((@store_dll (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) x ((@app (@DL_Node (@sortedLinkNode A))) (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l1))) (((@cons (@DL_Node (@sortedLinkNode A))) (((@Build_DL_Node (@sortedLinkNode A)) (((@mksortedLinkNode A) (a) (t))) (&((sortList)  # "SortLinkList" ->ₛ "sortLinkNode")))) (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l2)))))) )
).

Definition OsDeleteNodeSortLink_which_implies_wit_1_split_goal_1 :=
forall (A: Type) (x: Z) (t: Z) (storeA: (Z -> (A -> Assertion))) (a: A) (l1: (@list (@DL_Node (@sortedLinkNode A)))) (l2: (@list (@DL_Node (@sortedLinkNode A)))) (sortList: Z) ,
  ((@store_sorted_dll A) storeA x ((@app (@DL_Node (@sortedLinkNode A))) (l1) (((@cons (@DL_Node (@sortedLinkNode A))) (((@Build_DL_Node (@sortedLinkNode A)) (((@mksortedLinkNode A) (a) (t))) (sortList))) (l2)))) )
|--
  “ ((@increasingSortedNode A) ((@app (@DL_Node (@sortedLinkNode A))) (l1) (((@cons (@DL_Node (@sortedLinkNode A))) (((@Build_DL_Node (@sortedLinkNode A)) (((@mksortedLinkNode A) (a) (t))) (sortList))) (l2)))) ) ”
.

Definition OsDeleteNodeSortLink_which_implies_wit_1_split_goal_spatial :=
forall (A: Type) (x: Z) (t: Z) (storeA: (Z -> (A -> Assertion))) (a: A) (l1: (@list (@DL_Node (@sortedLinkNode A)))) (l2: (@list (@DL_Node (@sortedLinkNode A)))) (sortList: Z) ,
  ((@store_sorted_dll A) storeA x ((@app (@DL_Node (@sortedLinkNode A))) (l1) (((@cons (@DL_Node (@sortedLinkNode A))) (((@Build_DL_Node (@sortedLinkNode A)) (((@mksortedLinkNode A) (a) (t))) (sortList))) (l2)))) )
|--
  ((@store_dll (@sortedLinkNode A)) ((@storesortedLinkNode A) (storeA)) x ((@app (@DL_Node (@sortedLinkNode A))) (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l1))) (((@cons (@DL_Node (@sortedLinkNode A))) (((@Build_DL_Node (@sortedLinkNode A)) (((@mksortedLinkNode A) (a) (t))) (&((sortList)  # "SortLinkList" ->ₛ "sortLinkNode")))) (((@map (@DL_Node (@sortedLinkNode A)) (@DL_Node (@sortedLinkNode A))) ((@sortedLinkNodeMapping A)) (l2)))))) )
.

Definition OsDeleteNodeSortLink_which_implies_wit_2 :=
(
forall (A: Type) (t: Z) (storeA: (Z -> (A -> Assertion))) (a: A) (sortList: Z) ,
  ((@storesortedLinkNode A) storeA &((sortList)  # "SortLinkList" ->ₛ "sortLinkNode") ((@mksortedLinkNode A) (a) (t)) )
|--
  (storeA &((sortList)  # "SortLinkList" ->ₛ "sortLinkNode") a )
  **  ((&((sortList)  # "SortLinkList" ->ₛ "responseTime")) # UInt64  |-> t)
) \/
(
forall (A: Type) (t: Z) (storeA: (Z -> (A -> Assertion))) (a: A) (sortList: Z) ,
  ((@storesortedLinkNode A) storeA &((sortList)  # "SortLinkList" ->ₛ "sortLinkNode") ((@mksortedLinkNode A) (a) (t)) )
|--
  (storeA &((sortList)  # "SortLinkList" ->ₛ "sortLinkNode") a )
  **  ((&((sortList)  # "SortLinkList" ->ₛ "responseTime")) # UInt64  |-> t)
).

Definition OsDeleteNodeSortLink_which_implies_wit_2_split_goal_spatial :=
forall (A: Type) (t: Z) (storeA: (Z -> (A -> Assertion))) (a: A) (sortList: Z) ,
  ((@storesortedLinkNode A) storeA &((sortList)  # "SortLinkList" ->ₛ "sortLinkNode") ((@mksortedLinkNode A) (a) (t)) )
|--
  (storeA &((sortList)  # "SortLinkList" ->ₛ "sortLinkNode") a )
  **  ((&((sortList)  # "SortLinkList" ->ₛ "responseTime")) # UInt64  |-> t)
.

Module Type VC_Correct.

Include los_sortlink_Strategy_Correct.

Axiom proof_of_OsDeleteNodeSortLink_safety_wit_1 : OsDeleteNodeSortLink_safety_wit_1.
Axiom proof_of_OsDeleteNodeSortLink_safety_wit_2 : OsDeleteNodeSortLink_safety_wit_2.
Axiom proof_of_OsDeleteNodeSortLink_return_wit_1 : OsDeleteNodeSortLink_return_wit_1.
Axiom proof_of_OsDeleteNodeSortLink_partial_solve_wit_1 : OsDeleteNodeSortLink_partial_solve_wit_1.
Axiom proof_of_OsDeleteNodeSortLink_partial_solve_wit_2 : OsDeleteNodeSortLink_partial_solve_wit_2.
Axiom proof_of_OsDeleteNodeSortLink_partial_solve_wit_3 : OsDeleteNodeSortLink_partial_solve_wit_3.
Axiom proof_of_OsDeleteNodeSortLink_which_implies_wit_1 : OsDeleteNodeSortLink_which_implies_wit_1.
Axiom proof_of_OsDeleteNodeSortLink_which_implies_wit_2 : OsDeleteNodeSortLink_which_implies_wit_2.

End VC_Correct.
