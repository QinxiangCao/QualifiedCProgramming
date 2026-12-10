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
Module OsSortLinkGetTargetExpireTime.
Definition default : naive_C_Rules.Spec ([u64;  * struct "SortLinkList"], u64)%ctype :=
  fun F =>
ALL A : Type,
ALL (storeA: (Z -> (A -> Assertion))),
ALL (a: A),
ALL (t: Z),
HoareFun ([u64;  * struct "SortLinkList"], u64)%ctype
  (fun '((_ as currTime), (_ as targetSortList)) =>
  (“ (currTime >= 0) ”
  &&  ((@storesortedLinkNode A) storeA &((targetSortList)  # "SortLinkList" ->ₛ "sortLinkNode") ((@mksortedLinkNode A) (a) (t)) )))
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
End Specs.

Module FnPtrSpec.
Module OsSortLinkGetTargetExpireTime.
Definition default : Assertion :=
  func_ptr_spec ( &( "OsSortLinkGetTargetExpireTime" ) ) Specs.OsSortLinkGetTargetExpireTime.default.
End OsSortLinkGetTargetExpireTime.
End FnPtrSpec.

(*----- Function OsSortLinkGetTargetExpireTime -----*)

Definition OsSortLinkGetTargetExpireTime_safety_wit_1 :=
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (a: A) (t: Z) (currTime: Z) (targetSortList: Z)  (PreH1 : (currTime >= t)) (PreH2 : (currTime >= 0)),
  ((( &( "targetSortList" ) )) # Ptr  |-> targetSortList)
  **  (storeA &((targetSortList)  # "SortLinkList" ->ₛ "sortLinkNode") a )
  **  ((&((targetSortList)  # "SortLinkList" ->ₛ "responseTime")) # UInt64  |-> t)
  **  ((( &( "currTime" ) )) # UInt64  |-> currTime)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition OsSortLinkGetTargetExpireTime_return_wit_1 :=
(
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (a: A) (t: Z) (currTime: Z) (targetSortList: Z)  (PreH1 : (currTime < t)) (PreH2 : (currTime >= 0)),
  (storeA &((targetSortList)  # "SortLinkList" ->ₛ "sortLinkNode") a )
  **  ((&((targetSortList)  # "SortLinkList" ->ₛ "responseTime")) # UInt64  |-> t)
|--
  “ (currTime < t) ”
  &&  “ ((t - currTime ) = (t - currTime )) ”
  &&  ((@storesortedLinkNode A) storeA &((targetSortList)  # "SortLinkList" ->ₛ "sortLinkNode") ((@mksortedLinkNode A) (a) (t)) )
) \/
(
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (a: A) (t: Z) (currTime: Z) (targetSortList: Z)  (PreH1 : (t <= UINT64_MAX)) (PreH2 : (t >= 0)) (PreH3 : (currTime < t)) (PreH4 : (currTime >= 0)),
  (storeA &((targetSortList)  # "SortLinkList" ->ₛ "sortLinkNode") a )
  **  ((&((targetSortList)  # "SortLinkList" ->ₛ "responseTime")) # UInt64  |-> t)
|--
  ((@storesortedLinkNode A) storeA &((targetSortList)  # "SortLinkList" ->ₛ "sortLinkNode") ((@mksortedLinkNode A) (a) (t)) )
).

Definition OsSortLinkGetTargetExpireTime_return_wit_1_split_goal_spatial :=
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (a: A) (t: Z) (currTime: Z) (targetSortList: Z)  (PreH1 : (t <= UINT64_MAX)) (PreH2 : (t >= 0)) (PreH3 : (currTime < t)) (PreH4 : (currTime >= 0)),
  (storeA &((targetSortList)  # "SortLinkList" ->ₛ "sortLinkNode") a )
  **  ((&((targetSortList)  # "SortLinkList" ->ₛ "responseTime")) # UInt64  |-> t)
|--
  ((@storesortedLinkNode A) storeA &((targetSortList)  # "SortLinkList" ->ₛ "sortLinkNode") ((@mksortedLinkNode A) (a) (t)) )
.

Definition OsSortLinkGetTargetExpireTime_return_wit_2 :=
(
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (a: A) (t: Z) (currTime: Z) (targetSortList: Z)  (PreH1 : (currTime >= t)) (PreH2 : (currTime >= 0)),
  (storeA &((targetSortList)  # "SortLinkList" ->ₛ "sortLinkNode") a )
  **  ((&((targetSortList)  # "SortLinkList" ->ₛ "responseTime")) # UInt64  |-> t)
|--
  “ (currTime >= t) ”
  &&  “ (0 = 0) ”
  &&  ((@storesortedLinkNode A) storeA &((targetSortList)  # "SortLinkList" ->ₛ "sortLinkNode") ((@mksortedLinkNode A) (a) (t)) )
) \/
(
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (a: A) (t: Z) (currTime: Z) (targetSortList: Z)  (PreH1 : (t <= UINT64_MAX)) (PreH2 : (t >= 0)) (PreH3 : (currTime >= t)) (PreH4 : (currTime >= 0)),
  (storeA &((targetSortList)  # "SortLinkList" ->ₛ "sortLinkNode") a )
  **  ((&((targetSortList)  # "SortLinkList" ->ₛ "responseTime")) # UInt64  |-> t)
|--
  ((@storesortedLinkNode A) storeA &((targetSortList)  # "SortLinkList" ->ₛ "sortLinkNode") ((@mksortedLinkNode A) (a) (t)) )
).

Definition OsSortLinkGetTargetExpireTime_return_wit_2_split_goal_spatial :=
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (a: A) (t: Z) (currTime: Z) (targetSortList: Z)  (PreH1 : (t <= UINT64_MAX)) (PreH2 : (t >= 0)) (PreH3 : (currTime >= t)) (PreH4 : (currTime >= 0)),
  (storeA &((targetSortList)  # "SortLinkList" ->ₛ "sortLinkNode") a )
  **  ((&((targetSortList)  # "SortLinkList" ->ₛ "responseTime")) # UInt64  |-> t)
|--
  ((@storesortedLinkNode A) storeA &((targetSortList)  # "SortLinkList" ->ₛ "sortLinkNode") ((@mksortedLinkNode A) (a) (t)) )
.

Definition OsSortLinkGetTargetExpireTime_partial_solve_wit_1 :=
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (a: A) (t: Z) (currTime: Z) (targetSortList: Z)  (PreH1 : (currTime >= 0)),
  ((@storesortedLinkNode A) storeA &((targetSortList)  # "SortLinkList" ->ₛ "sortLinkNode") ((@mksortedLinkNode A) (a) (t)) )
|--
  “ (currTime >= 0) ”
  &&  ((@storesortedLinkNode A) storeA &((targetSortList)  # "SortLinkList" ->ₛ "sortLinkNode") ((@mksortedLinkNode A) (a) (t)) )
.

Definition OsSortLinkGetTargetExpireTime_which_implies_wit_1 :=
(
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (a: A) (t: Z) (targetSortList: Z) ,
  ((@storesortedLinkNode A) storeA &((targetSortList)  # "SortLinkList" ->ₛ "sortLinkNode") ((@mksortedLinkNode A) (a) (t)) )
|--
  (storeA &((targetSortList)  # "SortLinkList" ->ₛ "sortLinkNode") a )
  **  ((&((targetSortList)  # "SortLinkList" ->ₛ "responseTime")) # UInt64  |-> t)
) \/
(
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (a: A) (t: Z) (targetSortList: Z) ,
  ((@storesortedLinkNode A) storeA &((targetSortList)  # "SortLinkList" ->ₛ "sortLinkNode") ((@mksortedLinkNode A) (a) (t)) )
|--
  (storeA &((targetSortList)  # "SortLinkList" ->ₛ "sortLinkNode") a )
  **  ((&((targetSortList)  # "SortLinkList" ->ₛ "responseTime")) # UInt64  |-> t)
).

Definition OsSortLinkGetTargetExpireTime_which_implies_wit_1_split_goal_spatial :=
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (a: A) (t: Z) (targetSortList: Z) ,
  ((@storesortedLinkNode A) storeA &((targetSortList)  # "SortLinkList" ->ₛ "sortLinkNode") ((@mksortedLinkNode A) (a) (t)) )
|--
  (storeA &((targetSortList)  # "SortLinkList" ->ₛ "sortLinkNode") a )
  **  ((&((targetSortList)  # "SortLinkList" ->ₛ "responseTime")) # UInt64  |-> t)
.

Module Type VC_Correct.

Include los_sortlink_Strategy_Correct.

Axiom proof_of_OsSortLinkGetTargetExpireTime_safety_wit_1 : OsSortLinkGetTargetExpireTime_safety_wit_1.
Axiom proof_of_OsSortLinkGetTargetExpireTime_return_wit_1 : OsSortLinkGetTargetExpireTime_return_wit_1.
Axiom proof_of_OsSortLinkGetTargetExpireTime_return_wit_2 : OsSortLinkGetTargetExpireTime_return_wit_2.
Axiom proof_of_OsSortLinkGetTargetExpireTime_partial_solve_wit_1 : OsSortLinkGetTargetExpireTime_partial_solve_wit_1.
Axiom proof_of_OsSortLinkGetTargetExpireTime_which_implies_wit_1 : OsSortLinkGetTargetExpireTime_which_implies_wit_1.

End VC_Correct.
