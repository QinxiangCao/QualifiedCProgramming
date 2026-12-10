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
Module OsGetNextExpireTime.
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
End OsGetNextExpireTime.
Module GetSortLinkNextExpireTime.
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
  (((@store_sorted_dll A) storeA &((sortHead)  # "SortLinkAttribute" ->ₛ "sortLink") l )
  **  ((( &( "OS_SORT_LINK_UINT64_MAX" ) )) # UInt64  |-> ((Z.lxor 2 64) - 1 ))))
  (fun '((_ as sortHead), ((_ as startTime), (_ as tickPrecision))) retval =>
  (“ (retval = ((@getFirstNodeExpireTime A) (l) (startTime) (tickPrecision))) ”
  &&  ((@store_sorted_dll A) storeA &((sortHead)  # "SortLinkAttribute" ->ₛ "sortLink") l )
  **  ((( &( "OS_SORT_LINK_UINT64_MAX" ) )) # UInt64  |-> ((Z.lxor 2 64) - 1 ))))
  F.
End GetSortLinkNextExpireTime.
End Specs.

Module FnPtrSpec.
Module OsGetNextExpireTime.
Definition default : Assertion :=
  func_ptr_spec ( &( "OsGetNextExpireTime" ) ) Specs.OsGetNextExpireTime.default.
End OsGetNextExpireTime.
Module GetSortLinkNextExpireTime.
Definition swmtrSpec : Assertion :=
  func_ptr_spec ( &( "GetSortLinkNextExpireTime" ) ) Specs.GetSortLinkNextExpireTime.swmtrSpec.
Definition taskSpec : Assertion :=
  func_ptr_spec ( &( "GetSortLinkNextExpireTime" ) ) Specs.GetSortLinkNextExpireTime.taskSpec.
Definition highSpec : Assertion :=
  func_ptr_spec ( &( "GetSortLinkNextExpireTime" ) ) Specs.GetSortLinkNextExpireTime.highSpec.
End GetSortLinkNextExpireTime.
End FnPtrSpec.

(*----- Function OsGetNextExpireTime -----*)

Definition OsGetNextExpireTime_return_wit_1 :=
(
forall (sg: StableGlobVars) (l1: (@list (@DL_Node (@sortedLinkNode Z)))) (l2: (@list (@DL_Node (@sortedLinkNode Z)))) (startTime: Z) (tickPrecision: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval >= retval_2)) (PreH2 : (retval_2 = ((@getFirstNodeExpireTime Z) (l2) (startTime) (tickPrecision)))) (PreH3 : (retval = ((@getFirstNodeExpireTime Z) (l1) (startTime) (tickPrecision)))),
  (store_swtmr_sorted_dll sg l2 )
  **  ((( &( "OS_SORT_LINK_UINT64_MAX" ) )) # UInt64  |-> ((Z.lxor 2 64) - 1 ))
  **  (store_task_sorted_dll sg l1 )
|--
  “ (retval_2 = ((@getminExpireTime Z) (l1) (l2) (startTime) (tickPrecision))) ”
  &&  (store_task_sorted_dll sg l1 )
  **  (store_swtmr_sorted_dll sg l2 )
  **  ((( &( "OS_SORT_LINK_UINT64_MAX" ) )) # UInt64  |-> ((Z.lxor 2 64) - 1 ))
) \/
(
forall (sg: StableGlobVars) (l1: (@list (@DL_Node (@sortedLinkNode Z)))) (l2: (@list (@DL_Node (@sortedLinkNode Z)))) (startTime: Z) (tickPrecision: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval >= retval_2)) (PreH2 : (retval_2 = ((@getFirstNodeExpireTime Z) (l2) (startTime) (tickPrecision)))) (PreH3 : (retval = ((@getFirstNodeExpireTime Z) (l1) (startTime) (tickPrecision)))),
  TT && emp 
|--
  “ (retval_2 = ((@getminExpireTime Z) (l1) (l2) (startTime) (tickPrecision))) ”
  &&  emp
).

Definition OsGetNextExpireTime_return_wit_1_split_goal_1 :=
forall (sg: StableGlobVars) (l1: (@list (@DL_Node (@sortedLinkNode Z)))) (l2: (@list (@DL_Node (@sortedLinkNode Z)))) (startTime: Z) (tickPrecision: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval >= retval_2)) (PreH2 : (retval_2 = ((@getFirstNodeExpireTime Z) (l2) (startTime) (tickPrecision)))) (PreH3 : (retval = ((@getFirstNodeExpireTime Z) (l1) (startTime) (tickPrecision)))),
  (retval_2 = ((@getminExpireTime Z) (l1) (l2) (startTime) (tickPrecision)))
.

Definition OsGetNextExpireTime_return_wit_2 :=
(
forall (sg: StableGlobVars) (l1: (@list (@DL_Node (@sortedLinkNode Z)))) (l2: (@list (@DL_Node (@sortedLinkNode Z)))) (startTime: Z) (tickPrecision: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval < retval_2)) (PreH2 : (retval_2 = ((@getFirstNodeExpireTime Z) (l2) (startTime) (tickPrecision)))) (PreH3 : (retval = ((@getFirstNodeExpireTime Z) (l1) (startTime) (tickPrecision)))),
  (store_swtmr_sorted_dll sg l2 )
  **  ((( &( "OS_SORT_LINK_UINT64_MAX" ) )) # UInt64  |-> ((Z.lxor 2 64) - 1 ))
  **  (store_task_sorted_dll sg l1 )
|--
  “ (retval = ((@getminExpireTime Z) (l1) (l2) (startTime) (tickPrecision))) ”
  &&  (store_task_sorted_dll sg l1 )
  **  (store_swtmr_sorted_dll sg l2 )
  **  ((( &( "OS_SORT_LINK_UINT64_MAX" ) )) # UInt64  |-> ((Z.lxor 2 64) - 1 ))
) \/
(
forall (sg: StableGlobVars) (l1: (@list (@DL_Node (@sortedLinkNode Z)))) (l2: (@list (@DL_Node (@sortedLinkNode Z)))) (startTime: Z) (tickPrecision: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval < retval_2)) (PreH2 : (retval_2 = ((@getFirstNodeExpireTime Z) (l2) (startTime) (tickPrecision)))) (PreH3 : (retval = ((@getFirstNodeExpireTime Z) (l1) (startTime) (tickPrecision)))),
  TT && emp 
|--
  “ (retval = ((@getminExpireTime Z) (l1) (l2) (startTime) (tickPrecision))) ”
  &&  emp
).

Definition OsGetNextExpireTime_return_wit_2_split_goal_1 :=
forall (sg: StableGlobVars) (l1: (@list (@DL_Node (@sortedLinkNode Z)))) (l2: (@list (@DL_Node (@sortedLinkNode Z)))) (startTime: Z) (tickPrecision: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval < retval_2)) (PreH2 : (retval_2 = ((@getFirstNodeExpireTime Z) (l2) (startTime) (tickPrecision)))) (PreH3 : (retval = ((@getFirstNodeExpireTime Z) (l1) (startTime) (tickPrecision)))),
  (retval = ((@getminExpireTime Z) (l1) (l2) (startTime) (tickPrecision)))
.

Definition OsGetNextExpireTime_partial_solve_wit_1 :=
forall (sg: StableGlobVars) (l1: (@list (@DL_Node (@sortedLinkNode Z)))) (l2: (@list (@DL_Node (@sortedLinkNode Z)))) ,
  (store_task_sorted_dll sg l1 )
  **  (store_swtmr_sorted_dll sg l2 )
  **  ((( &( "OS_SORT_LINK_UINT64_MAX" ) )) # UInt64  |-> ((Z.lxor 2 64) - 1 ))
|--
  “ (( &( "g_taskSortLink" ) ) = ( &( "g_taskSortLink" ) )) ”
  &&  (store_task_sorted_dll sg l1 )
  **  ((( &( "OS_SORT_LINK_UINT64_MAX" ) )) # UInt64  |-> ((Z.lxor 2 64) - 1 ))
  **  (store_swtmr_sorted_dll sg l2 )
.

Definition OsGetNextExpireTime_partial_solve_wit_2 :=
forall (sg: StableGlobVars) (l1: (@list (@DL_Node (@sortedLinkNode Z)))) (l2: (@list (@DL_Node (@sortedLinkNode Z)))) (startTime: Z) (tickPrecision: Z) (retval: Z)  (PreH1 : (retval = ((@getFirstNodeExpireTime Z) (l1) (startTime) (tickPrecision)))),
  (store_task_sorted_dll sg l1 )
  **  ((( &( "OS_SORT_LINK_UINT64_MAX" ) )) # UInt64  |-> ((Z.lxor 2 64) - 1 ))
  **  (store_swtmr_sorted_dll sg l2 )
|--
  “ (( &( "g_swtmrSortLink" ) ) = ( &( "g_swtmrSortLink" ) )) ”
  &&  “ (retval = ((@getFirstNodeExpireTime Z) (l1) (startTime) (tickPrecision))) ”
  &&  (store_swtmr_sorted_dll sg l2 )
  **  ((( &( "OS_SORT_LINK_UINT64_MAX" ) )) # UInt64  |-> ((Z.lxor 2 64) - 1 ))
  **  (store_task_sorted_dll sg l1 )
.

(* Shallow FunAssertion specs for GetSortLinkNextExpireTime. *)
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
  (((@store_sorted_dll A) storeA &((sortHead)  # "SortLinkAttribute" ->ₛ "sortLink") l )
  **  ((( &( "OS_SORT_LINK_UINT64_MAX" ) )) # UInt64  |-> ((Z.lxor 2 64) - 1 ))))
  (fun '((_ as sortHead), ((_ as startTime), (_ as tickPrecision))) retval =>
  (“ (retval = ((@getFirstNodeExpireTime A) (l) (startTime) (tickPrecision))) ”
  &&  ((@store_sorted_dll A) storeA &((sortHead)  # "SortLinkAttribute" ->ₛ "sortLink") l )
  **  ((( &( "OS_SORT_LINK_UINT64_MAX" ) )) # UInt64  |-> ((Z.lxor 2 64) - 1 ))))
  F.

Definition GetSortLinkNextExpireTime_highSpec_entail_swmtrSpec :=
forall (sg: StableGlobVars) (l: (@list (@DL_Node (@sortedLinkNode Z)))) (sortHead: Z) (startTime: Z) (tickPrecision: Z) ,
  (“ (sortHead = ( &( "g_swtmrSortLink" ) )) ”
  &&  (store_swtmr_sorted_dll sg l )
  **  ((( &( "OS_SORT_LINK_UINT64_MAX" ) )) # UInt64  |-> ((Z.lxor 2 64) - 1 )))
|--
EX (A: Type) (storeA: (Z -> (A -> Assertion))) (l_2: (@list (@DL_Node (@sortedLinkNode A)))) ,
  (((@store_sorted_dll A) storeA &((sortHead)  # "SortLinkAttribute" ->ₛ "sortLink") l_2 )
  **  ((( &( "OS_SORT_LINK_UINT64_MAX" ) )) # UInt64  |-> ((Z.lxor 2 64) - 1 )))
  **
  (ALL (retval: Z),
  (“ (retval = ((@getFirstNodeExpireTime A) (l_2) (startTime) (tickPrecision))) ”
  &&  ((@store_sorted_dll A) storeA &((sortHead)  # "SortLinkAttribute" ->ₛ "sortLink") l_2 )
  **  ((( &( "OS_SORT_LINK_UINT64_MAX" ) )) # UInt64  |-> ((Z.lxor 2 64) - 1 )))
  -*
  (“ (retval = ((@getFirstNodeExpireTime Z) (l) (startTime) (tickPrecision))) ”
  &&  (store_swtmr_sorted_dll sg l )
  **  ((( &( "OS_SORT_LINK_UINT64_MAX" ) )) # UInt64  |-> ((Z.lxor 2 64) - 1 ))))
.

Definition GetSortLinkNextExpireTime_highSpec_entail_taskSpec :=
forall (sg: StableGlobVars) (l: (@list (@DL_Node (@sortedLinkNode Z)))) (sortHead: Z) (startTime: Z) (tickPrecision: Z) ,
  (“ (sortHead = ( &( "g_taskSortLink" ) )) ”
  &&  (store_task_sorted_dll sg l )
  **  ((( &( "OS_SORT_LINK_UINT64_MAX" ) )) # UInt64  |-> ((Z.lxor 2 64) - 1 )))
|--
EX (A: Type) (storeA: (Z -> (A -> Assertion))) (l_2: (@list (@DL_Node (@sortedLinkNode A)))) ,
  (((@store_sorted_dll A) storeA &((sortHead)  # "SortLinkAttribute" ->ₛ "sortLink") l_2 )
  **  ((( &( "OS_SORT_LINK_UINT64_MAX" ) )) # UInt64  |-> ((Z.lxor 2 64) - 1 )))
  **
  (ALL (retval: Z),
  (“ (retval = ((@getFirstNodeExpireTime A) (l_2) (startTime) (tickPrecision))) ”
  &&  ((@store_sorted_dll A) storeA &((sortHead)  # "SortLinkAttribute" ->ₛ "sortLink") l_2 )
  **  ((( &( "OS_SORT_LINK_UINT64_MAX" ) )) # UInt64  |-> ((Z.lxor 2 64) - 1 )))
  -*
  (“ (retval = ((@getFirstNodeExpireTime Z) (l) (startTime) (tickPrecision))) ”
  &&  (store_task_sorted_dll sg l )
  **  ((( &( "OS_SORT_LINK_UINT64_MAX" ) )) # UInt64  |-> ((Z.lxor 2 64) - 1 ))))
.

Module Type VC_Correct.

Include los_sortlink_Strategy_Correct.

Axiom proof_of_OsGetNextExpireTime_return_wit_1 : OsGetNextExpireTime_return_wit_1.
Axiom proof_of_OsGetNextExpireTime_return_wit_2 : OsGetNextExpireTime_return_wit_2.
Axiom proof_of_OsGetNextExpireTime_partial_solve_wit_1 : OsGetNextExpireTime_partial_solve_wit_1.
Axiom proof_of_OsGetNextExpireTime_partial_solve_wit_2 : OsGetNextExpireTime_partial_solve_wit_2.
Axiom proof_of_GetSortLinkNextExpireTime_highSpec_entail_swmtrSpec : GetSortLinkNextExpireTime_highSpec_entail_swmtrSpec.
Axiom proof_of_GetSortLinkNextExpireTime_highSpec_entail_taskSpec : GetSortLinkNextExpireTime_highSpec_entail_taskSpec.

End VC_Correct.
