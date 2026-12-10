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
Module OsSortLinkResponseTimeConvertFreq.
Definition default : naive_C_Rules.Spec ([u64], void)%ctype :=
  fun F =>
ALL (n: Z),
ALL (sg: StableGlobVars),
ALL (l1: (@list (@DL_Node (@sortedLinkNode Z)))),
ALL (l2: (@list (@DL_Node (@sortedLinkNode Z)))),
HoareFun ([u64], void)%ctype
  (fun oldFreq =>
  (“ (oldFreq <> 0) ”
  &&  (store_task_sorted_dll sg l1 )
  **  (store_swtmr_sorted_dll sg l2 )
  **  ((( &( "g_sysClock" ) )) # UInt64  |-> n)))
  (fun oldFreq (_ : unit) =>
  (“ (oldFreq <> 0) ”
  &&  (store_task_sorted_dll sg ((@updateNodeTime Z) (l1) (oldFreq) (n)) )
  **  (store_swtmr_sorted_dll sg ((@updateNodeTime Z) (l2) (oldFreq) (n)) )
  **  ((( &( "g_sysClock" ) )) # UInt64  |-> n)))
  F.
End OsSortLinkResponseTimeConvertFreq.
Module SortLinkNodeTimeUpdate.
Definition swmtrSpec : naive_C_Rules.Spec ([ * struct "SortLinkAttribute"; u64], void)%ctype :=
  fun F =>
ALL (n: Z),
ALL (sg: StableGlobVars),
ALL (l: (@list (@DL_Node (@sortedLinkNode Z)))),
HoareFun ([ * struct "SortLinkAttribute"; u64], void)%ctype
  (fun '((_ as sortLinkHead), (_ as oldFreq)) =>
  (“ (oldFreq <> 0) ”
  &&  “ (sortLinkHead = ( &( "g_swtmrSortLink" ) )) ”
  &&  (store_swtmr_sorted_dll sg l )
  **  ((( &( "g_sysClock" ) )) # UInt64  |-> n)))
  (fun '((_ as sortLinkHead), (_ as oldFreq)) (_ : unit) =>
  ((store_swtmr_sorted_dll sg ((@updateNodeTime Z) (l) (oldFreq) (n)) )
  **  ((( &( "g_sysClock" ) )) # UInt64  |-> n)))
  F.
Definition taskSpec : naive_C_Rules.Spec ([ * struct "SortLinkAttribute"; u64], void)%ctype :=
  fun F =>
ALL (n: Z),
ALL (sg: StableGlobVars),
ALL (l: (@list (@DL_Node (@sortedLinkNode Z)))),
HoareFun ([ * struct "SortLinkAttribute"; u64], void)%ctype
  (fun '((_ as sortLinkHead), (_ as oldFreq)) =>
  (“ (oldFreq <> 0) ”
  &&  “ (sortLinkHead = ( &( "g_taskSortLink" ) )) ”
  &&  (store_task_sorted_dll sg l )
  **  ((( &( "g_sysClock" ) )) # UInt64  |-> n)))
  (fun '((_ as sortLinkHead), (_ as oldFreq)) (_ : unit) =>
  ((store_task_sorted_dll sg ((@updateNodeTime Z) (l) (oldFreq) (n)) )
  **  ((( &( "g_sysClock" ) )) # UInt64  |-> n)))
  F.
Definition highSpec : naive_C_Rules.Spec ([ * struct "SortLinkAttribute"; u64], void)%ctype :=
  fun F =>
ALL A : Type,
ALL (n: Z),
ALL (storeA: (Z -> (A -> Assertion))),
ALL (l: (@list (@DL_Node (@sortedLinkNode A)))),
HoareFun ([ * struct "SortLinkAttribute"; u64], void)%ctype
  (fun '((_ as sortLinkHead), (_ as oldFreq)) =>
  (“ (oldFreq <> 0) ”
  &&  ((@store_sorted_dll A) storeA &((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink") l )
  **  ((( &( "g_sysClock" ) )) # UInt64  |-> n)))
  (fun '((_ as sortLinkHead), (_ as oldFreq)) (_ : unit) =>
  (((@store_sorted_dll A) storeA &((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink") ((@updateNodeTime A) (l) (oldFreq) (n)) )
  **  ((( &( "g_sysClock" ) )) # UInt64  |-> n)))
  F.
End SortLinkNodeTimeUpdate.
End Specs.

Module FnPtrSpec.
Module OsSortLinkResponseTimeConvertFreq.
Definition default : Assertion :=
  func_ptr_spec ( &( "OsSortLinkResponseTimeConvertFreq" ) ) Specs.OsSortLinkResponseTimeConvertFreq.default.
End OsSortLinkResponseTimeConvertFreq.
Module SortLinkNodeTimeUpdate.
Definition swmtrSpec : Assertion :=
  func_ptr_spec ( &( "SortLinkNodeTimeUpdate" ) ) Specs.SortLinkNodeTimeUpdate.swmtrSpec.
Definition taskSpec : Assertion :=
  func_ptr_spec ( &( "SortLinkNodeTimeUpdate" ) ) Specs.SortLinkNodeTimeUpdate.taskSpec.
Definition highSpec : Assertion :=
  func_ptr_spec ( &( "SortLinkNodeTimeUpdate" ) ) Specs.SortLinkNodeTimeUpdate.highSpec.
End SortLinkNodeTimeUpdate.
End FnPtrSpec.

(*----- Function OsSortLinkResponseTimeConvertFreq -----*)

Definition OsSortLinkResponseTimeConvertFreq_return_wit_1 :=
forall (n: Z) (sg: StableGlobVars) (l1: (@list (@DL_Node (@sortedLinkNode Z)))) (l2: (@list (@DL_Node (@sortedLinkNode Z)))) (oldFreq: Z)  (PreH1 : (oldFreq <> 0)),
  (store_swtmr_sorted_dll sg ((@updateNodeTime Z) (l2) (oldFreq) (n)) )
  **  ((( &( "g_sysClock" ) )) # UInt64  |-> n)
  **  (store_task_sorted_dll sg ((@updateNodeTime Z) (l1) (oldFreq) (n)) )
|--
  “ (oldFreq <> 0) ”
  &&  (store_task_sorted_dll sg ((@updateNodeTime Z) (l1) (oldFreq) (n)) )
  **  (store_swtmr_sorted_dll sg ((@updateNodeTime Z) (l2) (oldFreq) (n)) )
  **  ((( &( "g_sysClock" ) )) # UInt64  |-> n)
.

Definition OsSortLinkResponseTimeConvertFreq_partial_solve_wit_1 :=
forall (n: Z) (sg: StableGlobVars) (l1: (@list (@DL_Node (@sortedLinkNode Z)))) (l2: (@list (@DL_Node (@sortedLinkNode Z)))) (oldFreq: Z)  (PreH1 : (oldFreq <> 0)),
  (store_task_sorted_dll sg l1 )
  **  (store_swtmr_sorted_dll sg l2 )
  **  ((( &( "g_sysClock" ) )) # UInt64  |-> n)
|--
  “ (oldFreq <> 0) ”
  &&  “ (( &( "g_taskSortLink" ) ) = ( &( "g_taskSortLink" ) )) ”
  &&  “ (oldFreq <> 0) ”
  &&  (store_task_sorted_dll sg l1 )
  **  ((( &( "g_sysClock" ) )) # UInt64  |-> n)
  **  (store_swtmr_sorted_dll sg l2 )
.

Definition OsSortLinkResponseTimeConvertFreq_partial_solve_wit_2 :=
forall (n: Z) (sg: StableGlobVars) (l1: (@list (@DL_Node (@sortedLinkNode Z)))) (l2: (@list (@DL_Node (@sortedLinkNode Z)))) (oldFreq: Z)  (PreH1 : (oldFreq <> 0)),
  (store_task_sorted_dll sg ((@updateNodeTime Z) (l1) (oldFreq) (n)) )
  **  ((( &( "g_sysClock" ) )) # UInt64  |-> n)
  **  (store_swtmr_sorted_dll sg l2 )
|--
  “ (oldFreq <> 0) ”
  &&  “ (( &( "g_swtmrSortLink" ) ) = ( &( "g_swtmrSortLink" ) )) ”
  &&  “ (oldFreq <> 0) ”
  &&  (store_swtmr_sorted_dll sg l2 )
  **  ((( &( "g_sysClock" ) )) # UInt64  |-> n)
  **  (store_task_sorted_dll sg ((@updateNodeTime Z) (l1) (oldFreq) (n)) )
.

(* Shallow FunAssertion specs for SortLinkNodeTimeUpdate. *)
Definition SortLinkNodeTimeUpdate_sig : FuncSig := ([ * struct "SortLinkAttribute"; u64], void)%ctype.

Definition SortLinkNodeTimeUpdate_swmtrSpec : naive_C_Rules.Spec SortLinkNodeTimeUpdate_sig :=
  fun F =>
ALL (n: Z),
ALL (sg: StableGlobVars),
ALL (l: (@list (@DL_Node (@sortedLinkNode Z)))),
HoareFun ([ * struct "SortLinkAttribute"; u64], void)%ctype
  (fun '((_ as sortLinkHead), (_ as oldFreq)) =>
  (“ (oldFreq <> 0) ”
  &&  “ (sortLinkHead = ( &( "g_swtmrSortLink" ) )) ”
  &&  (store_swtmr_sorted_dll sg l )
  **  ((( &( "g_sysClock" ) )) # UInt64  |-> n)))
  (fun '((_ as sortLinkHead), (_ as oldFreq)) (_ : unit) =>
  ((store_swtmr_sorted_dll sg ((@updateNodeTime Z) (l) (oldFreq) (n)) )
  **  ((( &( "g_sysClock" ) )) # UInt64  |-> n)))
  F.

Definition SortLinkNodeTimeUpdate_taskSpec : naive_C_Rules.Spec SortLinkNodeTimeUpdate_sig :=
  fun F =>
ALL (n: Z),
ALL (sg: StableGlobVars),
ALL (l: (@list (@DL_Node (@sortedLinkNode Z)))),
HoareFun ([ * struct "SortLinkAttribute"; u64], void)%ctype
  (fun '((_ as sortLinkHead), (_ as oldFreq)) =>
  (“ (oldFreq <> 0) ”
  &&  “ (sortLinkHead = ( &( "g_taskSortLink" ) )) ”
  &&  (store_task_sorted_dll sg l )
  **  ((( &( "g_sysClock" ) )) # UInt64  |-> n)))
  (fun '((_ as sortLinkHead), (_ as oldFreq)) (_ : unit) =>
  ((store_task_sorted_dll sg ((@updateNodeTime Z) (l) (oldFreq) (n)) )
  **  ((( &( "g_sysClock" ) )) # UInt64  |-> n)))
  F.

Definition SortLinkNodeTimeUpdate_highSpec : naive_C_Rules.Spec SortLinkNodeTimeUpdate_sig :=
  fun F =>
ALL A : Type,
ALL (n: Z),
ALL (storeA: (Z -> (A -> Assertion))),
ALL (l: (@list (@DL_Node (@sortedLinkNode A)))),
HoareFun ([ * struct "SortLinkAttribute"; u64], void)%ctype
  (fun '((_ as sortLinkHead), (_ as oldFreq)) =>
  (“ (oldFreq <> 0) ”
  &&  ((@store_sorted_dll A) storeA &((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink") l )
  **  ((( &( "g_sysClock" ) )) # UInt64  |-> n)))
  (fun '((_ as sortLinkHead), (_ as oldFreq)) (_ : unit) =>
  (((@store_sorted_dll A) storeA &((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink") ((@updateNodeTime A) (l) (oldFreq) (n)) )
  **  ((( &( "g_sysClock" ) )) # UInt64  |-> n)))
  F.

Definition SortLinkNodeTimeUpdate_highSpec_entail_swmtrSpec :=
forall (n: Z) (sg: StableGlobVars) (l: (@list (@DL_Node (@sortedLinkNode Z)))) (sortLinkHead: Z) (oldFreq: Z) ,
  (“ (oldFreq <> 0) ”
  &&  “ (sortLinkHead = ( &( "g_swtmrSortLink" ) )) ”
  &&  (store_swtmr_sorted_dll sg l )
  **  ((( &( "g_sysClock" ) )) # UInt64  |-> n))
|--
EX (A: Type) (n_2: Z) (storeA: (Z -> (A -> Assertion))) (l_2: (@list (@DL_Node (@sortedLinkNode A)))) ,
  (“ (oldFreq <> 0) ”
  &&  ((@store_sorted_dll A) storeA &((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink") l_2 )
  **  ((( &( "g_sysClock" ) )) # UInt64  |-> n_2))
  **
  (  (((@store_sorted_dll A) storeA &((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink") ((@updateNodeTime A) (l_2) (oldFreq) (n_2)) )
  **  ((( &( "g_sysClock" ) )) # UInt64  |-> n_2))
  -*
  ((store_swtmr_sorted_dll sg ((@updateNodeTime Z) (l) (oldFreq) (n)) )
  **  ((( &( "g_sysClock" ) )) # UInt64  |-> n)))
.

Definition SortLinkNodeTimeUpdate_highSpec_entail_taskSpec :=
forall (n: Z) (sg: StableGlobVars) (l: (@list (@DL_Node (@sortedLinkNode Z)))) (sortLinkHead: Z) (oldFreq: Z) ,
  (“ (oldFreq <> 0) ”
  &&  “ (sortLinkHead = ( &( "g_taskSortLink" ) )) ”
  &&  (store_task_sorted_dll sg l )
  **  ((( &( "g_sysClock" ) )) # UInt64  |-> n))
|--
EX (A: Type) (n_2: Z) (storeA: (Z -> (A -> Assertion))) (l_2: (@list (@DL_Node (@sortedLinkNode A)))) ,
  (“ (oldFreq <> 0) ”
  &&  ((@store_sorted_dll A) storeA &((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink") l_2 )
  **  ((( &( "g_sysClock" ) )) # UInt64  |-> n_2))
  **
  (  (((@store_sorted_dll A) storeA &((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink") ((@updateNodeTime A) (l_2) (oldFreq) (n_2)) )
  **  ((( &( "g_sysClock" ) )) # UInt64  |-> n_2))
  -*
  ((store_task_sorted_dll sg ((@updateNodeTime Z) (l) (oldFreq) (n)) )
  **  ((( &( "g_sysClock" ) )) # UInt64  |-> n)))
.

Module Type VC_Correct.

Include los_sortlink_Strategy_Correct.

Axiom proof_of_OsSortLinkResponseTimeConvertFreq_return_wit_1 : OsSortLinkResponseTimeConvertFreq_return_wit_1.
Axiom proof_of_OsSortLinkResponseTimeConvertFreq_partial_solve_wit_1 : OsSortLinkResponseTimeConvertFreq_partial_solve_wit_1.
Axiom proof_of_OsSortLinkResponseTimeConvertFreq_partial_solve_wit_2 : OsSortLinkResponseTimeConvertFreq_partial_solve_wit_2.
Axiom proof_of_SortLinkNodeTimeUpdate_highSpec_entail_swmtrSpec : SortLinkNodeTimeUpdate_highSpec_entail_swmtrSpec.
Axiom proof_of_SortLinkNodeTimeUpdate_highSpec_entail_taskSpec : SortLinkNodeTimeUpdate_highSpec_entail_taskSpec.

End VC_Correct.
