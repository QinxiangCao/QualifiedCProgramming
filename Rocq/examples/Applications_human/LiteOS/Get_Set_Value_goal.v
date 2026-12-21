From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.Applications_human.LiteOS Require Import Get_Set_Value_c_program.
From SimpleC.EE.Applications_human Require Import los_sortlink_strategy_goal.
From SimpleC.EE.Applications_human Require Import los_sortlink_strategy_proof.
From SimpleC.EE.Applications_human.LiteOS Require Import Get_Set_Value_c_program_spec.
Import Get_Set_Value_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.glob_vars_and_defs.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.Los_Verify_State_def.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.sortlink.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.dll.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.tick_backup.
Local Open Scope sac_scope.

(*----- Function GET_SORTLIST_VALUE -----*)

Definition GET_SORTLIST_VALUE_return_wit_1 :=
(
forall (A: Type) (a: A) (t: Z) (storeA: (Z -> (A -> Assertion))) (sortList: Z) ,
  (storeA &(((RE_const (sortList) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode") a )
  **  ((&(((RE_const (sortList) (FET_struct "SortLinkList"))) ->ₛ "responseTime")) # UInt64  |-> t)
|--
  “ (t = t) ”
  &&  ((@storesortedLinkNode A) storeA &(((RE_const (sortList) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode") ((@mksortedLinkNode A) (a) (t)) )
) \/
(
forall (A: Type) (a: A) (t: Z) (storeA: (Z -> (A -> Assertion))) (sortList: Z)  (PreH1 : (t <= UINT64_MAX)) (PreH2 : (t >= 0)),
  (storeA &(((RE_const (sortList) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode") a )
  **  ((&(((RE_const (sortList) (FET_struct "SortLinkList"))) ->ₛ "responseTime")) # UInt64  |-> t)
|--
  ((@storesortedLinkNode A) storeA &(((RE_const (sortList) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode") ((@mksortedLinkNode A) (a) (t)) )
).

Definition GET_SORTLIST_VALUE_return_wit_1_split_goal_spatial :=
forall (A: Type) (a: A) (t: Z) (storeA: (Z -> (A -> Assertion))) (sortList: Z)  (PreH1 : (t <= UINT64_MAX)) (PreH2 : (t >= 0)),
  (storeA &(((RE_const (sortList) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode") a )
  **  ((&(((RE_const (sortList) (FET_struct "SortLinkList"))) ->ₛ "responseTime")) # UInt64  |-> t)
|--
  ((@storesortedLinkNode A) storeA &(((RE_const (sortList) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode") ((@mksortedLinkNode A) (a) (t)) )
.

Definition GET_SORTLIST_VALUE_partial_solve_wit_1 :=
forall (A: Type) (a: A) (t: Z) (storeA: (Z -> (A -> Assertion))) (sortList: Z) ,
  ((@storesortedLinkNode A) storeA &(((RE_const (sortList) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode") ((@mksortedLinkNode A) (a) (t)) )
|--
  ((@storesortedLinkNode A) storeA &(((RE_const (sortList) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode") ((@mksortedLinkNode A) (a) (t)) )
.

Definition GET_SORTLIST_VALUE_which_implies_wit_1 :=
(
forall (A: Type) (a: A) (t: Z) (storeA: (Z -> (A -> Assertion))) (sortList: Z) ,
  ((@storesortedLinkNode A) storeA &(((RE_const (sortList) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode") ((@mksortedLinkNode A) (a) (t)) )
|--
  (storeA &(((RE_const (sortList) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode") a )
  **  ((&(((RE_const (sortList) (FET_struct "SortLinkList"))) ->ₛ "responseTime")) # UInt64  |-> t)
) \/
(
forall (A: Type) (a: A) (t: Z) (storeA: (Z -> (A -> Assertion))) (sortList: Z) ,
  ((@storesortedLinkNode A) storeA &(((RE_const (sortList) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode") ((@mksortedLinkNode A) (a) (t)) )
|--
  (storeA &(((RE_const (sortList) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode") a )
  **  ((&(((RE_const (sortList) (FET_struct "SortLinkList"))) ->ₛ "responseTime")) # UInt64  |-> t)
).

Definition GET_SORTLIST_VALUE_which_implies_wit_1_split_goal_spatial :=
forall (A: Type) (a: A) (t: Z) (storeA: (Z -> (A -> Assertion))) (sortList: Z) ,
  ((@storesortedLinkNode A) storeA &(((RE_const (sortList) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode") ((@mksortedLinkNode A) (a) (t)) )
|--
  (storeA &(((RE_const (sortList) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode") a )
  **  ((&(((RE_const (sortList) (FET_struct "SortLinkList"))) ->ₛ "responseTime")) # UInt64  |-> t)
.

(*----- Function SET_SORTLIST_VALUE -----*)

Definition SET_SORTLIST_VALUE_return_wit_1 :=
(
forall (A: Type) (a: A) (storeA: (Z -> (A -> Assertion))) (sortList: Z) (value: Z) ,
  (storeA &(((RE_const (sortList) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode") a )
  **  ((&(((RE_const (sortList) (FET_struct "SortLinkList"))) ->ₛ "responseTime")) # UInt64  |-> value)
|--
  ((@storesortedLinkNode A) storeA &(((RE_const (sortList) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode") ((@mksortedLinkNode A) (a) (value)) )
) \/
(
forall (A: Type) (a: A) (storeA: (Z -> (A -> Assertion))) (sortList: Z) (value: Z)  (PreH1 : (value <= UINT64_MAX)) (PreH2 : (value >= 0)),
  (storeA &(((RE_const (sortList) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode") a )
  **  ((&(((RE_const (sortList) (FET_struct "SortLinkList"))) ->ₛ "responseTime")) # UInt64  |-> value)
|--
  ((@storesortedLinkNode A) storeA &(((RE_const (sortList) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode") ((@mksortedLinkNode A) (a) (value)) )
).

Definition SET_SORTLIST_VALUE_return_wit_1_split_goal_spatial :=
forall (A: Type) (a: A) (storeA: (Z -> (A -> Assertion))) (sortList: Z) (value: Z)  (PreH1 : (value <= UINT64_MAX)) (PreH2 : (value >= 0)),
  (storeA &(((RE_const (sortList) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode") a )
  **  ((&(((RE_const (sortList) (FET_struct "SortLinkList"))) ->ₛ "responseTime")) # UInt64  |-> value)
|--
  ((@storesortedLinkNode A) storeA &(((RE_const (sortList) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode") ((@mksortedLinkNode A) (a) (value)) )
.

Definition SET_SORTLIST_VALUE_partial_solve_wit_1 :=
forall (A: Type) (a: A) (t: Z) (storeA: (Z -> (A -> Assertion))) (sortList: Z) ,
  ((@storesortedLinkNode A) storeA &(((RE_const (sortList) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode") ((@mksortedLinkNode A) (a) (t)) )
|--
  ((@storesortedLinkNode A) storeA &(((RE_const (sortList) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode") ((@mksortedLinkNode A) (a) (t)) )
.

Definition SET_SORTLIST_VALUE_which_implies_wit_1 :=
(
forall (A: Type) (a: A) (t: Z) (storeA: (Z -> (A -> Assertion))) (sortList: Z) ,
  ((@storesortedLinkNode A) storeA &(((RE_const (sortList) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode") ((@mksortedLinkNode A) (a) (t)) )
|--
  (storeA &(((RE_const (sortList) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode") a )
  **  ((&(((RE_const (sortList) (FET_struct "SortLinkList"))) ->ₛ "responseTime")) # UInt64  |-> t)
) \/
(
forall (A: Type) (a: A) (t: Z) (storeA: (Z -> (A -> Assertion))) (sortList: Z) ,
  ((@storesortedLinkNode A) storeA &(((RE_const (sortList) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode") ((@mksortedLinkNode A) (a) (t)) )
|--
  (storeA &(((RE_const (sortList) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode") a )
  **  ((&(((RE_const (sortList) (FET_struct "SortLinkList"))) ->ₛ "responseTime")) # UInt64  |-> t)
).

Definition SET_SORTLIST_VALUE_which_implies_wit_1_split_goal_spatial :=
forall (A: Type) (a: A) (t: Z) (storeA: (Z -> (A -> Assertion))) (sortList: Z) ,
  ((@storesortedLinkNode A) storeA &(((RE_const (sortList) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode") ((@mksortedLinkNode A) (a) (t)) )
|--
  (storeA &(((RE_const (sortList) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode") a )
  **  ((&(((RE_const (sortList) (FET_struct "SortLinkList"))) ->ₛ "responseTime")) # UInt64  |-> t)
.

Module Type VC_Correct.

Include los_sortlink_Strategy_Correct.

Axiom proof_of_GET_SORTLIST_VALUE_return_wit_1 : GET_SORTLIST_VALUE_return_wit_1.
Axiom proof_of_GET_SORTLIST_VALUE_partial_solve_wit_1 : GET_SORTLIST_VALUE_partial_solve_wit_1.
Axiom proof_of_GET_SORTLIST_VALUE_which_implies_wit_1 : GET_SORTLIST_VALUE_which_implies_wit_1.
Axiom proof_of_SET_SORTLIST_VALUE_return_wit_1 : SET_SORTLIST_VALUE_return_wit_1.
Axiom proof_of_SET_SORTLIST_VALUE_partial_solve_wit_1 : SET_SORTLIST_VALUE_partial_solve_wit_1.
Axiom proof_of_SET_SORTLIST_VALUE_which_implies_wit_1 : SET_SORTLIST_VALUE_which_implies_wit_1.

End VC_Correct.
