From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.Applications_human.LiteOS Require Import OsSortLinkInit_c_program.
From SimpleC.EE.Applications_human Require Import los_sortlink_strategy_goal.
From SimpleC.EE.Applications_human Require Import los_sortlink_strategy_proof.
From SimpleC.EE.Applications_human.LiteOS Require Import OsSortLinkInit_c_program_spec.
Import OsSortLinkInit_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.glob_vars_and_defs.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.Los_Verify_State_def.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.sortlink.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.dll.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.tick_backup.
Local Open Scope sac_scope.

(*----- Function LOS_ListInit -----*)

Definition LOS_ListInit_return_wit_1 :=
(
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (list_2: Z) ,
  ((&(((RE_const (list_2) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstPrev")) # Ptr  |-> list_2)
  **  ((&(((RE_const (list_2) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstNext")) # Ptr  |-> list_2)
|--
  ((@store_dll A) storeA list_2 (@nil (@DL_Node A)) )
) \/
(
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (list_2: Z) ,
  ((&(((RE_const (list_2) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstPrev")) # Ptr  |-> list_2)
  **  ((&(((RE_const (list_2) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstNext")) # Ptr  |-> list_2)
|--
  ((@store_dll A) storeA list_2 (@nil (@DL_Node A)) )
).

Definition LOS_ListInit_return_wit_1_split_goal_spatial :=
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (list_2: Z) ,
  ((&(((RE_const (list_2) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstPrev")) # Ptr  |-> list_2)
  **  ((&(((RE_const (list_2) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstNext")) # Ptr  |-> list_2)
|--
  ((@store_dll A) storeA list_2 (@nil (@DL_Node A)) )
.

(*----- Function OsSortLinkInit -----*)

Definition OsSortLinkInit_safety_wit_1 :=
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (sortLinkHead: Z) ,
  ((@store_dll A) storeA &(((RE_const (sortLinkHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink") (@nil (@DL_Node A)) )
  **  ((( &( "sortLinkHead" ) )) # Ptr  |-> sortLinkHead)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition OsSortLinkInit_return_wit_1 :=
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (sortLinkHead: Z) ,
  ((@store_dll A) storeA &(((RE_const (sortLinkHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink") (@nil (@DL_Node A)) )
|--
  “ (0 = 0) ”
  &&  ((@store_dll A) storeA &(((RE_const (sortLinkHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink") (@nil (@DL_Node A)) )
.

Definition OsSortLinkInit_partial_solve_wit_1 :=
forall (sortLinkHead: Z) ,
  ((&(((RE_const (sortLinkHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink" .ₛ "pstPrev")) # Ptr  |->_)
  **  ((&(((RE_const (sortLinkHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink" .ₛ "pstNext")) # Ptr  |->_)
|--
  ((&(((RE_const (sortLinkHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink" .ₛ "pstPrev")) # Ptr  |->_)
  **  ((&(((RE_const (sortLinkHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink" .ₛ "pstNext")) # Ptr  |->_)
.

Module Type VC_Correct.

Include los_sortlink_Strategy_Correct.

Axiom proof_of_LOS_ListInit_return_wit_1 : LOS_ListInit_return_wit_1.
Axiom proof_of_OsSortLinkInit_safety_wit_1 : OsSortLinkInit_safety_wit_1.
Axiom proof_of_OsSortLinkInit_return_wit_1 : OsSortLinkInit_return_wit_1.
Axiom proof_of_OsSortLinkInit_partial_solve_wit_1 : OsSortLinkInit_partial_solve_wit_1.

End VC_Correct.
