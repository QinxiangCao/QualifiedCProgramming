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
Module OsSortLinkInit.
Definition default : naive_C_Rules.Spec ([ * struct "SortLinkAttribute"], u32)%ctype :=
  fun F =>
ALL A : Type,
ALL (storeA: (Z -> (A -> Assertion))),
HoareFun ([ * struct "SortLinkAttribute"], u32)%ctype
  (fun sortLinkHead =>
  (((&((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink" .ₛ "pstPrev")) # Ptr  |->_)
  **  ((&((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink" .ₛ "pstNext")) # Ptr  |->_)))
  (fun sortLinkHead retval =>
  (“ (retval = 0) ”
  &&  ((@store_dll A) storeA &((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink") (@nil (@DL_Node A)) )))
  F.
End OsSortLinkInit.
Module LOS_ListInit.
Definition default : naive_C_Rules.Spec ([ * struct "LOS_DL_LIST"], void)%ctype :=
  fun F =>
ALL A : Type,
ALL (storeA: (Z -> (A -> Assertion))),
HoareFun ([ * struct "LOS_DL_LIST"], void)%ctype
  (fun list_2 =>
  (((&((list_2)  # "LOS_DL_LIST" ->ₛ "pstPrev")) # Ptr  |->_)
  **  ((&((list_2)  # "LOS_DL_LIST" ->ₛ "pstNext")) # Ptr  |->_)))
  (fun list_2 (_ : unit) =>
  (((@store_dll A) storeA list_2 (@nil (@DL_Node A)) )))
  F.
End LOS_ListInit.
End Specs.

Module FnPtrSpec.
Module OsSortLinkInit.
Definition default : Assertion :=
  func_ptr_spec ( &( "OsSortLinkInit" ) ) Specs.OsSortLinkInit.default.
End OsSortLinkInit.
Module LOS_ListInit.
Definition default : Assertion :=
  func_ptr_spec ( &( "LOS_ListInit" ) ) Specs.LOS_ListInit.default.
End LOS_ListInit.
End FnPtrSpec.

(*----- Function LOS_ListInit -----*)

Definition LOS_ListInit_return_wit_1 :=
(
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (list_2: Z) ,
  ((&((list_2)  # "LOS_DL_LIST" ->ₛ "pstPrev")) # Ptr  |-> list_2)
  **  ((&((list_2)  # "LOS_DL_LIST" ->ₛ "pstNext")) # Ptr  |-> list_2)
|--
  ((@store_dll A) storeA list_2 (@nil (@DL_Node A)) )
) \/
(
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (list_2: Z) ,
  ((&((list_2)  # "LOS_DL_LIST" ->ₛ "pstPrev")) # Ptr  |-> list_2)
  **  ((&((list_2)  # "LOS_DL_LIST" ->ₛ "pstNext")) # Ptr  |-> list_2)
|--
  ((@store_dll A) storeA list_2 (@nil (@DL_Node A)) )
).

Definition LOS_ListInit_return_wit_1_split_goal_spatial :=
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (list_2: Z) ,
  ((&((list_2)  # "LOS_DL_LIST" ->ₛ "pstPrev")) # Ptr  |-> list_2)
  **  ((&((list_2)  # "LOS_DL_LIST" ->ₛ "pstNext")) # Ptr  |-> list_2)
|--
  ((@store_dll A) storeA list_2 (@nil (@DL_Node A)) )
.

(*----- Function OsSortLinkInit -----*)

Definition OsSortLinkInit_safety_wit_1 :=
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (sortLinkHead: Z) ,
  ((@store_dll A) storeA &((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink") (@nil (@DL_Node A)) )
  **  ((( &( "sortLinkHead" ) )) # Ptr  |-> sortLinkHead)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition OsSortLinkInit_return_wit_1 :=
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (sortLinkHead: Z) ,
  ((@store_dll A) storeA &((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink") (@nil (@DL_Node A)) )
|--
  “ (0 = 0) ”
  &&  ((@store_dll A) storeA &((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink") (@nil (@DL_Node A)) )
.

Definition OsSortLinkInit_partial_solve_wit_1 :=
forall (sortLinkHead: Z) ,
  ((&((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink" .ₛ "pstPrev")) # Ptr  |->_)
  **  ((&((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink" .ₛ "pstNext")) # Ptr  |->_)
|--
  ((&((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink" .ₛ "pstPrev")) # Ptr  |->_)
  **  ((&((sortLinkHead)  # "SortLinkAttribute" ->ₛ "sortLink" .ₛ "pstNext")) # Ptr  |->_)
.

Module Type VC_Correct.

Include los_sortlink_Strategy_Correct.

Axiom proof_of_LOS_ListInit_return_wit_1 : LOS_ListInit_return_wit_1.
Axiom proof_of_OsSortLinkInit_safety_wit_1 : OsSortLinkInit_safety_wit_1.
Axiom proof_of_OsSortLinkInit_return_wit_1 : OsSortLinkInit_return_wit_1.
Axiom proof_of_OsSortLinkInit_partial_solve_wit_1 : OsSortLinkInit_partial_solve_wit_1.

End VC_Correct.
