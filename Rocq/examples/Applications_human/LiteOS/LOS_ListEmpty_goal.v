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
Module LOS_ListEmpty.
Definition default : naive_C_Rules.Spec ([ * struct "LOS_DL_LIST"], i32)%ctype :=
  fun F =>
ALL A : Type,
ALL (storeA: (Z -> (A -> Assertion))),
ALL (l: (@list (@DL_Node A))),
HoareFun ([ * struct "LOS_DL_LIST"], i32)%ctype
  (fun node =>
  (((@store_dll A) storeA node l )))
  (fun node retval =>
(orp
  (“ (l <> (@nil (@DL_Node A))) ”
  &&  “ (retval = 0) ”
  &&  ((@store_dll A) storeA node l ))
  (“ (l = (@nil (@DL_Node A))) ”
  &&  “ (retval = 1) ”
  &&  ((@store_dll A) storeA node l ))))
  F.
End LOS_ListEmpty.
End Specs.

Module FnPtrSpec.
Module LOS_ListEmpty.
Definition default : Assertion :=
  func_ptr_spec ( &( "LOS_ListEmpty" ) ) Specs.LOS_ListEmpty.default.
End LOS_ListEmpty.
End FnPtrSpec.

(*----- Function LOS_ListEmpty -----*)

Definition LOS_ListEmpty_return_wit_1 :=
(
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (l: (@list (@DL_Node A))) (node: Z) (h: Z) (pt: Z)  (PreH1 : (h <> node)),
  ((&((node)  # "LOS_DL_LIST" ->ₛ "pstPrev")) # Ptr  |-> pt)
  **  ((&((node)  # "LOS_DL_LIST" ->ₛ "pstNext")) # Ptr  |-> h)
  **  ((@dllseg A) storeA h node node pt l )
|--
  “ (l <> (@nil (@DL_Node A))) ”
  &&  “ (0 = 0) ”
  &&  ((@store_dll A) storeA node l )
) \/
(
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (l: (@list (@DL_Node A))) (node: Z) (h: Z) (pt: Z)  (PreH1 : (h <> node)),
  ((&((node)  # "LOS_DL_LIST" ->ₛ "pstPrev")) # Ptr  |-> pt)
  **  ((&((node)  # "LOS_DL_LIST" ->ₛ "pstNext")) # Ptr  |-> h)
  **  ((@dllseg A) storeA h node node pt l )
|--
  “ (l <> (@nil (@DL_Node A))) ”
  &&  ((@store_dll A) storeA node l )
).

Definition LOS_ListEmpty_return_wit_1_split_goal_1 :=
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (l: (@list (@DL_Node A))) (node: Z) (h: Z) (pt: Z)  (PreH1 : (h <> node)),
  ((&((node)  # "LOS_DL_LIST" ->ₛ "pstPrev")) # Ptr  |-> pt)
  **  ((&((node)  # "LOS_DL_LIST" ->ₛ "pstNext")) # Ptr  |-> h)
  **  ((@dllseg A) storeA h node node pt l )
|--
  “ (l <> (@nil (@DL_Node A))) ”
.

Definition LOS_ListEmpty_return_wit_1_split_goal_spatial :=
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (l: (@list (@DL_Node A))) (node: Z) (h: Z) (pt: Z)  (PreH1 : (h <> node)),
  ((&((node)  # "LOS_DL_LIST" ->ₛ "pstPrev")) # Ptr  |-> pt)
  **  ((&((node)  # "LOS_DL_LIST" ->ₛ "pstNext")) # Ptr  |-> h)
  **  ((@dllseg A) storeA h node node pt l )
|--
  ((@store_dll A) storeA node l )
.

Definition LOS_ListEmpty_return_wit_2 :=
(
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (l: (@list (@DL_Node A))) (node: Z) (h: Z) (pt: Z)  (PreH1 : (h = node)),
  ((&((node)  # "LOS_DL_LIST" ->ₛ "pstPrev")) # Ptr  |-> pt)
  **  ((&((node)  # "LOS_DL_LIST" ->ₛ "pstNext")) # Ptr  |-> h)
  **  ((@dllseg A) storeA h node node pt l )
|--
  “ (l = (@nil (@DL_Node A))) ”
  &&  “ (1 = 1) ”
  &&  ((@store_dll A) storeA node l )
) \/
(
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (l: (@list (@DL_Node A))) (node: Z) (h: Z) (pt: Z)  (PreH1 : (h = node)),
  ((&((node)  # "LOS_DL_LIST" ->ₛ "pstPrev")) # Ptr  |-> pt)
  **  ((&((node)  # "LOS_DL_LIST" ->ₛ "pstNext")) # Ptr  |-> h)
  **  ((@dllseg A) storeA h node node pt l )
|--
  “ (l = (@nil (@DL_Node A))) ”
  &&  ((@store_dll A) storeA node l )
).

Definition LOS_ListEmpty_return_wit_2_split_goal_1 :=
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (l: (@list (@DL_Node A))) (node: Z) (h: Z) (pt: Z)  (PreH1 : (h = node)),
  ((&((node)  # "LOS_DL_LIST" ->ₛ "pstPrev")) # Ptr  |-> pt)
  **  ((&((node)  # "LOS_DL_LIST" ->ₛ "pstNext")) # Ptr  |-> h)
  **  ((@dllseg A) storeA h node node pt l )
|--
  “ (l = (@nil (@DL_Node A))) ”
.

Definition LOS_ListEmpty_return_wit_2_split_goal_spatial :=
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (l: (@list (@DL_Node A))) (node: Z) (h: Z) (pt: Z)  (PreH1 : (h = node)),
  ((&((node)  # "LOS_DL_LIST" ->ₛ "pstPrev")) # Ptr  |-> pt)
  **  ((&((node)  # "LOS_DL_LIST" ->ₛ "pstNext")) # Ptr  |-> h)
  **  ((@dllseg A) storeA h node node pt l )
|--
  ((@store_dll A) storeA node l )
.

Definition LOS_ListEmpty_partial_solve_wit_1 :=
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (l: (@list (@DL_Node A))) (node: Z) ,
  ((@store_dll A) storeA node l )
|--
  ((@store_dll A) storeA node l )
.

Definition LOS_ListEmpty_which_implies_wit_1 :=
(
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (l: (@list (@DL_Node A))) (node: Z) ,
  ((@store_dll A) storeA node l )
|--
  EX (h: Z)  (pt: Z) ,
  ((&((node)  # "LOS_DL_LIST" ->ₛ "pstPrev")) # Ptr  |-> pt)
  **  ((&((node)  # "LOS_DL_LIST" ->ₛ "pstNext")) # Ptr  |-> h)
  **  ((@dllseg A) storeA h node node pt l )
) \/
(
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (l: (@list (@DL_Node A))) (node: Z) ,
  ((@store_dll A) storeA node l )
|--
  EX (h: Z)  (pt: Z) ,
  ((&((node)  # "LOS_DL_LIST" ->ₛ "pstPrev")) # Ptr  |-> pt)
  **  ((&((node)  # "LOS_DL_LIST" ->ₛ "pstNext")) # Ptr  |-> h)
  **  ((@dllseg A) storeA h node node pt l )
).

Module Type VC_Correct.

Include los_sortlink_Strategy_Correct.

Axiom proof_of_LOS_ListEmpty_return_wit_1 : LOS_ListEmpty_return_wit_1.
Axiom proof_of_LOS_ListEmpty_return_wit_2 : LOS_ListEmpty_return_wit_2.
Axiom proof_of_LOS_ListEmpty_partial_solve_wit_1 : LOS_ListEmpty_partial_solve_wit_1.
Axiom proof_of_LOS_ListEmpty_which_implies_wit_1 : LOS_ListEmpty_which_implies_wit_1.

End VC_Correct.
