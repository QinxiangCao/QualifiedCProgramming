From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.Applications_human.LiteOS Require Import LOS_ListEmpty_c_program.
From SimpleC.EE.Applications_human Require Import los_sortlink_strategy_goal.
From SimpleC.EE.Applications_human Require Import los_sortlink_strategy_proof.
From SimpleC.EE.Applications_human.LiteOS Require Import LOS_ListEmpty_c_program_spec.
Import LOS_ListEmpty_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.glob_vars_and_defs.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.Los_Verify_State_def.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.sortlink.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.dll.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.tick_backup.
Local Open Scope sac_scope.

(*----- Function LOS_ListEmpty -----*)

Definition LOS_ListEmpty_return_wit_1 :=
(
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (l: (@list (@DL_Node A))) (node: Z) (h: Z) (pt: Z)  (PreH1 : (h <> node)),
  ((&(((RE_const (node) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstPrev")) # Ptr  |-> pt)
  **  ((&(((RE_const (node) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstNext")) # Ptr  |-> h)
  **  ((@dllseg A) storeA h node node pt l )
|--
  “ (l <> (@nil (@DL_Node A))) ”
  &&  “ (0 = 0) ”
  &&  ((@store_dll A) storeA node l )
) \/
(
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (l: (@list (@DL_Node A))) (node: Z) (h: Z) (pt: Z)  (PreH1 : (h <> node)),
  ((&(((RE_const (node) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstPrev")) # Ptr  |-> pt)
  **  ((&(((RE_const (node) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstNext")) # Ptr  |-> h)
  **  ((@dllseg A) storeA h node node pt l )
|--
  “ (l <> (@nil (@DL_Node A))) ”
  &&  ((@store_dll A) storeA node l )
).

Definition LOS_ListEmpty_return_wit_1_split_goal_1 :=
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (l: (@list (@DL_Node A))) (node: Z) (h: Z) (pt: Z)  (PreH1 : (h <> node)),
  ((&(((RE_const (node) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstPrev")) # Ptr  |-> pt)
  **  ((&(((RE_const (node) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstNext")) # Ptr  |-> h)
  **  ((@dllseg A) storeA h node node pt l )
|--
  “ (l <> (@nil (@DL_Node A))) ”
.

Definition LOS_ListEmpty_return_wit_1_split_goal_spatial :=
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (l: (@list (@DL_Node A))) (node: Z) (h: Z) (pt: Z)  (PreH1 : (h <> node)),
  ((&(((RE_const (node) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstPrev")) # Ptr  |-> pt)
  **  ((&(((RE_const (node) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstNext")) # Ptr  |-> h)
  **  ((@dllseg A) storeA h node node pt l )
|--
  ((@store_dll A) storeA node l )
.

Definition LOS_ListEmpty_return_wit_2 :=
(
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (l: (@list (@DL_Node A))) (node: Z) (h: Z) (pt: Z)  (PreH1 : (h = node)),
  ((&(((RE_const (node) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstPrev")) # Ptr  |-> pt)
  **  ((&(((RE_const (node) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstNext")) # Ptr  |-> h)
  **  ((@dllseg A) storeA h node node pt l )
|--
  “ (l = (@nil (@DL_Node A))) ”
  &&  “ (1 = 1) ”
  &&  ((@store_dll A) storeA node l )
) \/
(
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (l: (@list (@DL_Node A))) (node: Z) (h: Z) (pt: Z)  (PreH1 : (h = node)),
  ((&(((RE_const (node) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstPrev")) # Ptr  |-> pt)
  **  ((&(((RE_const (node) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstNext")) # Ptr  |-> h)
  **  ((@dllseg A) storeA h node node pt l )
|--
  “ (l = (@nil (@DL_Node A))) ”
  &&  ((@store_dll A) storeA node l )
).

Definition LOS_ListEmpty_return_wit_2_split_goal_1 :=
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (l: (@list (@DL_Node A))) (node: Z) (h: Z) (pt: Z)  (PreH1 : (h = node)),
  ((&(((RE_const (node) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstPrev")) # Ptr  |-> pt)
  **  ((&(((RE_const (node) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstNext")) # Ptr  |-> h)
  **  ((@dllseg A) storeA h node node pt l )
|--
  “ (l = (@nil (@DL_Node A))) ”
.

Definition LOS_ListEmpty_return_wit_2_split_goal_spatial :=
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (l: (@list (@DL_Node A))) (node: Z) (h: Z) (pt: Z)  (PreH1 : (h = node)),
  ((&(((RE_const (node) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstPrev")) # Ptr  |-> pt)
  **  ((&(((RE_const (node) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstNext")) # Ptr  |-> h)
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
  ((&(((RE_const (node) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstPrev")) # Ptr  |-> pt)
  **  ((&(((RE_const (node) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstNext")) # Ptr  |-> h)
  **  ((@dllseg A) storeA h node node pt l )
) \/
(
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (l: (@list (@DL_Node A))) (node: Z) ,
  ((@store_dll A) storeA node l )
|--
  EX (h: Z)  (pt: Z) ,
  ((&(((RE_const (node) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstPrev")) # Ptr  |-> pt)
  **  ((&(((RE_const (node) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstNext")) # Ptr  |-> h)
  **  ((@dllseg A) storeA h node node pt l )
).

Module Type VC_Correct.

Include los_sortlink_Strategy_Correct.

Axiom proof_of_LOS_ListEmpty_return_wit_1 : LOS_ListEmpty_return_wit_1.
Axiom proof_of_LOS_ListEmpty_return_wit_2 : LOS_ListEmpty_return_wit_2.
Axiom proof_of_LOS_ListEmpty_partial_solve_wit_1 : LOS_ListEmpty_partial_solve_wit_1.
Axiom proof_of_LOS_ListEmpty_which_implies_wit_1 : LOS_ListEmpty_which_implies_wit_1.

End VC_Correct.
