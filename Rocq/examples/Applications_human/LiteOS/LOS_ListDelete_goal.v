From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.Applications_human.LiteOS Require Import LOS_ListDelete_c_program.
From SimpleC.EE.Applications_human Require Import los_sortlink_strategy_goal.
From SimpleC.EE.Applications_human Require Import los_sortlink_strategy_proof.
From SimpleC.EE.Applications_human.LiteOS Require Import LOS_ListDelete_c_program_spec.
Import LOS_ListDelete_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.glob_vars_and_defs.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.Los_Verify_State_def.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.glob_vars_and_defs.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.Los_Verify_State_def.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.sortlink.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.dll.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.tick_backup.
Local Open Scope sac_scope.

(*----- Function LOS_ListDelete -----*)

Definition LOS_ListDelete_safety_wit_1 :=
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (a: A) (prev: Z) (next: Z) (node: Z) ,
  ((&(((RE_const (prev) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstNext")) # Ptr  |-> next)
  **  ((@dllseg_shift A) storeA node node (@nil (@DL_Node A)) )
  **  ((&(((RE_const (node) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstPrev")) # Ptr  |-> prev)
  **  (storeA node a )
  **  ((( &( "node" ) )) # Ptr  |-> node)
  **  ((&(((RE_const (node) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstNext")) # Ptr  |-> next)
  **  ((&(((RE_const (next) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstPrev")) # Ptr  |-> prev)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition LOS_ListDelete_safety_wit_2 :=
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (a: A) (prev: Z) (next: Z) (node: Z) ,
  ((&(((RE_const (prev) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstNext")) # Ptr  |-> next)
  **  ((@dllseg_shift A) storeA node node (@nil (@DL_Node A)) )
  **  ((&(((RE_const (node) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstPrev")) # Ptr  |-> prev)
  **  (storeA node a )
  **  ((( &( "node" ) )) # Ptr  |-> node)
  **  ((&(((RE_const (node) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstNext")) # Ptr  |-> 0)
  **  ((&(((RE_const (next) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstPrev")) # Ptr  |-> prev)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition LOS_ListDelete_return_wit_1 :=
(
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (a: A) (prev: Z) (next: Z) (node: Z) ,
  ((&(((RE_const (prev) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstNext")) # Ptr  |-> next)
  **  ((@dllseg_shift A) storeA node node (@nil (@DL_Node A)) )
  **  ((&(((RE_const (node) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstPrev")) # Ptr  |-> 0)
  **  (storeA node a )
  **  ((&(((RE_const (node) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstNext")) # Ptr  |-> 0)
  **  ((&(((RE_const (next) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstPrev")) # Ptr  |-> prev)
|--
  ((&(((RE_const (node) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstNext")) # Ptr  |->_)
  **  ((&(((RE_const (node) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstPrev")) # Ptr  |->_)
  **  (storeA node a )
  **  ((&(((RE_const (prev) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstNext")) # Ptr  |-> next)
  **  ((&(((RE_const (next) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstPrev")) # Ptr  |-> prev)
) \/
(
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (a: A) (node: Z) ,
  ((@dllseg_shift A) storeA node node (@nil (@DL_Node A)) )
|--
  TT && emp 
).

Definition LOS_ListDelete_return_wit_1_split_goal_spatial :=
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (a: A) (node: Z) ,
  ((@dllseg_shift A) storeA node node (@nil (@DL_Node A)) )
|--
  TT && emp 
.

Definition LOS_ListDelete_partial_solve_wit_1 :=
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (a: A) (prev: Z) (next: Z) (node: Z) ,
  ((&(((RE_const (node) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstNext")) # Ptr  |-> next)
  **  ((&(((RE_const (next) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstPrev")) # Ptr  |-> node)
  **  ((@dllseg_shift A) storeA prev node ((@cons (@DL_Node A)) (((@Build_DL_Node A) (a) (node))) ((@nil (@DL_Node A)))) )
|--
  ((&(((RE_const (node) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstPrev")) # Ptr  |-> prev)
  **  ((@dllseg_shift A) storeA node node (@nil (@DL_Node A)) )
  **  ((&(((RE_const (prev) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstNext")) # Ptr  |-> node)
  **  (storeA node a )
  **  ((&(((RE_const (node) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstNext")) # Ptr  |-> next)
  **  ((&(((RE_const (next) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstPrev")) # Ptr  |-> node)
.

Definition LOS_ListDelete_partial_solve_wit_2 :=
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (a: A) (prev: Z) (next: Z) (node: Z) ,
  ((@dllseg_shift A) storeA prev node ((@cons (@DL_Node A)) (((@Build_DL_Node A) (a) (node))) ((@nil (@DL_Node A)))) )
  **  ((&(((RE_const (node) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstNext")) # Ptr  |-> next)
  **  ((&(((RE_const (next) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstPrev")) # Ptr  |-> prev)
|--
  ((&(((RE_const (node) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstPrev")) # Ptr  |-> prev)
  **  ((@dllseg_shift A) storeA node node (@nil (@DL_Node A)) )
  **  ((&(((RE_const (prev) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstNext")) # Ptr  |-> node)
  **  (storeA node a )
  **  ((&(((RE_const (node) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstNext")) # Ptr  |-> next)
  **  ((&(((RE_const (next) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstPrev")) # Ptr  |-> prev)
.

Definition LOS_ListDelete_partial_solve_wit_3 :=
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (a: A) (prev: Z) (next: Z) (node: Z) ,
  ((@dllseg_shift A) storeA prev node ((@cons (@DL_Node A)) (((@Build_DL_Node A) (a) (node))) ((@nil (@DL_Node A)))) )
  **  ((&(((RE_const (node) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstNext")) # Ptr  |-> next)
  **  ((&(((RE_const (next) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstPrev")) # Ptr  |-> prev)
|--
  ((&(((RE_const (prev) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstNext")) # Ptr  |->_)
  **  ((@dllseg_shift A) storeA node node (@nil (@DL_Node A)) )
  **  ((&(((RE_const (node) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstPrev")) # Ptr  |-> prev)
  **  (storeA node a )
  **  ((&(((RE_const (node) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstNext")) # Ptr  |-> next)
  **  ((&(((RE_const (next) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstPrev")) # Ptr  |-> prev)
.

Definition LOS_ListDelete_low_level_spec_entail_mid_level_spec :=
forall (A: Type) (storeA1: (Z -> (A -> Assertion))) (p: Z) (a: A) (l1: (@list (@DL_Node A))) (l2: (@list (@DL_Node A))) (node: Z) ,
  (((@store_dll A) storeA1 p ((@app (@DL_Node A)) (l1) (((@cons (@DL_Node A)) (((@Build_DL_Node A) (a) (node))) (l2)))) ))
|--
EX (A_2: Type) (storeA: (Z -> (A_2 -> Assertion))) (a_2: A_2) (prev: Z) (next: Z) ,
  (((&(((RE_const (node) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstNext")) # Ptr  |-> next)
  **  ((&(((RE_const (next) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstPrev")) # Ptr  |-> node)
  **  ((@dllseg_shift A_2) storeA prev node ((@cons (@DL_Node A_2)) (((@Build_DL_Node A_2) (a_2) (node))) ((@nil (@DL_Node A_2)))) ))
  **
  (  (((&(((RE_const (node) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstNext")) # Ptr  |->_)
  **  ((&(((RE_const (node) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstPrev")) # Ptr  |->_)
  **  (storeA node a_2 )
  **  ((&(((RE_const (prev) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstNext")) # Ptr  |-> next)
  **  ((&(((RE_const (next) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstPrev")) # Ptr  |-> prev))
  -*
  (((@store_dll A) storeA1 p ((@app (@DL_Node A)) (l1) (l2)) )
  **  ((&(((RE_const (node) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstNext")) # Ptr  |->_)
  **  ((&(((RE_const (node) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstPrev")) # Ptr  |->_)
  **  (storeA1 node a )))
.

Module Type VC_Correct.

Include los_sortlink_Strategy_Correct.

Axiom proof_of_LOS_ListDelete_safety_wit_1 : LOS_ListDelete_safety_wit_1.
Axiom proof_of_LOS_ListDelete_safety_wit_2 : LOS_ListDelete_safety_wit_2.
Axiom proof_of_LOS_ListDelete_return_wit_1 : LOS_ListDelete_return_wit_1.
Axiom proof_of_LOS_ListDelete_partial_solve_wit_1 : LOS_ListDelete_partial_solve_wit_1.
Axiom proof_of_LOS_ListDelete_partial_solve_wit_2 : LOS_ListDelete_partial_solve_wit_2.
Axiom proof_of_LOS_ListDelete_partial_solve_wit_3 : LOS_ListDelete_partial_solve_wit_3.
Axiom proof_of_LOS_ListDelete_low_level_spec_entail_mid_level_spec : LOS_ListDelete_low_level_spec_entail_mid_level_spec.

End VC_Correct.
