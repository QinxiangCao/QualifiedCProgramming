From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.Applications_human.LiteOS Require Import List_Add_c_program.
From SimpleC.EE.Applications_human Require Import los_sortlink_strategy_goal.
From SimpleC.EE.Applications_human Require Import los_sortlink_strategy_proof.
From SimpleC.EE.Applications_human.LiteOS Require Import List_Add_c_program_spec.
Import List_Add_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.glob_vars_and_defs.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.Los_Verify_State_def.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.sortlink.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.dll.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.tick_backup.
Local Open Scope sac_scope.

(*----- Function LOS_ListAdd -----*)

Definition LOS_ListAdd_return_wit_1 :=
(
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (a: A) (list_pstNext: Z) (list_2: Z) (node: Z) ,
  ((&(((RE_const (node) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstPrev")) # Ptr  |-> list_2)
  **  ((&(((RE_const (node) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstNext")) # Ptr  |-> list_pstNext)
  **  (storeA node a )
  **  ((&(((RE_const (list_2) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstNext")) # Ptr  |-> node)
  **  ((&(((RE_const (list_pstNext) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstPrev")) # Ptr  |-> node)
|--
  ((&(((RE_const (list_pstNext) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstPrev")) # Ptr  |-> node)
  **  ((&(((RE_const (node) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstNext")) # Ptr  |-> list_pstNext)
  **  ((@dllseg_shift A) storeA list_2 node ((@cons (@DL_Node A)) (((@Build_DL_Node A) (a) (node))) ((@nil (@DL_Node A)))) )
) \/
(
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (a: A) (list_2: Z) (node: Z) ,
  ((&(((RE_const (node) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstPrev")) # Ptr  |-> list_2)
  **  (storeA node a )
  **  ((&(((RE_const (list_2) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstNext")) # Ptr  |-> node)
|--
  ((@dllseg_shift A) storeA list_2 node ((@cons (@DL_Node A)) (((@Build_DL_Node A) (a) (node))) ((@nil (@DL_Node A)))) )
).

Definition LOS_ListAdd_return_wit_1_split_goal_spatial :=
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (a: A) (list_2: Z) (node: Z) ,
  ((&(((RE_const (node) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstPrev")) # Ptr  |-> list_2)
  **  (storeA node a )
  **  ((&(((RE_const (list_2) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstNext")) # Ptr  |-> node)
|--
  ((@dllseg_shift A) storeA list_2 node ((@cons (@DL_Node A)) (((@Build_DL_Node A) (a) (node))) ((@nil (@DL_Node A)))) )
.

(*----- Function LOS_ListTailInsert -----*)

Definition LOS_ListTailInsert_return_wit_1 :=
(
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (l: (@list (@DL_Node A))) (a: A) (list_2: Z) (node: Z) (list_pstPrev: Z) ,
  ((&(((RE_const (list_2) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstPrev")) # Ptr  |-> node)
  **  ((&(((RE_const (node) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstNext")) # Ptr  |-> list_2)
  **  ((@dllseg_shift A) storeA list_pstPrev node ((@cons (@DL_Node A)) (((@Build_DL_Node A) (a) (node))) ((@nil (@DL_Node A)))) )
  **  ((@dllseg_shift A) storeA list_2 list_pstPrev l )
|--
  ((@store_dll A) storeA list_2 ((@app (@DL_Node A)) (l) (((@cons (@DL_Node A)) (((@Build_DL_Node A) (a) (node))) ((@nil (@DL_Node A)))))) )
) \/
(
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (l: (@list (@DL_Node A))) (a: A) (list_2: Z) (node: Z) (list_pstPrev: Z) ,
  ((@dllseg_shift A) storeA node node (@nil (@DL_Node A)) )
  **  ((&(((RE_const (list_pstPrev) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstNext")) # Ptr  |-> node)
  **  ((&(((RE_const (node) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstPrev")) # Ptr  |-> list_pstPrev)
  **  (storeA node a )
  **  ((&(((RE_const (list_2) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstPrev")) # Ptr  |-> node)
  **  ((&(((RE_const (node) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstNext")) # Ptr  |-> list_2)
  **  ((@dllseg_shift A) storeA list_2 list_pstPrev l )
|--
  ((@store_dll A) storeA list_2 ((@app (@DL_Node A)) (l) (((@cons (@DL_Node A)) (((@Build_DL_Node A) (a) (node))) ((@nil (@DL_Node A)))))) )
).

Definition LOS_ListTailInsert_return_wit_1_split_goal_spatial :=
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (l: (@list (@DL_Node A))) (a: A) (list_2: Z) (node: Z) (list_pstPrev: Z) ,
  ((@dllseg_shift A) storeA node node (@nil (@DL_Node A)) )
  **  ((&(((RE_const (list_pstPrev) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstNext")) # Ptr  |-> node)
  **  ((&(((RE_const (node) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstPrev")) # Ptr  |-> list_pstPrev)
  **  (storeA node a )
  **  ((&(((RE_const (list_2) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstPrev")) # Ptr  |-> node)
  **  ((&(((RE_const (node) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstNext")) # Ptr  |-> list_2)
  **  ((@dllseg_shift A) storeA list_2 list_pstPrev l )
|--
  ((@store_dll A) storeA list_2 ((@app (@DL_Node A)) (l) (((@cons (@DL_Node A)) (((@Build_DL_Node A) (a) (node))) ((@nil (@DL_Node A)))))) )
.

Definition LOS_ListTailInsert_partial_solve_wit_1 :=
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (l: (@list (@DL_Node A))) (a: A) (list_2: Z) (node: Z) (pu: Z) (un: Z) ,
  ((&(((RE_const (node) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstPrev")) # Ptr  |-> pu)
  **  ((&(((RE_const (node) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstNext")) # Ptr  |-> un)
  **  (storeA node a )
  **  ((@store_dll A) storeA list_2 l )
|--
  ((@store_dll A) storeA list_2 l )
  **  ((&(((RE_const (node) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstPrev")) # Ptr  |-> pu)
  **  ((&(((RE_const (node) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstNext")) # Ptr  |-> un)
  **  (storeA node a )
.

Definition LOS_ListTailInsert_partial_solve_wit_2 :=
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (l: (@list (@DL_Node A))) (a: A) (list_2: Z) (node: Z) (pu: Z) (un: Z) (list_pstPrev: Z) ,
  ((&(((RE_const (list_pstPrev) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstNext")) # Ptr  |-> list_2)
  **  ((&(((RE_const (list_2) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstPrev")) # Ptr  |-> list_pstPrev)
  **  ((@dllseg_shift A) storeA list_2 list_pstPrev l )
  **  ((&(((RE_const (node) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstPrev")) # Ptr  |-> pu)
  **  ((&(((RE_const (node) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstNext")) # Ptr  |-> un)
  **  (storeA node a )
|--
  ((&(((RE_const (node) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstPrev")) # Ptr  |-> pu)
  **  ((&(((RE_const (node) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstNext")) # Ptr  |-> un)
  **  (storeA node a )
  **  ((&(((RE_const (list_pstPrev) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstNext")) # Ptr  |-> list_2)
  **  ((&(((RE_const (list_2) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstPrev")) # Ptr  |-> list_pstPrev)
  **  ((@dllseg_shift A) storeA list_2 list_pstPrev l )
.

Definition LOS_ListTailInsert_which_implies_wit_1 :=
(
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (l: (@list (@DL_Node A))) (a: A) (list_2: Z) ,
  ((@store_dll A) storeA list_2 l )
|--
  EX (list_pstPrev: Z) ,
  ((&(((RE_const (list_pstPrev) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstNext")) # Ptr  |-> list_2)
  **  ((&(((RE_const (list_2) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstPrev")) # Ptr  |-> list_pstPrev)
  **  ((@dllseg_shift A) storeA list_2 list_pstPrev l )
) \/
(
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (l: (@list (@DL_Node A))) (a: A) (list_2: Z) ,
  ((@store_dll A) storeA list_2 l )
|--
  EX (list_pstPrev: Z) ,
  ((&(((RE_const (list_pstPrev) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstNext")) # Ptr  |-> list_2)
  **  ((&(((RE_const (list_2) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstPrev")) # Ptr  |-> list_pstPrev)
  **  ((@dllseg_shift A) storeA list_2 list_pstPrev l )
).

(*----- Function LOS_ListHeadInsert -----*)

Definition LOS_ListHeadInsert_return_wit_1 :=
forall (A: Type) (a: A) (storeA: (Z -> (A -> Assertion))) (l: (@list (@DL_Node A))) (list_2: Z) (node: Z) ,
  ((@store_dll A) storeA list_2 ((@cons (@DL_Node A)) (((@Build_DL_Node A) (a) (node))) (l)) )
|--
  ((@store_dll A) storeA list_2 ((@cons (@DL_Node A)) (((@Build_DL_Node A) (a) (node))) (l)) )
.

Definition LOS_ListHeadInsert_partial_solve_wit_1 :=
forall (A: Type) (a: A) (storeA: (Z -> (A -> Assertion))) (l: (@list (@DL_Node A))) (list_2: Z) (node: Z) (pu: Z) (un: Z) ,
  ((&(((RE_const (node) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstPrev")) # Ptr  |-> pu)
  **  ((&(((RE_const (node) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstNext")) # Ptr  |-> un)
  **  (storeA node a )
  **  ((@store_dll A) storeA list_2 l )
|--
  ((&(((RE_const (node) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstPrev")) # Ptr  |-> pu)
  **  ((&(((RE_const (node) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstNext")) # Ptr  |-> un)
  **  (storeA node a )
  **  ((@store_dll A) storeA list_2 l )
.

Definition LOS_ListAdd_low_level_spec_entail_high_level_spec :=
forall (A: Type) (storeA1: (Z -> (A -> Assertion))) (l: (@list (@DL_Node A))) (a: A) (list_2: Z) (node: Z) ,
  (EX (pu: Z)  (un: Z) ,
  ((&(((RE_const (node) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstPrev")) # Ptr  |-> pu)
  **  ((&(((RE_const (node) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstNext")) # Ptr  |-> un)
  **  (storeA1 node a )
  **  ((@store_dll A) storeA1 list_2 l ))
|--
EX (A_2: Type) (storeA: (Z -> (A_2 -> Assertion))) (a_2: A_2) (list_pstNext: Z) ,
  (EX (pu_2: Z)  (un_2: Z) ,
  ((&(((RE_const (node) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstPrev")) # Ptr  |-> pu_2)
  **  ((&(((RE_const (node) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstNext")) # Ptr  |-> un_2)
  **  (storeA node a_2 )
  **  ((&(((RE_const (list_2) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstNext")) # Ptr  |-> list_pstNext)
  **  ((&(((RE_const (list_pstNext) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstPrev")) # Ptr  |-> list_2))
  **
  (  (((&(((RE_const (list_pstNext) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstPrev")) # Ptr  |-> node)
  **  ((&(((RE_const (node) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstNext")) # Ptr  |-> list_pstNext)
  **  ((@dllseg_shift A_2) storeA list_2 node ((@cons (@DL_Node A_2)) (((@Build_DL_Node A_2) (a_2) (node))) ((@nil (@DL_Node A_2)))) ))
  -*
  (((@store_dll A) storeA1 list_2 ((@cons (@DL_Node A)) (((@Build_DL_Node A) (a) (node))) (l)) )))
.

Module Type VC_Correct.

Include los_sortlink_Strategy_Correct.

Axiom proof_of_LOS_ListAdd_return_wit_1 : LOS_ListAdd_return_wit_1.
Axiom proof_of_LOS_ListTailInsert_return_wit_1 : LOS_ListTailInsert_return_wit_1.
Axiom proof_of_LOS_ListTailInsert_partial_solve_wit_1 : LOS_ListTailInsert_partial_solve_wit_1.
Axiom proof_of_LOS_ListTailInsert_partial_solve_wit_2 : LOS_ListTailInsert_partial_solve_wit_2.
Axiom proof_of_LOS_ListTailInsert_which_implies_wit_1 : LOS_ListTailInsert_which_implies_wit_1.
Axiom proof_of_LOS_ListHeadInsert_return_wit_1 : LOS_ListHeadInsert_return_wit_1.
Axiom proof_of_LOS_ListHeadInsert_partial_solve_wit_1 : LOS_ListHeadInsert_partial_solve_wit_1.
Axiom proof_of_LOS_ListAdd_low_level_spec_entail_high_level_spec : LOS_ListAdd_low_level_spec_entail_high_level_spec.

End VC_Correct.
