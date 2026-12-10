From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.glob_vars_and_defs.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.Los_Verify_State_def.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.glob_vars_and_defs.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.Los_Verify_State_def.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.sortlink.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.dll.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.tick_backup.
Local Open Scope sac.
From SimpleC.EE.Applications_human Require Import los_sortlink_strategy_goal.
From SimpleC.EE.Applications_human Require Import los_sortlink_strategy_proof.

Module Specs.
Module LOS_ListDelete.
Definition low_level_spec : naive_C_Rules.Spec ([ * struct "LOS_DL_LIST"], void)%ctype :=
  fun F =>
ALL A : Type,
ALL (storeA: (Z -> (A -> Assertion))),
ALL (a: A),
ALL (prev: Z),
ALL (next: Z),
HoareFun ([ * struct "LOS_DL_LIST"], void)%ctype
  (fun node =>
  (((&((node)  # "LOS_DL_LIST" ->ₛ "pstNext")) # Ptr  |-> next)
  **  ((&((next)  # "LOS_DL_LIST" ->ₛ "pstPrev")) # Ptr  |-> node)
  **  ((@dllseg_shift A) storeA prev node ((@cons (@DL_Node A)) (((@Build_DL_Node A) (a) (node))) ((@nil (@DL_Node A)))) )))
  (fun node (_ : unit) =>
  (((&((node)  # "LOS_DL_LIST" ->ₛ "pstNext")) # Ptr  |->_)
  **  ((&((node)  # "LOS_DL_LIST" ->ₛ "pstPrev")) # Ptr  |->_)
  **  (storeA node a )
  **  ((&((prev)  # "LOS_DL_LIST" ->ₛ "pstNext")) # Ptr  |-> next)
  **  ((&((next)  # "LOS_DL_LIST" ->ₛ "pstPrev")) # Ptr  |-> prev)))
  F.
Definition mid_level_spec : naive_C_Rules.Spec ([ * struct "LOS_DL_LIST"], void)%ctype :=
  fun F =>
ALL A : Type,
ALL (storeA1: (Z -> (A -> Assertion))),
ALL (p: Z),
ALL (a: A),
ALL (l1: (@list (@DL_Node A))),
ALL (l2: (@list (@DL_Node A))),
HoareFun ([ * struct "LOS_DL_LIST"], void)%ctype
  (fun node =>
  (((@store_dll A) storeA1 p ((@app (@DL_Node A)) (l1) (((@cons (@DL_Node A)) (((@Build_DL_Node A) (a) (node))) (l2)))) )))
  (fun node (_ : unit) =>
  (((@store_dll A) storeA1 p ((@app (@DL_Node A)) (l1) (l2)) )
  **  ((&((node)  # "LOS_DL_LIST" ->ₛ "pstNext")) # Ptr  |->_)
  **  ((&((node)  # "LOS_DL_LIST" ->ₛ "pstPrev")) # Ptr  |->_)
  **  (storeA1 node a )))
  F.
End LOS_ListDelete.
End Specs.

Module FnPtrSpec.
Module LOS_ListDelete.
Definition low_level_spec : Assertion :=
  func_ptr_spec ( &( "LOS_ListDelete" ) ) Specs.LOS_ListDelete.low_level_spec.
Definition mid_level_spec : Assertion :=
  func_ptr_spec ( &( "LOS_ListDelete" ) ) Specs.LOS_ListDelete.mid_level_spec.
End LOS_ListDelete.
End FnPtrSpec.

(*----- Function LOS_ListDelete -----*)

Definition LOS_ListDelete_safety_wit_1 :=
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (a: A) (prev: Z) (next: Z) (node: Z) ,
  ((&((prev)  # "LOS_DL_LIST" ->ₛ "pstNext")) # Ptr  |-> next)
  **  ((@dllseg_shift A) storeA node node (@nil (@DL_Node A)) )
  **  ((&((node)  # "LOS_DL_LIST" ->ₛ "pstPrev")) # Ptr  |-> prev)
  **  (storeA node a )
  **  ((( &( "node" ) )) # Ptr  |-> node)
  **  ((&((node)  # "LOS_DL_LIST" ->ₛ "pstNext")) # Ptr  |-> next)
  **  ((&((next)  # "LOS_DL_LIST" ->ₛ "pstPrev")) # Ptr  |-> prev)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition LOS_ListDelete_safety_wit_2 :=
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (a: A) (prev: Z) (next: Z) (node: Z) ,
  ((&((prev)  # "LOS_DL_LIST" ->ₛ "pstNext")) # Ptr  |-> next)
  **  ((@dllseg_shift A) storeA node node (@nil (@DL_Node A)) )
  **  ((&((node)  # "LOS_DL_LIST" ->ₛ "pstPrev")) # Ptr  |-> prev)
  **  (storeA node a )
  **  ((( &( "node" ) )) # Ptr  |-> node)
  **  ((&((node)  # "LOS_DL_LIST" ->ₛ "pstNext")) # Ptr  |-> 0)
  **  ((&((next)  # "LOS_DL_LIST" ->ₛ "pstPrev")) # Ptr  |-> prev)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition LOS_ListDelete_return_wit_1 :=
(
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (a: A) (prev: Z) (next: Z) (node: Z) ,
  ((&((prev)  # "LOS_DL_LIST" ->ₛ "pstNext")) # Ptr  |-> next)
  **  ((@dllseg_shift A) storeA node node (@nil (@DL_Node A)) )
  **  ((&((node)  # "LOS_DL_LIST" ->ₛ "pstPrev")) # Ptr  |-> 0)
  **  (storeA node a )
  **  ((&((node)  # "LOS_DL_LIST" ->ₛ "pstNext")) # Ptr  |-> 0)
  **  ((&((next)  # "LOS_DL_LIST" ->ₛ "pstPrev")) # Ptr  |-> prev)
|--
  ((&((node)  # "LOS_DL_LIST" ->ₛ "pstNext")) # Ptr  |->_)
  **  ((&((node)  # "LOS_DL_LIST" ->ₛ "pstPrev")) # Ptr  |->_)
  **  (storeA node a )
  **  ((&((prev)  # "LOS_DL_LIST" ->ₛ "pstNext")) # Ptr  |-> next)
  **  ((&((next)  # "LOS_DL_LIST" ->ₛ "pstPrev")) # Ptr  |-> prev)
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
  ((&((node)  # "LOS_DL_LIST" ->ₛ "pstNext")) # Ptr  |-> next)
  **  ((&((next)  # "LOS_DL_LIST" ->ₛ "pstPrev")) # Ptr  |-> node)
  **  ((@dllseg_shift A) storeA prev node ((@cons (@DL_Node A)) (((@Build_DL_Node A) (a) (node))) ((@nil (@DL_Node A)))) )
|--
  ((&((node)  # "LOS_DL_LIST" ->ₛ "pstPrev")) # Ptr  |-> prev)
  **  ((@dllseg_shift A) storeA node node (@nil (@DL_Node A)) )
  **  ((&((prev)  # "LOS_DL_LIST" ->ₛ "pstNext")) # Ptr  |-> node)
  **  (storeA node a )
  **  ((&((node)  # "LOS_DL_LIST" ->ₛ "pstNext")) # Ptr  |-> next)
  **  ((&((next)  # "LOS_DL_LIST" ->ₛ "pstPrev")) # Ptr  |-> node)
.

Definition LOS_ListDelete_partial_solve_wit_2 :=
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (a: A) (prev: Z) (next: Z) (node: Z) ,
  ((@dllseg_shift A) storeA prev node ((@cons (@DL_Node A)) (((@Build_DL_Node A) (a) (node))) ((@nil (@DL_Node A)))) )
  **  ((&((node)  # "LOS_DL_LIST" ->ₛ "pstNext")) # Ptr  |-> next)
  **  ((&((next)  # "LOS_DL_LIST" ->ₛ "pstPrev")) # Ptr  |-> prev)
|--
  ((&((node)  # "LOS_DL_LIST" ->ₛ "pstPrev")) # Ptr  |-> prev)
  **  ((@dllseg_shift A) storeA node node (@nil (@DL_Node A)) )
  **  ((&((prev)  # "LOS_DL_LIST" ->ₛ "pstNext")) # Ptr  |-> node)
  **  (storeA node a )
  **  ((&((node)  # "LOS_DL_LIST" ->ₛ "pstNext")) # Ptr  |-> next)
  **  ((&((next)  # "LOS_DL_LIST" ->ₛ "pstPrev")) # Ptr  |-> prev)
.

Definition LOS_ListDelete_partial_solve_wit_3 :=
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (a: A) (prev: Z) (next: Z) (node: Z) ,
  ((@dllseg_shift A) storeA prev node ((@cons (@DL_Node A)) (((@Build_DL_Node A) (a) (node))) ((@nil (@DL_Node A)))) )
  **  ((&((node)  # "LOS_DL_LIST" ->ₛ "pstNext")) # Ptr  |-> next)
  **  ((&((next)  # "LOS_DL_LIST" ->ₛ "pstPrev")) # Ptr  |-> prev)
|--
  ((&((prev)  # "LOS_DL_LIST" ->ₛ "pstNext")) # Ptr  |->_)
  **  ((@dllseg_shift A) storeA node node (@nil (@DL_Node A)) )
  **  ((&((node)  # "LOS_DL_LIST" ->ₛ "pstPrev")) # Ptr  |-> prev)
  **  (storeA node a )
  **  ((&((node)  # "LOS_DL_LIST" ->ₛ "pstNext")) # Ptr  |-> next)
  **  ((&((next)  # "LOS_DL_LIST" ->ₛ "pstPrev")) # Ptr  |-> prev)
.

(* Shallow FunAssertion specs for LOS_ListDelete. *)
Definition LOS_ListDelete_sig : FuncSig := ([ * struct "LOS_DL_LIST"], void)%ctype.

Definition LOS_ListDelete_low_level_spec : naive_C_Rules.Spec LOS_ListDelete_sig :=
  fun F =>
ALL A : Type,
ALL (storeA: (Z -> (A -> Assertion))),
ALL (a: A),
ALL (prev: Z),
ALL (next: Z),
HoareFun ([ * struct "LOS_DL_LIST"], void)%ctype
  (fun node =>
  (((&((node)  # "LOS_DL_LIST" ->ₛ "pstNext")) # Ptr  |-> next)
  **  ((&((next)  # "LOS_DL_LIST" ->ₛ "pstPrev")) # Ptr  |-> node)
  **  ((@dllseg_shift A) storeA prev node ((@cons (@DL_Node A)) (((@Build_DL_Node A) (a) (node))) ((@nil (@DL_Node A)))) )))
  (fun node (_ : unit) =>
  (((&((node)  # "LOS_DL_LIST" ->ₛ "pstNext")) # Ptr  |->_)
  **  ((&((node)  # "LOS_DL_LIST" ->ₛ "pstPrev")) # Ptr  |->_)
  **  (storeA node a )
  **  ((&((prev)  # "LOS_DL_LIST" ->ₛ "pstNext")) # Ptr  |-> next)
  **  ((&((next)  # "LOS_DL_LIST" ->ₛ "pstPrev")) # Ptr  |-> prev)))
  F.

Definition LOS_ListDelete_mid_level_spec : naive_C_Rules.Spec LOS_ListDelete_sig :=
  fun F =>
ALL A : Type,
ALL (storeA1: (Z -> (A -> Assertion))),
ALL (p: Z),
ALL (a: A),
ALL (l1: (@list (@DL_Node A))),
ALL (l2: (@list (@DL_Node A))),
HoareFun ([ * struct "LOS_DL_LIST"], void)%ctype
  (fun node =>
  (((@store_dll A) storeA1 p ((@app (@DL_Node A)) (l1) (((@cons (@DL_Node A)) (((@Build_DL_Node A) (a) (node))) (l2)))) )))
  (fun node (_ : unit) =>
  (((@store_dll A) storeA1 p ((@app (@DL_Node A)) (l1) (l2)) )
  **  ((&((node)  # "LOS_DL_LIST" ->ₛ "pstNext")) # Ptr  |->_)
  **  ((&((node)  # "LOS_DL_LIST" ->ₛ "pstPrev")) # Ptr  |->_)
  **  (storeA1 node a )))
  F.

Definition LOS_ListDelete_low_level_spec_entail_mid_level_spec :=
forall (A: Type) (storeA1: (Z -> (A -> Assertion))) (p: Z) (a: A) (l1: (@list (@DL_Node A))) (l2: (@list (@DL_Node A))) (node: Z) ,
  (((@store_dll A) storeA1 p ((@app (@DL_Node A)) (l1) (((@cons (@DL_Node A)) (((@Build_DL_Node A) (a) (node))) (l2)))) ))
|--
EX (A_2: Type) (storeA: (Z -> (A_2 -> Assertion))) (a_2: A_2) (prev: Z) (next: Z) ,
  (((&((node)  # "LOS_DL_LIST" ->ₛ "pstNext")) # Ptr  |-> next)
  **  ((&((next)  # "LOS_DL_LIST" ->ₛ "pstPrev")) # Ptr  |-> node)
  **  ((@dllseg_shift A_2) storeA prev node ((@cons (@DL_Node A_2)) (((@Build_DL_Node A_2) (a_2) (node))) ((@nil (@DL_Node A_2)))) ))
  **
  (  (((&((node)  # "LOS_DL_LIST" ->ₛ "pstNext")) # Ptr  |->_)
  **  ((&((node)  # "LOS_DL_LIST" ->ₛ "pstPrev")) # Ptr  |->_)
  **  (storeA node a_2 )
  **  ((&((prev)  # "LOS_DL_LIST" ->ₛ "pstNext")) # Ptr  |-> next)
  **  ((&((next)  # "LOS_DL_LIST" ->ₛ "pstPrev")) # Ptr  |-> prev))
  -*
  (((@store_dll A) storeA1 p ((@app (@DL_Node A)) (l1) (l2)) )
  **  ((&((node)  # "LOS_DL_LIST" ->ₛ "pstNext")) # Ptr  |->_)
  **  ((&((node)  # "LOS_DL_LIST" ->ₛ "pstPrev")) # Ptr  |->_)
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
