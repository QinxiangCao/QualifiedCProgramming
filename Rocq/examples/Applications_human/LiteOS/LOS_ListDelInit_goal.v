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
Module LOS_ListDelInit.
Definition default : naive_C_Rules.Spec ([ * struct "LOS_DL_LIST"], void)%ctype :=
  fun F =>
ALL A : Type,
ALL (storeA: (Z -> (A -> Assertion))),
ALL (a: A),
ALL (prev: Z),
ALL (next: Z),
HoareFun ([ * struct "LOS_DL_LIST"], void)%ctype
  (fun list_2 =>
  (((&((list_2)  # "LOS_DL_LIST" ->ₛ "pstNext")) # Ptr  |-> next)
  **  ((&((next)  # "LOS_DL_LIST" ->ₛ "pstPrev")) # Ptr  |-> list_2)
  **  ((@dllseg_shift A) storeA prev list_2 ((@cons (@DL_Node A)) (((@Build_DL_Node A) (a) (list_2))) ((@nil (@DL_Node A)))) )))
  (fun list_2 (_ : unit) =>
  (((@store_dll A) storeA list_2 (@nil (@DL_Node A)) )
  **  (storeA list_2 a )
  **  ((&((prev)  # "LOS_DL_LIST" ->ₛ "pstNext")) # Ptr  |-> next)
  **  ((&((next)  # "LOS_DL_LIST" ->ₛ "pstPrev")) # Ptr  |-> prev)))
  F.
End LOS_ListDelInit.
Module LOS_ListInit.
Definition default : naive_C_Rules.Spec ([ * struct "LOS_DL_LIST"], void)%ctype :=
  fun F =>
ALL A : Type,
ALL (storeA1: (Z -> (A -> Assertion))),
HoareFun ([ * struct "LOS_DL_LIST"], void)%ctype
  (fun list_2 =>
  (((&((list_2)  # "LOS_DL_LIST" ->ₛ "pstPrev")) # Ptr  |->_)
  **  ((&((list_2)  # "LOS_DL_LIST" ->ₛ "pstNext")) # Ptr  |->_)))
  (fun list_2 (_ : unit) =>
  (((@store_dll A) storeA1 list_2 (@nil (@DL_Node A)) )))
  F.
End LOS_ListInit.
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
Module LOS_ListDelInit.
Definition default : Assertion :=
  func_ptr_spec ( &( "LOS_ListDelInit" ) ) Specs.LOS_ListDelInit.default.
End LOS_ListDelInit.
Module LOS_ListInit.
Definition default : Assertion :=
  func_ptr_spec ( &( "LOS_ListInit" ) ) Specs.LOS_ListInit.default.
End LOS_ListInit.
Module LOS_ListDelete.
Definition low_level_spec : Assertion :=
  func_ptr_spec ( &( "LOS_ListDelete" ) ) Specs.LOS_ListDelete.low_level_spec.
Definition mid_level_spec : Assertion :=
  func_ptr_spec ( &( "LOS_ListDelete" ) ) Specs.LOS_ListDelete.mid_level_spec.
End LOS_ListDelete.
End FnPtrSpec.

(*----- Function LOS_ListDelInit -----*)

Definition LOS_ListDelInit_return_wit_1 :=
(
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (a: A) (prev: Z) (next: Z) (list_2: Z) ,
  ((@store_dll A) storeA list_2 (@nil (@DL_Node A)) )
  **  ((&((prev)  # "LOS_DL_LIST" ->ₛ "pstNext")) # Ptr  |-> next)
  **  ((@dllseg_shift A) storeA list_2 list_2 (@nil (@DL_Node A)) )
  **  (storeA list_2 a )
  **  ((&((next)  # "LOS_DL_LIST" ->ₛ "pstPrev")) # Ptr  |-> prev)
|--
  ((@store_dll A) storeA list_2 (@nil (@DL_Node A)) )
  **  (storeA list_2 a )
  **  ((&((prev)  # "LOS_DL_LIST" ->ₛ "pstNext")) # Ptr  |-> next)
  **  ((&((next)  # "LOS_DL_LIST" ->ₛ "pstPrev")) # Ptr  |-> prev)
) \/
(
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (a: A) (list_2: Z) ,
  ((@dllseg_shift A) storeA list_2 list_2 (@nil (@DL_Node A)) )
|--
  TT && emp 
).

Definition LOS_ListDelInit_return_wit_1_split_goal_spatial :=
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (a: A) (list_2: Z) ,
  ((@dllseg_shift A) storeA list_2 list_2 (@nil (@DL_Node A)) )
|--
  TT && emp 
.

Definition LOS_ListDelInit_partial_solve_wit_1 :=
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (a: A) (prev: Z) (next: Z) (list_2: Z) ,
  ((&((list_2)  # "LOS_DL_LIST" ->ₛ "pstNext")) # Ptr  |-> next)
  **  ((&((next)  # "LOS_DL_LIST" ->ₛ "pstPrev")) # Ptr  |-> list_2)
  **  ((@dllseg_shift A) storeA prev list_2 ((@cons (@DL_Node A)) (((@Build_DL_Node A) (a) (list_2))) ((@nil (@DL_Node A)))) )
|--
  ((&((list_2)  # "LOS_DL_LIST" ->ₛ "pstPrev")) # Ptr  |-> prev)
  **  ((@dllseg_shift A) storeA list_2 list_2 (@nil (@DL_Node A)) )
  **  ((&((prev)  # "LOS_DL_LIST" ->ₛ "pstNext")) # Ptr  |-> list_2)
  **  (storeA list_2 a )
  **  ((&((list_2)  # "LOS_DL_LIST" ->ₛ "pstNext")) # Ptr  |-> next)
  **  ((&((next)  # "LOS_DL_LIST" ->ₛ "pstPrev")) # Ptr  |-> list_2)
.

Definition LOS_ListDelInit_partial_solve_wit_2 :=
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (a: A) (prev: Z) (next: Z) (list_2: Z) ,
  ((@dllseg_shift A) storeA prev list_2 ((@cons (@DL_Node A)) (((@Build_DL_Node A) (a) (list_2))) ((@nil (@DL_Node A)))) )
  **  ((&((list_2)  # "LOS_DL_LIST" ->ₛ "pstNext")) # Ptr  |-> next)
  **  ((&((next)  # "LOS_DL_LIST" ->ₛ "pstPrev")) # Ptr  |-> prev)
|--
  ((&((list_2)  # "LOS_DL_LIST" ->ₛ "pstPrev")) # Ptr  |-> prev)
  **  ((@dllseg_shift A) storeA list_2 list_2 (@nil (@DL_Node A)) )
  **  ((&((prev)  # "LOS_DL_LIST" ->ₛ "pstNext")) # Ptr  |-> list_2)
  **  (storeA list_2 a )
  **  ((&((list_2)  # "LOS_DL_LIST" ->ₛ "pstNext")) # Ptr  |-> next)
  **  ((&((next)  # "LOS_DL_LIST" ->ₛ "pstPrev")) # Ptr  |-> prev)
.

Definition LOS_ListDelInit_partial_solve_wit_3 :=
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (a: A) (prev: Z) (next: Z) (list_2: Z) ,
  ((@dllseg_shift A) storeA prev list_2 ((@cons (@DL_Node A)) (((@Build_DL_Node A) (a) (list_2))) ((@nil (@DL_Node A)))) )
  **  ((&((list_2)  # "LOS_DL_LIST" ->ₛ "pstNext")) # Ptr  |-> next)
  **  ((&((next)  # "LOS_DL_LIST" ->ₛ "pstPrev")) # Ptr  |-> prev)
|--
  ((&((prev)  # "LOS_DL_LIST" ->ₛ "pstNext")) # Ptr  |->_)
  **  ((@dllseg_shift A) storeA list_2 list_2 (@nil (@DL_Node A)) )
  **  ((&((list_2)  # "LOS_DL_LIST" ->ₛ "pstPrev")) # Ptr  |-> prev)
  **  (storeA list_2 a )
  **  ((&((list_2)  # "LOS_DL_LIST" ->ₛ "pstNext")) # Ptr  |-> next)
  **  ((&((next)  # "LOS_DL_LIST" ->ₛ "pstPrev")) # Ptr  |-> prev)
.

Definition LOS_ListDelInit_partial_solve_wit_4 :=
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (a: A) (prev: Z) (next: Z) (list_2: Z) ,
  ((&((prev)  # "LOS_DL_LIST" ->ₛ "pstNext")) # Ptr  |-> next)
  **  ((@dllseg_shift A) storeA list_2 list_2 (@nil (@DL_Node A)) )
  **  ((&((list_2)  # "LOS_DL_LIST" ->ₛ "pstPrev")) # Ptr  |-> prev)
  **  (storeA list_2 a )
  **  ((&((list_2)  # "LOS_DL_LIST" ->ₛ "pstNext")) # Ptr  |-> next)
  **  ((&((next)  # "LOS_DL_LIST" ->ₛ "pstPrev")) # Ptr  |-> prev)
|--
  ((&((list_2)  # "LOS_DL_LIST" ->ₛ "pstPrev")) # Ptr  |->_)
  **  ((&((list_2)  # "LOS_DL_LIST" ->ₛ "pstNext")) # Ptr  |->_)
  **  ((&((prev)  # "LOS_DL_LIST" ->ₛ "pstNext")) # Ptr  |-> next)
  **  ((@dllseg_shift A) storeA list_2 list_2 (@nil (@DL_Node A)) )
  **  (storeA list_2 a )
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

Axiom proof_of_LOS_ListDelInit_return_wit_1 : LOS_ListDelInit_return_wit_1.
Axiom proof_of_LOS_ListDelInit_partial_solve_wit_1 : LOS_ListDelInit_partial_solve_wit_1.
Axiom proof_of_LOS_ListDelInit_partial_solve_wit_2 : LOS_ListDelInit_partial_solve_wit_2.
Axiom proof_of_LOS_ListDelInit_partial_solve_wit_3 : LOS_ListDelInit_partial_solve_wit_3.
Axiom proof_of_LOS_ListDelInit_partial_solve_wit_4 : LOS_ListDelInit_partial_solve_wit_4.
Axiom proof_of_LOS_ListDelete_low_level_spec_entail_mid_level_spec : LOS_ListDelete_low_level_spec_entail_mid_level_spec.

End VC_Correct.
