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
Module LOS_ListHeadInsert.
Definition default : naive_C_Rules.Spec ([ * struct "LOS_DL_LIST";  * struct "LOS_DL_LIST"], void)%ctype :=
  fun F =>
ALL A : Type,
ALL (a: A),
ALL (storeA: (Z -> (A -> Assertion))),
ALL (l: (@list (@DL_Node A))),
HoareFun ([ * struct "LOS_DL_LIST";  * struct "LOS_DL_LIST"], void)%ctype
  (fun '((_ as list_2), (_ as node)) =>
  (EX (pu: Z)  (un: Z) ,
  ((&((node)  # "LOS_DL_LIST" ->ₛ "pstPrev")) # Ptr  |-> pu)
  **  ((&((node)  # "LOS_DL_LIST" ->ₛ "pstNext")) # Ptr  |-> un)
  **  (storeA node a )
  **  ((@store_dll A) storeA list_2 l )))
  (fun '((_ as list_2), (_ as node)) (_ : unit) =>
  (((@store_dll A) storeA list_2 ((@cons (@DL_Node A)) (((@Build_DL_Node A) (a) (node))) (l)) )))
  F.
End LOS_ListHeadInsert.
Module LOS_ListTailInsert.
Definition default : naive_C_Rules.Spec ([ * struct "LOS_DL_LIST";  * struct "LOS_DL_LIST"], void)%ctype :=
  fun F =>
ALL A : Type,
ALL (storeA: (Z -> (A -> Assertion))),
ALL (l: (@list (@DL_Node A))),
ALL (a: A),
HoareFun ([ * struct "LOS_DL_LIST";  * struct "LOS_DL_LIST"], void)%ctype
  (fun '((_ as list_2), (_ as node)) =>
  (EX (pu: Z)  (un: Z) ,
  ((&((node)  # "LOS_DL_LIST" ->ₛ "pstPrev")) # Ptr  |-> pu)
  **  ((&((node)  # "LOS_DL_LIST" ->ₛ "pstNext")) # Ptr  |-> un)
  **  (storeA node a )
  **  ((@store_dll A) storeA list_2 l )))
  (fun '((_ as list_2), (_ as node)) (_ : unit) =>
  (((@store_dll A) storeA list_2 ((@app (@DL_Node A)) (l) (((@cons (@DL_Node A)) (((@Build_DL_Node A) (a) (node))) ((@nil (@DL_Node A)))))) )))
  F.
End LOS_ListTailInsert.
Module LOS_ListAdd.
Definition low_level_spec : naive_C_Rules.Spec ([ * struct "LOS_DL_LIST";  * struct "LOS_DL_LIST"], void)%ctype :=
  fun F =>
ALL A : Type,
ALL (storeA: (Z -> (A -> Assertion))),
ALL (a: A),
ALL (list_pstNext: Z),
HoareFun ([ * struct "LOS_DL_LIST";  * struct "LOS_DL_LIST"], void)%ctype
  (fun '((_ as list_2), (_ as node)) =>
  (EX (pu: Z)  (un: Z) ,
  ((&((node)  # "LOS_DL_LIST" ->ₛ "pstPrev")) # Ptr  |-> pu)
  **  ((&((node)  # "LOS_DL_LIST" ->ₛ "pstNext")) # Ptr  |-> un)
  **  (storeA node a )
  **  ((&((list_2)  # "LOS_DL_LIST" ->ₛ "pstNext")) # Ptr  |-> list_pstNext)
  **  ((&((list_pstNext)  # "LOS_DL_LIST" ->ₛ "pstPrev")) # Ptr  |-> list_2)))
  (fun '((_ as list_2), (_ as node)) (_ : unit) =>
  (((&((list_pstNext)  # "LOS_DL_LIST" ->ₛ "pstPrev")) # Ptr  |-> node)
  **  ((&((node)  # "LOS_DL_LIST" ->ₛ "pstNext")) # Ptr  |-> list_pstNext)
  **  ((@dllseg_shift A) storeA list_2 node ((@cons (@DL_Node A)) (((@Build_DL_Node A) (a) (node))) ((@nil (@DL_Node A)))) )))
  F.
Definition high_level_spec : naive_C_Rules.Spec ([ * struct "LOS_DL_LIST";  * struct "LOS_DL_LIST"], void)%ctype :=
  fun F =>
ALL A : Type,
ALL (storeA1: (Z -> (A -> Assertion))),
ALL (l: (@list (@DL_Node A))),
ALL (a: A),
HoareFun ([ * struct "LOS_DL_LIST";  * struct "LOS_DL_LIST"], void)%ctype
  (fun '((_ as list_2), (_ as node)) =>
  (EX (pu: Z)  (un: Z) ,
  ((&((node)  # "LOS_DL_LIST" ->ₛ "pstPrev")) # Ptr  |-> pu)
  **  ((&((node)  # "LOS_DL_LIST" ->ₛ "pstNext")) # Ptr  |-> un)
  **  (storeA1 node a )
  **  ((@store_dll A) storeA1 list_2 l )))
  (fun '((_ as list_2), (_ as node)) (_ : unit) =>
  (((@store_dll A) storeA1 list_2 ((@cons (@DL_Node A)) (((@Build_DL_Node A) (a) (node))) (l)) )))
  F.
End LOS_ListAdd.
End Specs.

Module FnPtrSpec.
Module LOS_ListHeadInsert.
Definition default : Assertion :=
  func_ptr_spec ( &( "LOS_ListHeadInsert" ) ) Specs.LOS_ListHeadInsert.default.
End LOS_ListHeadInsert.
Module LOS_ListTailInsert.
Definition default : Assertion :=
  func_ptr_spec ( &( "LOS_ListTailInsert" ) ) Specs.LOS_ListTailInsert.default.
End LOS_ListTailInsert.
Module LOS_ListAdd.
Definition low_level_spec : Assertion :=
  func_ptr_spec ( &( "LOS_ListAdd" ) ) Specs.LOS_ListAdd.low_level_spec.
Definition high_level_spec : Assertion :=
  func_ptr_spec ( &( "LOS_ListAdd" ) ) Specs.LOS_ListAdd.high_level_spec.
End LOS_ListAdd.
End FnPtrSpec.

(*----- Function LOS_ListAdd -----*)

Definition LOS_ListAdd_return_wit_1 :=
(
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (a: A) (list_pstNext: Z) (list_2: Z) (node: Z) ,
  ((&((node)  # "LOS_DL_LIST" ->ₛ "pstPrev")) # Ptr  |-> list_2)
  **  ((&((node)  # "LOS_DL_LIST" ->ₛ "pstNext")) # Ptr  |-> list_pstNext)
  **  (storeA node a )
  **  ((&((list_2)  # "LOS_DL_LIST" ->ₛ "pstNext")) # Ptr  |-> node)
  **  ((&((list_pstNext)  # "LOS_DL_LIST" ->ₛ "pstPrev")) # Ptr  |-> node)
|--
  ((&((list_pstNext)  # "LOS_DL_LIST" ->ₛ "pstPrev")) # Ptr  |-> node)
  **  ((&((node)  # "LOS_DL_LIST" ->ₛ "pstNext")) # Ptr  |-> list_pstNext)
  **  ((@dllseg_shift A) storeA list_2 node ((@cons (@DL_Node A)) (((@Build_DL_Node A) (a) (node))) ((@nil (@DL_Node A)))) )
) \/
(
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (a: A) (list_2: Z) (node: Z) ,
  ((&((node)  # "LOS_DL_LIST" ->ₛ "pstPrev")) # Ptr  |-> list_2)
  **  (storeA node a )
  **  ((&((list_2)  # "LOS_DL_LIST" ->ₛ "pstNext")) # Ptr  |-> node)
|--
  ((@dllseg_shift A) storeA list_2 node ((@cons (@DL_Node A)) (((@Build_DL_Node A) (a) (node))) ((@nil (@DL_Node A)))) )
).

Definition LOS_ListAdd_return_wit_1_split_goal_spatial :=
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (a: A) (list_2: Z) (node: Z) ,
  ((&((node)  # "LOS_DL_LIST" ->ₛ "pstPrev")) # Ptr  |-> list_2)
  **  (storeA node a )
  **  ((&((list_2)  # "LOS_DL_LIST" ->ₛ "pstNext")) # Ptr  |-> node)
|--
  ((@dllseg_shift A) storeA list_2 node ((@cons (@DL_Node A)) (((@Build_DL_Node A) (a) (node))) ((@nil (@DL_Node A)))) )
.

(*----- Function LOS_ListTailInsert -----*)

Definition LOS_ListTailInsert_return_wit_1 :=
(
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (l: (@list (@DL_Node A))) (a: A) (list_2: Z) (node: Z) (list_pstPrev: Z) ,
  ((&((list_2)  # "LOS_DL_LIST" ->ₛ "pstPrev")) # Ptr  |-> node)
  **  ((&((node)  # "LOS_DL_LIST" ->ₛ "pstNext")) # Ptr  |-> list_2)
  **  ((@dllseg_shift A) storeA list_pstPrev node ((@cons (@DL_Node A)) (((@Build_DL_Node A) (a) (node))) ((@nil (@DL_Node A)))) )
  **  ((@dllseg_shift A) storeA list_2 list_pstPrev l )
|--
  ((@store_dll A) storeA list_2 ((@app (@DL_Node A)) (l) (((@cons (@DL_Node A)) (((@Build_DL_Node A) (a) (node))) ((@nil (@DL_Node A)))))) )
) \/
(
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (l: (@list (@DL_Node A))) (a: A) (list_2: Z) (node: Z) (list_pstPrev: Z) ,
  ((@dllseg_shift A) storeA node node (@nil (@DL_Node A)) )
  **  ((&((list_pstPrev)  # "LOS_DL_LIST" ->ₛ "pstNext")) # Ptr  |-> node)
  **  ((&((node)  # "LOS_DL_LIST" ->ₛ "pstPrev")) # Ptr  |-> list_pstPrev)
  **  (storeA node a )
  **  ((&((list_2)  # "LOS_DL_LIST" ->ₛ "pstPrev")) # Ptr  |-> node)
  **  ((&((node)  # "LOS_DL_LIST" ->ₛ "pstNext")) # Ptr  |-> list_2)
  **  ((@dllseg_shift A) storeA list_2 list_pstPrev l )
|--
  ((@store_dll A) storeA list_2 ((@app (@DL_Node A)) (l) (((@cons (@DL_Node A)) (((@Build_DL_Node A) (a) (node))) ((@nil (@DL_Node A)))))) )
).

Definition LOS_ListTailInsert_return_wit_1_split_goal_spatial :=
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (l: (@list (@DL_Node A))) (a: A) (list_2: Z) (node: Z) (list_pstPrev: Z) ,
  ((@dllseg_shift A) storeA node node (@nil (@DL_Node A)) )
  **  ((&((list_pstPrev)  # "LOS_DL_LIST" ->ₛ "pstNext")) # Ptr  |-> node)
  **  ((&((node)  # "LOS_DL_LIST" ->ₛ "pstPrev")) # Ptr  |-> list_pstPrev)
  **  (storeA node a )
  **  ((&((list_2)  # "LOS_DL_LIST" ->ₛ "pstPrev")) # Ptr  |-> node)
  **  ((&((node)  # "LOS_DL_LIST" ->ₛ "pstNext")) # Ptr  |-> list_2)
  **  ((@dllseg_shift A) storeA list_2 list_pstPrev l )
|--
  ((@store_dll A) storeA list_2 ((@app (@DL_Node A)) (l) (((@cons (@DL_Node A)) (((@Build_DL_Node A) (a) (node))) ((@nil (@DL_Node A)))))) )
.

Definition LOS_ListTailInsert_partial_solve_wit_1 :=
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (l: (@list (@DL_Node A))) (a: A) (list_2: Z) (node: Z) (pu: Z) (un: Z) ,
  ((&((node)  # "LOS_DL_LIST" ->ₛ "pstPrev")) # Ptr  |-> pu)
  **  ((&((node)  # "LOS_DL_LIST" ->ₛ "pstNext")) # Ptr  |-> un)
  **  (storeA node a )
  **  ((@store_dll A) storeA list_2 l )
|--
  ((@store_dll A) storeA list_2 l )
  **  ((&((node)  # "LOS_DL_LIST" ->ₛ "pstPrev")) # Ptr  |-> pu)
  **  ((&((node)  # "LOS_DL_LIST" ->ₛ "pstNext")) # Ptr  |-> un)
  **  (storeA node a )
.

Definition LOS_ListTailInsert_partial_solve_wit_2 :=
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (l: (@list (@DL_Node A))) (a: A) (list_2: Z) (node: Z) (pu: Z) (un: Z) (list_pstPrev: Z) ,
  ((&((list_pstPrev)  # "LOS_DL_LIST" ->ₛ "pstNext")) # Ptr  |-> list_2)
  **  ((&((list_2)  # "LOS_DL_LIST" ->ₛ "pstPrev")) # Ptr  |-> list_pstPrev)
  **  ((@dllseg_shift A) storeA list_2 list_pstPrev l )
  **  ((&((node)  # "LOS_DL_LIST" ->ₛ "pstPrev")) # Ptr  |-> pu)
  **  ((&((node)  # "LOS_DL_LIST" ->ₛ "pstNext")) # Ptr  |-> un)
  **  (storeA node a )
|--
  ((&((node)  # "LOS_DL_LIST" ->ₛ "pstPrev")) # Ptr  |-> pu)
  **  ((&((node)  # "LOS_DL_LIST" ->ₛ "pstNext")) # Ptr  |-> un)
  **  (storeA node a )
  **  ((&((list_pstPrev)  # "LOS_DL_LIST" ->ₛ "pstNext")) # Ptr  |-> list_2)
  **  ((&((list_2)  # "LOS_DL_LIST" ->ₛ "pstPrev")) # Ptr  |-> list_pstPrev)
  **  ((@dllseg_shift A) storeA list_2 list_pstPrev l )
.

Definition LOS_ListTailInsert_which_implies_wit_1 :=
(
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (l: (@list (@DL_Node A))) (a: A) (list_2: Z) ,
  ((@store_dll A) storeA list_2 l )
|--
  EX (list_pstPrev: Z) ,
  ((&((list_pstPrev)  # "LOS_DL_LIST" ->ₛ "pstNext")) # Ptr  |-> list_2)
  **  ((&((list_2)  # "LOS_DL_LIST" ->ₛ "pstPrev")) # Ptr  |-> list_pstPrev)
  **  ((@dllseg_shift A) storeA list_2 list_pstPrev l )
) \/
(
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (l: (@list (@DL_Node A))) (a: A) (list_2: Z) ,
  ((@store_dll A) storeA list_2 l )
|--
  EX (list_pstPrev: Z) ,
  ((&((list_pstPrev)  # "LOS_DL_LIST" ->ₛ "pstNext")) # Ptr  |-> list_2)
  **  ((&((list_2)  # "LOS_DL_LIST" ->ₛ "pstPrev")) # Ptr  |-> list_pstPrev)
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
  ((&((node)  # "LOS_DL_LIST" ->ₛ "pstPrev")) # Ptr  |-> pu)
  **  ((&((node)  # "LOS_DL_LIST" ->ₛ "pstNext")) # Ptr  |-> un)
  **  (storeA node a )
  **  ((@store_dll A) storeA list_2 l )
|--
  ((&((node)  # "LOS_DL_LIST" ->ₛ "pstPrev")) # Ptr  |-> pu)
  **  ((&((node)  # "LOS_DL_LIST" ->ₛ "pstNext")) # Ptr  |-> un)
  **  (storeA node a )
  **  ((@store_dll A) storeA list_2 l )
.

(* Shallow FunAssertion specs for LOS_ListAdd. *)
Definition LOS_ListAdd_sig : FuncSig := ([ * struct "LOS_DL_LIST";  * struct "LOS_DL_LIST"], void)%ctype.

Definition LOS_ListAdd_low_level_spec : naive_C_Rules.Spec LOS_ListAdd_sig :=
  fun F =>
ALL A : Type,
ALL (storeA: (Z -> (A -> Assertion))),
ALL (a: A),
ALL (list_pstNext: Z),
HoareFun ([ * struct "LOS_DL_LIST";  * struct "LOS_DL_LIST"], void)%ctype
  (fun '((_ as list_2), (_ as node)) =>
  (EX (pu: Z)  (un: Z) ,
  ((&((node)  # "LOS_DL_LIST" ->ₛ "pstPrev")) # Ptr  |-> pu)
  **  ((&((node)  # "LOS_DL_LIST" ->ₛ "pstNext")) # Ptr  |-> un)
  **  (storeA node a )
  **  ((&((list_2)  # "LOS_DL_LIST" ->ₛ "pstNext")) # Ptr  |-> list_pstNext)
  **  ((&((list_pstNext)  # "LOS_DL_LIST" ->ₛ "pstPrev")) # Ptr  |-> list_2)))
  (fun '((_ as list_2), (_ as node)) (_ : unit) =>
  (((&((list_pstNext)  # "LOS_DL_LIST" ->ₛ "pstPrev")) # Ptr  |-> node)
  **  ((&((node)  # "LOS_DL_LIST" ->ₛ "pstNext")) # Ptr  |-> list_pstNext)
  **  ((@dllseg_shift A) storeA list_2 node ((@cons (@DL_Node A)) (((@Build_DL_Node A) (a) (node))) ((@nil (@DL_Node A)))) )))
  F.

Definition LOS_ListAdd_high_level_spec : naive_C_Rules.Spec LOS_ListAdd_sig :=
  fun F =>
ALL A : Type,
ALL (storeA1: (Z -> (A -> Assertion))),
ALL (l: (@list (@DL_Node A))),
ALL (a: A),
HoareFun ([ * struct "LOS_DL_LIST";  * struct "LOS_DL_LIST"], void)%ctype
  (fun '((_ as list_2), (_ as node)) =>
  (EX (pu: Z)  (un: Z) ,
  ((&((node)  # "LOS_DL_LIST" ->ₛ "pstPrev")) # Ptr  |-> pu)
  **  ((&((node)  # "LOS_DL_LIST" ->ₛ "pstNext")) # Ptr  |-> un)
  **  (storeA1 node a )
  **  ((@store_dll A) storeA1 list_2 l )))
  (fun '((_ as list_2), (_ as node)) (_ : unit) =>
  (((@store_dll A) storeA1 list_2 ((@cons (@DL_Node A)) (((@Build_DL_Node A) (a) (node))) (l)) )))
  F.

Definition LOS_ListAdd_low_level_spec_entail_high_level_spec :=
forall (A: Type) (storeA1: (Z -> (A -> Assertion))) (l: (@list (@DL_Node A))) (a: A) (list_2: Z) (node: Z) ,
  (EX (pu: Z)  (un: Z) ,
  ((&((node)  # "LOS_DL_LIST" ->ₛ "pstPrev")) # Ptr  |-> pu)
  **  ((&((node)  # "LOS_DL_LIST" ->ₛ "pstNext")) # Ptr  |-> un)
  **  (storeA1 node a )
  **  ((@store_dll A) storeA1 list_2 l ))
|--
EX (A_2: Type) (storeA: (Z -> (A_2 -> Assertion))) (a_2: A_2) (list_pstNext: Z) ,
  (EX (pu_2: Z)  (un_2: Z) ,
  ((&((node)  # "LOS_DL_LIST" ->ₛ "pstPrev")) # Ptr  |-> pu_2)
  **  ((&((node)  # "LOS_DL_LIST" ->ₛ "pstNext")) # Ptr  |-> un_2)
  **  (storeA node a_2 )
  **  ((&((list_2)  # "LOS_DL_LIST" ->ₛ "pstNext")) # Ptr  |-> list_pstNext)
  **  ((&((list_pstNext)  # "LOS_DL_LIST" ->ₛ "pstPrev")) # Ptr  |-> list_2))
  **
  (  (((&((list_pstNext)  # "LOS_DL_LIST" ->ₛ "pstPrev")) # Ptr  |-> node)
  **  ((&((node)  # "LOS_DL_LIST" ->ₛ "pstNext")) # Ptr  |-> list_pstNext)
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
