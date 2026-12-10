From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_human.poly_sll_lib.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_human Require Import poly_sll_strategy_goal.
From SimpleC.EE.QCP_demos_human Require Import poly_sll_strategy_proof.

Module Specs.
Module reverse.
Definition default : naive_C_Rules.Spec ([ * struct "list"],  * struct "list")%ctype :=
  fun F =>
ALL A : Type,
ALL (storeA: (Z -> (A -> Assertion))),
ALL (l: (@list A)),
HoareFun ([ * struct "list"],  * struct "list")%ctype
  (fun p =>
  (((@sll A) storeA p l )))
  (fun p retval =>
  (((@sll A) storeA retval ((@rev A) (l)) )))
  F.
End reverse.
End Specs.

Module FnPtrSpec.
Module reverse.
Definition default : Assertion :=
  func_ptr_spec ( &( "reverse" ) ) Specs.reverse.default.
End reverse.
End FnPtrSpec.

(*----- Function reverse -----*)

Definition reverse_safety_wit_1 :=
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (l: (@list A)) (p: Z) ,
  ((( &( "w" ) )) # Ptr  |->_)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((@sll A) storeA p l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition reverse_entail_wit_1 :=
(
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (l: (@list A)) (p: Z) ,
  ((@sll A) storeA p l )
|--
  EX (l1: (@list A))  (l2: (@list A)) ,
  “ (l = ((@app A) (((@rev A) (l1))) (l2))) ”
  &&  ((@sll A) storeA 0 l1 )
  **  ((@sll A) storeA p l2 )
) \/
(
forall (A: Type) (l: (@list A)) ,
  TT && emp 
|--
  “ (l = ((@app A) (((@rev A) ((@nil A)))) (l))) ”
  &&  emp
).

Definition reverse_entail_wit_1_split_goal_1 :=
forall (A: Type) (l: (@list A)) ,
  (l = ((@app A) (((@rev A) ((@nil A)))) (l)))
.

Definition reverse_entail_wit_2 :=
(
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (l: (@list A)) (l1: (@list A)) (l2: (@list A)) (w: Z) (v: Z) (x: A) (xs: (@list A)) (v_data: Z) (v_next: Z)  (PreH1 : (l2 = ((@cons A) (x) (xs)))) (PreH2 : (l = ((@app A) (((@rev A) (l1))) (l2)))) (PreH3 : (v <> 0)),
  ((&((v)  # "list" ->ₛ "data")) # Ptr  |-> v_data)
  **  (storeA v_data x )
  **  ((&((v)  # "list" ->ₛ "next")) # Ptr  |-> w)
  **  ((@sll A) storeA v_next xs )
  **  ((@sll A) storeA w l1 )
|--
  EX (l1_2: (@list A))  (l2_2: (@list A)) ,
  “ (l = ((@app A) (((@rev A) (l1_2))) (l2_2))) ”
  &&  ((@sll A) storeA v l1_2 )
  **  ((@sll A) storeA v_next l2_2 )
) \/
(
forall (A: Type) (l: (@list A)) (l1: (@list A)) (l2: (@list A)) (v: Z) (x: A) (xs: (@list A))  (PreH1 : (l2 = ((@cons A) (x) (xs)))) (PreH2 : (l = ((@app A) (((@rev A) (l1))) (l2)))) (PreH3 : (v <> 0)),
  TT && emp 
|--
  “ (l = ((@app A) (((@rev A) (((@cons A) (x) (l1))))) (xs))) ”
  &&  emp
).

Definition reverse_entail_wit_2_split_goal_1 :=
forall (A: Type) (l: (@list A)) (l1: (@list A)) (l2: (@list A)) (v: Z) (x: A) (xs: (@list A))  (PreH1 : (l2 = ((@cons A) (x) (xs)))) (PreH2 : (l = ((@app A) (((@rev A) (l1))) (l2)))) (PreH3 : (v <> 0)),
  (l = ((@app A) (((@rev A) (((@cons A) (x) (l1))))) (xs)))
.

Definition reverse_return_wit_1 :=
(
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (l: (@list A)) (l1: (@list A)) (l2: (@list A)) (w: Z) (v: Z)  (PreH1 : (l = ((@app A) (((@rev A) (l1))) (l2)))) (PreH2 : (v = 0)),
  ((@sll A) storeA w l1 )
  **  ((@sll A) storeA v l2 )
|--
  ((@sll A) storeA w ((@rev A) (l)) )
) \/
(
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (l: (@list A)) (l1: (@list A)) (l2: (@list A)) (v: Z)  (PreH1 : (l = ((@app A) (((@rev A) (l1))) (l2)))) (PreH2 : (v = 0)),
  ((@sll A) storeA v l2 )
|--
  “ (l1 = ((@rev A) (l))) ”
  &&  emp
).

Definition reverse_return_wit_1_split_goal_1 :=
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (l: (@list A)) (l1: (@list A)) (l2: (@list A)) (v: Z)  (PreH1 : (l = ((@app A) (((@rev A) (l1))) (l2)))) (PreH2 : (v = 0)),
  ((@sll A) storeA v l2 )
|--
  “ (l1 = ((@rev A) (l))) ”
.

Definition reverse_return_wit_1_split_goal_spatial :=
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (l: (@list A)) (l1: (@list A)) (l2: (@list A)) (v: Z)  (PreH1 : (l = ((@app A) (((@rev A) (l1))) (l2)))) (PreH2 : (v = 0)),
  ((@sll A) storeA v l2 )
|--
  TT && emp 
.

Definition reverse_partial_solve_wit_1 :=
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (l: (@list A)) (l1: (@list A)) (l2: (@list A)) (w: Z) (v: Z)  (PreH1 : (l = ((@app A) (((@rev A) (l1))) (l2)))) (PreH2 : (v <> 0)),
  ((@sll A) storeA w l1 )
  **  ((@sll A) storeA v l2 )
|--
  “ (v <> 0) ”
  &&  “ (l = ((@app A) (((@rev A) (l1))) (l2))) ”
  &&  “ (v <> 0) ”
  &&  ((@sll A) storeA v l2 )
  **  ((@sll A) storeA w l1 )
.

Definition reverse_which_implies_wit_1 :=
forall (A: Type) (storeA: (Z -> (A -> Assertion))) (l2: (@list A)) (v: Z)  (PreH1 : (v <> 0)),
  ((@sll A) storeA v l2 )
|--
  EX (x: A)  (xs: (@list A))  (v_data: Z)  (v_next: Z) ,
  “ (l2 = ((@cons A) (x) (xs))) ”
  &&  ((&((v)  # "list" ->ₛ "data")) # Ptr  |-> v_data)
  **  (storeA v_data x )
  **  ((&((v)  # "list" ->ₛ "next")) # Ptr  |-> v_next)
  **  ((@sll A) storeA v_next xs )
.

Module Type VC_Correct.

Include poly_sll_Strategy_Correct.

Axiom proof_of_reverse_safety_wit_1 : reverse_safety_wit_1.
Axiom proof_of_reverse_entail_wit_1 : reverse_entail_wit_1.
Axiom proof_of_reverse_entail_wit_2 : reverse_entail_wit_2.
Axiom proof_of_reverse_return_wit_1 : reverse_return_wit_1.
Axiom proof_of_reverse_partial_solve_wit_1 : reverse_partial_solve_wit_1.
Axiom proof_of_reverse_which_implies_wit_1 : reverse_which_implies_wit_1.

End VC_Correct.
