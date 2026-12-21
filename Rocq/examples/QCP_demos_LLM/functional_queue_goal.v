From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.QCP_demos_LLM Require Import functional_queue_c_program.
From SimpleC.EE.QCP_demos_LLM Require Import sll_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import sll_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import functional_queue_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import functional_queue_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import functional_queue_c_program_spec.
Import functional_queue_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_LLM.sll_lib.
Require Import SimpleC.EE.QCP_demos_LLM.functional_queue_lib.
Local Open Scope sac_scope.

(*----- Function push -----*)

Definition push_return_wit_1 :=
forall (l: (@list Z)) (p: Z) (x: Z) (p_v: Z) (retval: Z) (retval_next: Z) (retval_data: Z)  (PreH1 : (retval <> 0)) (PreH2 : (retval_next = 0)) (PreH3 : (retval_data = 0)),
  ((&(((RE_const (retval) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> p_v)
  **  ((&(((RE_const (retval) (FET_struct "list"))) ->ₛ "data")) # Int  |-> x)
  **  ((p) # Ptr  |-> retval)
  **  (sll p_v l )
|--
  EX (p_v_2: Z) ,
  ((p) # Ptr  |-> p_v_2)
  **  (sll p_v_2 ((@cons Z) (x) (l)) )
.

Definition push_partial_solve_wit_1 :=
forall (l: (@list Z)) (p: Z) (p_v: Z) ,
  ((p) # Ptr  |-> p_v)
  **  (sll p_v l )
|--
  ((p) # Ptr  |-> p_v)
  **  (sll p_v l )
.

(*----- Function pop -----*)

Definition pop_return_wit_1 :=
forall (x: Z) (l: (@list Z)) (p: Z) (y: Z) ,
  (sll y l )
  **  ((p) # Ptr  |-> y)
|--
  EX (p_v: Z) ,
  “ (x = x) ”
  &&  ((p) # Ptr  |-> p_v)
  **  (sll p_v l )
.

Definition pop_partial_solve_wit_1 :=
forall (x: Z) (l: (@list Z)) (p: Z) (p_v: Z) ,
  ((p) # Ptr  |-> p_v)
  **  (sll p_v ((@cons Z) (x) (l)) )
|--
  EX (y: Z) ,
  ((&(((RE_const (p_v) (FET_struct "list"))) ->ₛ "data")) # Int  |-> x)
  **  (sll y l )
  **  ((&(((RE_const (p_v) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> y)
  **  ((p) # Ptr  |-> p_v)
.

Definition pop_partial_solve_wit_2 :=
forall (x: Z) (l: (@list Z)) (p: Z) (p_v: Z) (y: Z) ,
  ((&(((RE_const (p_v) (FET_struct "list"))) ->ₛ "data")) # Int  |-> x)
  **  (sll y l )
  **  ((&(((RE_const (p_v) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> y)
  **  ((p) # Ptr  |-> y)
|--
  ((&(((RE_const (p_v) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> y)
  **  ((&(((RE_const (p_v) (FET_struct "list"))) ->ₛ "data")) # Int  |-> x)
  **  (sll y l )
  **  ((p) # Ptr  |-> y)
.

(*----- Function enqueue -----*)

Definition enqueue_entail_wit_1 :=
(
forall (l: (@list Z)) (q: Z) ,
  (store_queue q l )
|--
  EX (ql1: Z)  (ql2: Z)  (l1: (@list Z))  (l2: (@list Z)) ,
  “ (l = ((@app Z) (l1) (((@rev Z) (l2))))) ”
  &&  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "l1")) # Ptr  |-> ql1)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "l2")) # Ptr  |-> ql2)
  **  (sll ql1 l1 )
  **  (sll ql2 l2 )
) \/
(
forall (l: (@list Z)) (q: Z) ,
  (store_queue q l )
|--
  EX (ql1: Z)  (ql2: Z)  (l1: (@list Z))  (l2: (@list Z)) ,
  “ (l = ((@app Z) (l1) (((@rev Z) (l2))))) ”
  &&  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "l1")) # Ptr  |-> ql1)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "l2")) # Ptr  |-> ql2)
  **  (sll ql1 l1 )
  **  (sll ql2 l2 )
).

Definition enqueue_return_wit_1 :=
(
forall (l: (@list Z)) (q: Z) (x: Z) (ql1: Z) (l1: (@list Z)) (l2: (@list Z)) (p_v: Z)  (PreH1 : (l = ((@app Z) (l1) (((@rev Z) (l2)))))),
  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "l2")) # Ptr  |-> p_v)
  **  (sll p_v ((@cons Z) (x) (l2)) )
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "l1")) # Ptr  |-> ql1)
  **  (sll ql1 l1 )
|--
  (store_queue q ((@app Z) (l) (((@cons Z) (x) ((@nil Z))))) )
) \/
(
forall (l: (@list Z)) (q: Z) (x: Z) (ql1: Z) (l1: (@list Z)) (l2: (@list Z)) (p_v: Z) (y: Z)  (PreH1 : (x <= INT_MAX)) (PreH2 : (x >= INT_MIN)) (PreH3 : (l = ((@app Z) (l1) (((@rev Z) (l2)))))),
  (sll y l2 )
  **  ((&(((RE_const (p_v) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> y)
  **  ((&(((RE_const (p_v) (FET_struct "list"))) ->ₛ "data")) # Int  |-> x)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "l2")) # Ptr  |-> p_v)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "l1")) # Ptr  |-> ql1)
  **  (sll ql1 l1 )
|--
  (store_queue q ((@app Z) (l) (((@cons Z) (x) ((@nil Z))))) )
).

Definition enqueue_return_wit_1_split_goal_spatial :=
forall (l: (@list Z)) (q: Z) (x: Z) (ql1: Z) (l1: (@list Z)) (l2: (@list Z)) (p_v: Z) (y: Z)  (PreH1 : (x <= INT_MAX)) (PreH2 : (x >= INT_MIN)) (PreH3 : (l = ((@app Z) (l1) (((@rev Z) (l2)))))),
  (sll y l2 )
  **  ((&(((RE_const (p_v) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> y)
  **  ((&(((RE_const (p_v) (FET_struct "list"))) ->ₛ "data")) # Int  |-> x)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "l2")) # Ptr  |-> p_v)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "l1")) # Ptr  |-> ql1)
  **  (sll ql1 l1 )
|--
  (store_queue q ((@app Z) (l) (((@cons Z) (x) ((@nil Z))))) )
.

Definition enqueue_partial_solve_wit_1 :=
forall (l: (@list Z)) (q: Z) (ql1: Z) (ql2: Z) (l1: (@list Z)) (l2: (@list Z))  (PreH1 : (l = ((@app Z) (l1) (((@rev Z) (l2)))))),
  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "l1")) # Ptr  |-> ql1)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "l2")) # Ptr  |-> ql2)
  **  (sll ql1 l1 )
  **  (sll ql2 l2 )
|--
  “ (l = ((@app Z) (l1) (((@rev Z) (l2))))) ”
  &&  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "l2")) # Ptr  |-> ql2)
  **  (sll ql2 l2 )
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "l1")) # Ptr  |-> ql1)
  **  (sll ql1 l1 )
.

(*----- Function dequeue -----*)

Definition dequeue_safety_wit_1 :=
forall (x: Z) (l: (@list Z)) (q: Z) (ql1: Z) (ql2: Z) (l1: (@list Z)) (l2: (@list Z))  (PreH1 : (((@cons Z) (x) (l)) = ((@app Z) (l1) (((@rev Z) (l2)))))),
  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "l1")) # Ptr  |-> ql1)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "l2")) # Ptr  |-> ql2)
  **  (sll ql1 l1 )
  **  (sll ql2 l2 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition dequeue_safety_wit_2 :=
forall (x: Z) (l: (@list Z)) (q: Z) (ql1: Z) (ql2: Z) (l1: (@list Z)) (l2: (@list Z)) (retval: Z)  (PreH1 : (ql1 = 0)) (PreH2 : (((@cons Z) (x) (l)) = ((@app Z) (l1) (((@rev Z) (l2)))))),
  (sll retval ((@rev Z) (l2)) )
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "l1")) # Ptr  |-> retval)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "l2")) # Ptr  |-> ql2)
  **  (sll ql1 l1 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition dequeue_entail_wit_1 :=
(
forall (x: Z) (l: (@list Z)) (q: Z) ,
  (store_queue q ((@cons Z) (x) (l)) )
|--
  EX (ql1: Z)  (ql2: Z)  (l1: (@list Z))  (l2: (@list Z)) ,
  “ (((@cons Z) (x) (l)) = ((@app Z) (l1) (((@rev Z) (l2))))) ”
  &&  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "l1")) # Ptr  |-> ql1)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "l2")) # Ptr  |-> ql2)
  **  (sll ql1 l1 )
  **  (sll ql2 l2 )
) \/
(
forall (x: Z) (l: (@list Z)) (q: Z) ,
  (store_queue q ((@cons Z) (x) (l)) )
|--
  EX (ql1: Z)  (ql2: Z)  (l1: (@list Z))  (l2: (@list Z)) ,
  “ (((@cons Z) (x) (l)) = ((@app Z) (l1) (((@rev Z) (l2))))) ”
  &&  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "l1")) # Ptr  |-> ql1)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "l2")) # Ptr  |-> ql2)
  **  (sll ql1 l1 )
  **  (sll ql2 l2 )
).

Definition dequeue_entail_wit_2 :=
(
forall (x: Z) (l: (@list Z)) (q: Z) (ql1: Z) (l1: (@list Z)) (l2: (@list Z)) (retval: Z)  (PreH1 : (ql1 = 0)) (PreH2 : (((@cons Z) (x) (l)) = ((@app Z) (l1) (((@rev Z) (l2)))))),
  (sll retval ((@rev Z) (l2)) )
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "l1")) # Ptr  |-> retval)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "l2")) # Ptr  |-> 0)
  **  (sll ql1 l1 )
|--
  EX (rev_l2: (@list Z))  (ql1_2: Z) ,
  “ (((@cons Z) (x) (l)) = rev_l2) ”
  &&  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "l1")) # Ptr  |-> ql1_2)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "l2")) # Ptr  |-> 0)
  **  (sll ql1_2 rev_l2 )
) \/
(
forall (x: Z) (l: (@list Z)) (ql1: Z) (l1: (@list Z)) (l2: (@list Z))  (PreH1 : (ql1 = 0)) (PreH2 : (((@cons Z) (x) (l)) = ((@app Z) (l1) (((@rev Z) (l2)))))),
  (sll ql1 l1 )
|--
  “ (((@rev Z) (l2)) = ((@cons Z) (x) (l))) ”
  &&  emp
).

Definition dequeue_entail_wit_2_split_goal_1 :=
forall (x: Z) (l: (@list Z)) (ql1: Z) (l1: (@list Z)) (l2: (@list Z))  (PreH1 : (ql1 = 0)) (PreH2 : (((@cons Z) (x) (l)) = ((@app Z) (l1) (((@rev Z) (l2)))))),
  (sll ql1 l1 )
|--
  “ (((@rev Z) (l2)) = ((@cons Z) (x) (l))) ”
.

Definition dequeue_entail_wit_2_split_goal_spatial :=
forall (x: Z) (l: (@list Z)) (ql1: Z) (l1: (@list Z)) (l2: (@list Z))  (PreH1 : (ql1 = 0)) (PreH2 : (((@cons Z) (x) (l)) = ((@app Z) (l1) (((@rev Z) (l2)))))),
  (sll ql1 l1 )
|--
  TT && emp 
.

Definition dequeue_entail_wit_3 :=
(
forall (x: Z) (l: (@list Z)) (q: Z) (ql1: Z) (ql2: Z) (l1: (@list Z)) (l2: (@list Z))  (PreH1 : (ql1 <> 0)) (PreH2 : (((@cons Z) (x) (l)) = ((@app Z) (l1) (((@rev Z) (l2)))))),
  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "l1")) # Ptr  |-> ql1)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "l2")) # Ptr  |-> ql2)
  **  (sll ql1 l1 )
  **  (sll ql2 l2 )
|--
  EX (ql1_2: Z)  (ql2_2: Z)  (l1_tail: (@list Z))  (l2_2: (@list Z)) ,
  “ (ql1_2 <> 0) ”
  &&  “ (((@cons Z) (x) (l)) = ((@app Z) (((@cons Z) (x) (l1_tail))) (((@rev Z) (l2_2))))) ”
  &&  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "l1")) # Ptr  |-> ql1_2)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "l2")) # Ptr  |-> ql2_2)
  **  (sll ql1_2 ((@cons Z) (x) (l1_tail)) )
  **  (sll ql2_2 l2_2 )
) \/
(
forall (x: Z) (l: (@list Z)) (ql1: Z) (l1: (@list Z)) (l2: (@list Z))  (PreH1 : (ql1 <> 0)) (PreH2 : (((@cons Z) (x) (l)) = ((@app Z) (l1) (((@rev Z) (l2)))))),
  TT && emp 
|--
  EX (l1_tail: (@list Z)) ,
  “ (l1 = ((@cons Z) (x) (l1_tail))) ”
  &&  “ (((@cons Z) (x) (l)) = ((@app Z) (((@cons Z) (x) (l1_tail))) (((@rev Z) (l2))))) ”
  &&  emp
).

Definition dequeue_entail_wit_4_1 :=
(
forall (x: Z) (l: (@list Z)) (q: Z) (rev_l2: (@list Z)) (ql1: Z)  (PreH1 : (((@cons Z) (x) (l)) = rev_l2)),
  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "l1")) # Ptr  |-> ql1)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "l2")) # Ptr  |-> 0)
  **  (sll ql1 rev_l2 )
|--
  EX (ql1_2: Z)  (ql2: Z)  (l1_tail: (@list Z))  (l2: (@list Z)) ,
  “ (((@cons Z) (x) (l)) = ((@app Z) (((@cons Z) (x) (l1_tail))) (((@rev Z) (l2))))) ”
  &&  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "l1")) # Ptr  |-> ql1_2)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "l2")) # Ptr  |-> ql2)
  **  (sll ql1_2 ((@cons Z) (x) (l1_tail)) )
  **  (sll ql2 l2 )
) \/
(
forall (x: Z) (l: (@list Z)) (rev_l2: (@list Z))  (PreH1 : (((@cons Z) (x) (l)) = rev_l2)),
  TT && emp 
|--
  “ (rev_l2 = ((@app Z) (rev_l2) (((@rev Z) ((@nil Z)))))) ”
  &&  emp
).

Definition dequeue_entail_wit_4_1_split_goal_1 :=
forall (x: Z) (l: (@list Z)) (rev_l2: (@list Z))  (PreH1 : (((@cons Z) (x) (l)) = rev_l2)),
  (rev_l2 = ((@app Z) (rev_l2) (((@rev Z) ((@nil Z))))))
.

Definition dequeue_entail_wit_4_2 :=
forall (x: Z) (l: (@list Z)) (q: Z) (ql1: Z) (ql2: Z) (l1_tail: (@list Z)) (l2: (@list Z))  (PreH1 : (ql1 <> 0)) (PreH2 : (((@cons Z) (x) (l)) = ((@app Z) (((@cons Z) (x) (l1_tail))) (((@rev Z) (l2)))))),
  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "l1")) # Ptr  |-> ql1)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "l2")) # Ptr  |-> ql2)
  **  (sll ql1 ((@cons Z) (x) (l1_tail)) )
  **  (sll ql2 l2 )
|--
  EX (ql1_2: Z)  (ql2_2: Z)  (l1_tail_2: (@list Z))  (l2_2: (@list Z)) ,
  “ (((@cons Z) (x) (l)) = ((@app Z) (((@cons Z) (x) (l1_tail_2))) (((@rev Z) (l2_2))))) ”
  &&  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "l1")) # Ptr  |-> ql1_2)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "l2")) # Ptr  |-> ql2_2)
  **  (sll ql1_2 ((@cons Z) (x) (l1_tail_2)) )
  **  (sll ql2_2 l2_2 )
.

Definition dequeue_return_wit_1 :=
(
forall (x: Z) (l: (@list Z)) (q: Z) (ql2: Z) (l1_tail: (@list Z)) (l2: (@list Z)) (p_v: Z)  (PreH1 : (((@cons Z) (x) (l)) = ((@app Z) (((@cons Z) (x) (l1_tail))) (((@rev Z) (l2)))))),
  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "l1")) # Ptr  |-> p_v)
  **  (sll p_v l1_tail )
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "l2")) # Ptr  |-> ql2)
  **  (sll ql2 l2 )
|--
  “ (x = x) ”
  &&  (store_queue q l )
) \/
(
forall (x: Z) (l: (@list Z)) (q: Z) (ql2: Z) (l1_tail: (@list Z)) (l2: (@list Z)) (p_v: Z)  (PreH1 : (((@cons Z) (x) (l)) = ((@app Z) (((@cons Z) (x) (l1_tail))) (((@rev Z) (l2)))))),
  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "l1")) # Ptr  |-> p_v)
  **  (sll p_v l1_tail )
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "l2")) # Ptr  |-> ql2)
  **  (sll ql2 l2 )
|--
  (store_queue q l )
).

Definition dequeue_return_wit_1_split_goal_spatial :=
forall (x: Z) (l: (@list Z)) (q: Z) (ql2: Z) (l1_tail: (@list Z)) (l2: (@list Z)) (p_v: Z)  (PreH1 : (((@cons Z) (x) (l)) = ((@app Z) (((@cons Z) (x) (l1_tail))) (((@rev Z) (l2)))))),
  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "l1")) # Ptr  |-> p_v)
  **  (sll p_v l1_tail )
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "l2")) # Ptr  |-> ql2)
  **  (sll ql2 l2 )
|--
  (store_queue q l )
.

Definition dequeue_partial_solve_wit_1 :=
forall (x: Z) (l: (@list Z)) (q: Z) (ql1: Z) (ql2: Z) (l1: (@list Z)) (l2: (@list Z))  (PreH1 : (ql1 = 0)) (PreH2 : (((@cons Z) (x) (l)) = ((@app Z) (l1) (((@rev Z) (l2)))))),
  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "l1")) # Ptr  |-> ql1)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "l2")) # Ptr  |-> ql2)
  **  (sll ql1 l1 )
  **  (sll ql2 l2 )
|--
  “ (ql1 = 0) ”
  &&  “ (((@cons Z) (x) (l)) = ((@app Z) (l1) (((@rev Z) (l2))))) ”
  &&  (sll ql2 l2 )
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "l1")) # Ptr  |-> ql1)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "l2")) # Ptr  |-> ql2)
  **  (sll ql1 l1 )
.

Definition dequeue_partial_solve_wit_2 :=
forall (x: Z) (l: (@list Z)) (q: Z) (ql1: Z) (ql2: Z) (l1_tail: (@list Z)) (l2: (@list Z))  (PreH1 : (((@cons Z) (x) (l)) = ((@app Z) (((@cons Z) (x) (l1_tail))) (((@rev Z) (l2)))))),
  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "l1")) # Ptr  |-> ql1)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "l2")) # Ptr  |-> ql2)
  **  (sll ql1 ((@cons Z) (x) (l1_tail)) )
  **  (sll ql2 l2 )
|--
  “ (((@cons Z) (x) (l)) = ((@app Z) (((@cons Z) (x) (l1_tail))) (((@rev Z) (l2))))) ”
  &&  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "l1")) # Ptr  |-> ql1)
  **  (sll ql1 ((@cons Z) (x) (l1_tail)) )
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "l2")) # Ptr  |-> ql2)
  **  (sll ql2 l2 )
.

Module Type VC_Correct.

Include sll_Strategy_Correct.
Include functional_queue_Strategy_Correct.

Axiom proof_of_push_return_wit_1 : push_return_wit_1.
Axiom proof_of_push_partial_solve_wit_1 : push_partial_solve_wit_1.
Axiom proof_of_pop_return_wit_1 : pop_return_wit_1.
Axiom proof_of_pop_partial_solve_wit_1 : pop_partial_solve_wit_1.
Axiom proof_of_pop_partial_solve_wit_2 : pop_partial_solve_wit_2.
Axiom proof_of_enqueue_entail_wit_1 : enqueue_entail_wit_1.
Axiom proof_of_enqueue_return_wit_1 : enqueue_return_wit_1.
Axiom proof_of_enqueue_partial_solve_wit_1 : enqueue_partial_solve_wit_1.
Axiom proof_of_dequeue_safety_wit_1 : dequeue_safety_wit_1.
Axiom proof_of_dequeue_safety_wit_2 : dequeue_safety_wit_2.
Axiom proof_of_dequeue_entail_wit_1 : dequeue_entail_wit_1.
Axiom proof_of_dequeue_entail_wit_2 : dequeue_entail_wit_2.
Axiom proof_of_dequeue_entail_wit_3 : dequeue_entail_wit_3.
Axiom proof_of_dequeue_entail_wit_4_1 : dequeue_entail_wit_4_1.
Axiom proof_of_dequeue_entail_wit_4_2 : dequeue_entail_wit_4_2.
Axiom proof_of_dequeue_return_wit_1 : dequeue_return_wit_1.
Axiom proof_of_dequeue_partial_solve_wit_1 : dequeue_partial_solve_wit_1.
Axiom proof_of_dequeue_partial_solve_wit_2 : dequeue_partial_solve_wit_2.

End VC_Correct.
