From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.QCP_demos_human Require Import functional_queue_c_program.
From SimpleC.EE.QCP_demos_human Require Import sll_strategy_goal.
From SimpleC.EE.QCP_demos_human Require Import sll_strategy_proof.
From SimpleC.EE.QCP_demos_human Require Import functional_queue_strategy_goal.
From SimpleC.EE.QCP_demos_human Require Import functional_queue_strategy_proof.
From SimpleC.EE.QCP_demos_human Require Import functional_queue_c_program_spec.
Import functional_queue_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_human.sll_lib.
Require Import SimpleC.EE.QCP_demos_human.functional_queue_lib.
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

Definition enqueue_return_wit_1 :=
(
forall (l: (@list Z)) (q: Z) (x: Z) (l1: (@list Z)) (l2: (@list Z)) (q_l1: Z) (p_v: Z)  (PreH1 : (l = ((@app Z) (l1) (((@rev Z) (l2)))))),
  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "l2")) # Ptr  |-> p_v)
  **  (sll p_v ((@cons Z) (x) (l2)) )
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "l1")) # Ptr  |-> q_l1)
  **  (sll q_l1 l1 )
|--
  (store_queue q ((@app Z) (l) (((@cons Z) (x) ((@nil Z))))) )
) \/
(
forall (l: (@list Z)) (q: Z) (x: Z) (l1: (@list Z)) (l2: (@list Z)) (q_l1: Z) (p_v: Z) (y: Z)  (PreH1 : (x <= INT_MAX)) (PreH2 : (x >= INT_MIN)) (PreH3 : (l = ((@app Z) (l1) (((@rev Z) (l2)))))),
  (sll y l2 )
  **  ((&(((RE_const (p_v) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> y)
  **  ((&(((RE_const (p_v) (FET_struct "list"))) ->ₛ "data")) # Int  |-> x)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "l2")) # Ptr  |-> p_v)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "l1")) # Ptr  |-> q_l1)
  **  (sll q_l1 l1 )
|--
  (store_queue q ((@app Z) (l) (((@cons Z) (x) ((@nil Z))))) )
).

Definition enqueue_return_wit_1_split_goal_spatial :=
forall (l: (@list Z)) (q: Z) (x: Z) (l1: (@list Z)) (l2: (@list Z)) (q_l1: Z) (p_v: Z) (y: Z)  (PreH1 : (x <= INT_MAX)) (PreH2 : (x >= INT_MIN)) (PreH3 : (l = ((@app Z) (l1) (((@rev Z) (l2)))))),
  (sll y l2 )
  **  ((&(((RE_const (p_v) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> y)
  **  ((&(((RE_const (p_v) (FET_struct "list"))) ->ₛ "data")) # Int  |-> x)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "l2")) # Ptr  |-> p_v)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "l1")) # Ptr  |-> q_l1)
  **  (sll q_l1 l1 )
|--
  (store_queue q ((@app Z) (l) (((@cons Z) (x) ((@nil Z))))) )
.

Definition enqueue_partial_solve_wit_1 :=
forall (l: (@list Z)) (q: Z) ,
  (store_queue q l )
|--
  (store_queue q l )
.

Definition enqueue_partial_solve_wit_2 :=
forall (l: (@list Z)) (q: Z) (l1: (@list Z)) (l2: (@list Z)) (q_l1: Z) (q_l2: Z)  (PreH1 : (l = ((@app Z) (l1) (((@rev Z) (l2)))))),
  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "l1")) # Ptr  |-> q_l1)
  **  (sll q_l1 l1 )
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "l2")) # Ptr  |-> q_l2)
  **  (sll q_l2 l2 )
|--
  “ (l = ((@app Z) (l1) (((@rev Z) (l2))))) ”
  &&  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "l2")) # Ptr  |-> q_l2)
  **  (sll q_l2 l2 )
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "l1")) # Ptr  |-> q_l1)
  **  (sll q_l1 l1 )
.

Definition enqueue_which_implies_wit_1 :=
(
forall (l: (@list Z)) (q: Z) ,
  (store_queue q l )
|--
  EX (l1: (@list Z))  (l2: (@list Z))  (q_l1: Z)  (q_l2: Z) ,
  “ (l = ((@app Z) (l1) (((@rev Z) (l2))))) ”
  &&  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "l1")) # Ptr  |-> q_l1)
  **  (sll q_l1 l1 )
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "l2")) # Ptr  |-> q_l2)
  **  (sll q_l2 l2 )
) \/
(
forall (l: (@list Z)) (q: Z) ,
  (store_queue q l )
|--
  EX (l1: (@list Z))  (l2: (@list Z))  (q_l1: Z)  (q_l2: Z) ,
  “ (l = ((@app Z) (l1) (((@rev Z) (l2))))) ”
  &&  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "l1")) # Ptr  |-> q_l1)
  **  (sll q_l1 l1 )
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "l2")) # Ptr  |-> q_l2)
  **  (sll q_l2 l2 )
).

(*----- Function dequeue -----*)

Definition dequeue_safety_wit_1 :=
forall (x: Z) (l: (@list Z)) (q: Z) (l1: (@list Z)) (l2: (@list Z)) (q_l1: Z) (q_l2: Z)  (PreH1 : (((@cons Z) (x) (l)) = ((@app Z) (l1) (((@rev Z) (l2)))))),
  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "l1")) # Ptr  |-> q_l1)
  **  (sll q_l1 l1 )
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "l2")) # Ptr  |-> q_l2)
  **  (sll q_l2 l2 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition dequeue_safety_wit_2 :=
forall (x: Z) (l: (@list Z)) (q: Z) (l1: (@list Z)) (l2: (@list Z)) (q_l1: Z) (q_l2: Z) (retval: Z)  (PreH1 : (q_l1 = 0)) (PreH2 : (((@cons Z) (x) (l)) = ((@app Z) (l1) (((@rev Z) (l2)))))),
  (sll retval ((@rev Z) (l2)) )
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "l1")) # Ptr  |-> retval)
  **  (sll q_l1 l1 )
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "l2")) # Ptr  |-> q_l2)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition dequeue_return_wit_1 :=
(
forall (x: Z) (l: (@list Z)) (q: Z) (l1: (@list Z)) (l2: (@list Z)) (q_l1: Z) (p_v: Z)  (PreH1 : (q_l1 = 0)) (PreH2 : (((@cons Z) (x) (l)) = ((@app Z) (l1) (((@rev Z) (l2)))))),
  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "l1")) # Ptr  |-> p_v)
  **  (sll p_v l )
  **  (sll q_l1 l1 )
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "l2")) # Ptr  |-> 0)
|--
  “ (x = x) ”
  &&  (store_queue q l )
) \/
(
forall (x: Z) (l: (@list Z)) (q: Z) (l1: (@list Z)) (l2: (@list Z)) (q_l1: Z) (p_v: Z)  (PreH1 : (q_l1 = 0)) (PreH2 : (((@cons Z) (x) (l)) = ((@app Z) (l1) (((@rev Z) (l2)))))),
  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "l1")) # Ptr  |-> p_v)
  **  (sll p_v l )
  **  (sll q_l1 l1 )
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "l2")) # Ptr  |-> 0)
|--
  (store_queue q l )
).

Definition dequeue_return_wit_1_split_goal_spatial :=
forall (x: Z) (l: (@list Z)) (q: Z) (l1: (@list Z)) (l2: (@list Z)) (q_l1: Z) (p_v: Z)  (PreH1 : (q_l1 = 0)) (PreH2 : (((@cons Z) (x) (l)) = ((@app Z) (l1) (((@rev Z) (l2)))))),
  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "l1")) # Ptr  |-> p_v)
  **  (sll p_v l )
  **  (sll q_l1 l1 )
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "l2")) # Ptr  |-> 0)
|--
  (store_queue q l )
.

Definition dequeue_return_wit_2 :=
(
forall (x: Z) (l: (@list Z)) (q: Z) (l1: (@list Z)) (l2: (@list Z)) (q_l1: Z) (q_l2: Z) (z: Z) (l1_tail: (@list Z)) (p_v: Z)  (PreH1 : (l1 = ((@cons Z) (z) (l1_tail)))) (PreH2 : (q_l1 <> 0)) (PreH3 : (((@cons Z) (x) (l)) = ((@app Z) (l1) (((@rev Z) (l2)))))),
  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "l1")) # Ptr  |-> p_v)
  **  (sll p_v l1_tail )
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "l2")) # Ptr  |-> q_l2)
  **  (sll q_l2 l2 )
|--
  “ (z = x) ”
  &&  (store_queue q l )
) \/
(
forall (x: Z) (l: (@list Z)) (q: Z) (l1: (@list Z)) (l2: (@list Z)) (q_l1: Z) (q_l2: Z) (z: Z) (l1_tail: (@list Z)) (p_v: Z)  (PreH1 : (l1 = ((@cons Z) (z) (l1_tail)))) (PreH2 : (q_l1 <> 0)) (PreH3 : (((@cons Z) (x) (l)) = ((@app Z) (l1) (((@rev Z) (l2)))))),
  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "l1")) # Ptr  |-> p_v)
  **  (sll p_v l1_tail )
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "l2")) # Ptr  |-> q_l2)
  **  (sll q_l2 l2 )
|--
  “ (z = x) ”
  &&  (store_queue q l )
).

Definition dequeue_return_wit_2_split_goal_1 :=
forall (x: Z) (l: (@list Z)) (q: Z) (l1: (@list Z)) (l2: (@list Z)) (q_l1: Z) (q_l2: Z) (z: Z) (l1_tail: (@list Z)) (p_v: Z)  (PreH1 : (l1 = ((@cons Z) (z) (l1_tail)))) (PreH2 : (q_l1 <> 0)) (PreH3 : (((@cons Z) (x) (l)) = ((@app Z) (l1) (((@rev Z) (l2)))))),
  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "l1")) # Ptr  |-> p_v)
  **  (sll p_v l1_tail )
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "l2")) # Ptr  |-> q_l2)
  **  (sll q_l2 l2 )
|--
  “ (z = x) ”
.

Definition dequeue_return_wit_2_split_goal_spatial :=
forall (x: Z) (l: (@list Z)) (q: Z) (l1: (@list Z)) (l2: (@list Z)) (q_l1: Z) (q_l2: Z) (z: Z) (l1_tail: (@list Z)) (p_v: Z)  (PreH1 : (l1 = ((@cons Z) (z) (l1_tail)))) (PreH2 : (q_l1 <> 0)) (PreH3 : (((@cons Z) (x) (l)) = ((@app Z) (l1) (((@rev Z) (l2)))))),
  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "l1")) # Ptr  |-> p_v)
  **  (sll p_v l1_tail )
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "l2")) # Ptr  |-> q_l2)
  **  (sll q_l2 l2 )
|--
  (store_queue q l )
.

Definition dequeue_partial_solve_wit_1 :=
forall (x: Z) (l: (@list Z)) (q: Z) ,
  (store_queue q ((@cons Z) (x) (l)) )
|--
  (store_queue q ((@cons Z) (x) (l)) )
.

Definition dequeue_partial_solve_wit_2 :=
forall (x: Z) (l: (@list Z)) (q: Z) (l1: (@list Z)) (l2: (@list Z)) (q_l1: Z) (q_l2: Z)  (PreH1 : (q_l1 = 0)) (PreH2 : (((@cons Z) (x) (l)) = ((@app Z) (l1) (((@rev Z) (l2)))))),
  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "l1")) # Ptr  |-> q_l1)
  **  (sll q_l1 l1 )
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "l2")) # Ptr  |-> q_l2)
  **  (sll q_l2 l2 )
|--
  “ (q_l1 = 0) ”
  &&  “ (((@cons Z) (x) (l)) = ((@app Z) (l1) (((@rev Z) (l2))))) ”
  &&  (sll q_l2 l2 )
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "l1")) # Ptr  |-> q_l1)
  **  (sll q_l1 l1 )
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "l2")) # Ptr  |-> q_l2)
.

Definition dequeue_partial_solve_wit_3_pure :=
(
forall (x: Z) (l: (@list Z)) (q: Z) (l1: (@list Z)) (l2: (@list Z)) (q_l1: Z) (retval: Z)  (PreH1 : (q_l1 = 0)) (PreH2 : (((@cons Z) (x) (l)) = ((@app Z) (l1) (((@rev Z) (l2)))))),
  (sll retval ((@rev Z) (l2)) )
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "l1")) # Ptr  |-> retval)
  **  (sll q_l1 l1 )
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "l2")) # Ptr  |-> 0)
|--
  “ (((@rev Z) (l2)) = ((@cons Z) (x) (l))) ”
) \/
(
forall (x: Z) (l: (@list Z)) (q: Z) (l1: (@list Z)) (l2: (@list Z)) (q_l1: Z) (retval: Z)  (PreH1 : (q_l1 = 0)) (PreH2 : (((@cons Z) (x) (l)) = ((@app Z) (l1) (((@rev Z) (l2)))))),
  (sll retval ((@rev Z) (l2)) )
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "l1")) # Ptr  |-> retval)
  **  (sll q_l1 l1 )
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "l2")) # Ptr  |-> 0)
|--
  “ (((@rev Z) (l2)) = ((@cons Z) (x) (l))) ”
).

Definition dequeue_partial_solve_wit_3_pure_split_goal_1 :=
forall (x: Z) (l: (@list Z)) (q: Z) (l1: (@list Z)) (l2: (@list Z)) (q_l1: Z) (retval: Z)  (PreH1 : (q_l1 = 0)) (PreH2 : (((@cons Z) (x) (l)) = ((@app Z) (l1) (((@rev Z) (l2)))))),
  (sll retval ((@rev Z) (l2)) )
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "l1")) # Ptr  |-> retval)
  **  (sll q_l1 l1 )
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "l2")) # Ptr  |-> 0)
|--
  “ (((@rev Z) (l2)) = ((@cons Z) (x) (l))) ”
.

Definition dequeue_partial_solve_wit_3_aux :=
forall (x: Z) (l: (@list Z)) (q: Z) (l1: (@list Z)) (l2: (@list Z)) (q_l1: Z) (retval: Z)  (PreH1 : (q_l1 = 0)) (PreH2 : (((@cons Z) (x) (l)) = ((@app Z) (l1) (((@rev Z) (l2)))))),
  (sll retval ((@rev Z) (l2)) )
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "l1")) # Ptr  |-> retval)
  **  (sll q_l1 l1 )
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "l2")) # Ptr  |-> 0)
|--
  “ (((@cons Z) (x) (l)) = ((@cons Z) (x) (l))) ”
  &&  “ (q_l1 = 0) ”
  &&  “ (((@cons Z) (x) (l)) = ((@app Z) (l1) (((@rev Z) (l2))))) ”
  &&  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "l1")) # Ptr  |-> retval)
  **  (sll retval ((@cons Z) (x) (l)) )
  **  (sll q_l1 l1 )
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "l2")) # Ptr  |-> 0)
.

Definition dequeue_partial_solve_wit_3 := dequeue_partial_solve_wit_3_pure -> dequeue_partial_solve_wit_3_aux.

Definition dequeue_partial_solve_wit_4 :=
forall (x: Z) (l: (@list Z)) (q: Z) (l1: (@list Z)) (l2: (@list Z)) (q_l1: Z) (q_l2: Z)  (PreH1 : (q_l1 <> 0)) (PreH2 : (((@cons Z) (x) (l)) = ((@app Z) (l1) (((@rev Z) (l2)))))),
  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "l1")) # Ptr  |-> q_l1)
  **  (sll q_l1 l1 )
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "l2")) # Ptr  |-> q_l2)
  **  (sll q_l2 l2 )
|--
  “ (q_l1 <> 0) ”
  &&  “ (q_l1 <> 0) ”
  &&  “ (((@cons Z) (x) (l)) = ((@app Z) (l1) (((@rev Z) (l2))))) ”
  &&  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "l1")) # Ptr  |-> q_l1)
  **  (sll q_l1 l1 )
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "l2")) # Ptr  |-> q_l2)
  **  (sll q_l2 l2 )
.

Definition dequeue_partial_solve_wit_5 :=
forall (x: Z) (l: (@list Z)) (q: Z) (l1: (@list Z)) (l2: (@list Z)) (q_l1: Z) (retval: Z)  (PreH1 : (q_l1 = 0)) (PreH2 : (((@cons Z) (x) (l)) = ((@app Z) (l1) (((@rev Z) (l2)))))),
  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "l1")) # Ptr  |-> retval)
  **  (sll retval ((@cons Z) (x) (l)) )
  **  (sll q_l1 l1 )
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "l2")) # Ptr  |-> 0)
|--
  “ (q_l1 = 0) ”
  &&  “ (((@cons Z) (x) (l)) = ((@app Z) (l1) (((@rev Z) (l2))))) ”
  &&  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "l1")) # Ptr  |-> retval)
  **  (sll retval ((@cons Z) (x) (l)) )
  **  (sll q_l1 l1 )
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "l2")) # Ptr  |-> 0)
.

Definition dequeue_partial_solve_wit_6 :=
forall (x: Z) (l: (@list Z)) (q: Z) (l1: (@list Z)) (l2: (@list Z)) (q_l1: Z) (q_l2: Z) (z: Z) (l1_tail: (@list Z))  (PreH1 : (l1 = ((@cons Z) (z) (l1_tail)))) (PreH2 : (q_l1 <> 0)) (PreH3 : (((@cons Z) (x) (l)) = ((@app Z) (l1) (((@rev Z) (l2)))))),
  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "l1")) # Ptr  |-> q_l1)
  **  (sll q_l1 ((@cons Z) (z) (l1_tail)) )
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "l2")) # Ptr  |-> q_l2)
  **  (sll q_l2 l2 )
|--
  “ (l1 = ((@cons Z) (z) (l1_tail))) ”
  &&  “ (q_l1 <> 0) ”
  &&  “ (((@cons Z) (x) (l)) = ((@app Z) (l1) (((@rev Z) (l2))))) ”
  &&  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "l1")) # Ptr  |-> q_l1)
  **  (sll q_l1 ((@cons Z) (z) (l1_tail)) )
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "l2")) # Ptr  |-> q_l2)
  **  (sll q_l2 l2 )
.

Definition dequeue_which_implies_wit_1 :=
(
forall (x: Z) (l: (@list Z)) (q: Z) ,
  (store_queue q ((@cons Z) (x) (l)) )
|--
  EX (l1: (@list Z))  (l2: (@list Z))  (q_l1: Z)  (q_l2: Z) ,
  “ (((@cons Z) (x) (l)) = ((@app Z) (l1) (((@rev Z) (l2))))) ”
  &&  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "l1")) # Ptr  |-> q_l1)
  **  (sll q_l1 l1 )
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "l2")) # Ptr  |-> q_l2)
  **  (sll q_l2 l2 )
) \/
(
forall (x: Z) (l: (@list Z)) (q: Z) ,
  (store_queue q ((@cons Z) (x) (l)) )
|--
  EX (l1: (@list Z))  (l2: (@list Z))  (q_l1: Z)  (q_l2: Z) ,
  “ (((@cons Z) (x) (l)) = ((@app Z) (l1) (((@rev Z) (l2))))) ”
  &&  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "l1")) # Ptr  |-> q_l1)
  **  (sll q_l1 l1 )
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "l2")) # Ptr  |-> q_l2)
  **  (sll q_l2 l2 )
).

Definition dequeue_which_implies_wit_2 :=
forall (x: Z) (l: (@list Z)) (q: Z) (q_l1: Z) (rev_l2: (@list Z))  (PreH1 : (((@cons Z) (x) (l)) = rev_l2)),
  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "l1")) # Ptr  |-> q_l1)
  **  (sll q_l1 rev_l2 )
|--
  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "l1")) # Ptr  |-> q_l1)
  **  (sll q_l1 ((@cons Z) (x) (l)) )
.

Definition dequeue_which_implies_wit_3 :=
(
forall (l1: (@list Z)) (q: Z) (q_l1: Z)  (PreH1 : (q_l1 <> 0)),
  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "l1")) # Ptr  |-> q_l1)
  **  (sll q_l1 l1 )
|--
  EX (z: Z)  (l1_tail: (@list Z)) ,
  “ (l1 = ((@cons Z) (z) (l1_tail))) ”
  &&  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "l1")) # Ptr  |-> q_l1)
  **  (sll q_l1 ((@cons Z) (z) (l1_tail)) )
) \/
(
forall (l1: (@list Z)) (q_l1: Z)  (PreH1 : (q_l1 <> 0)),
  TT && emp 
|--
  EX (z: Z)  (l1_tail: (@list Z)) ,
  “ (l1 = ((@cons Z) (z) (l1_tail))) ”
  &&  “ (l1 = ((@cons Z) (z) (l1_tail))) ”
  &&  emp
).

Module Type VC_Correct.

Include sll_Strategy_Correct.
Include functional_queue_Strategy_Correct.

Axiom proof_of_push_return_wit_1 : push_return_wit_1.
Axiom proof_of_push_partial_solve_wit_1 : push_partial_solve_wit_1.
Axiom proof_of_pop_return_wit_1 : pop_return_wit_1.
Axiom proof_of_pop_partial_solve_wit_1 : pop_partial_solve_wit_1.
Axiom proof_of_pop_partial_solve_wit_2 : pop_partial_solve_wit_2.
Axiom proof_of_enqueue_return_wit_1 : enqueue_return_wit_1.
Axiom proof_of_enqueue_partial_solve_wit_1 : enqueue_partial_solve_wit_1.
Axiom proof_of_enqueue_partial_solve_wit_2 : enqueue_partial_solve_wit_2.
Axiom proof_of_enqueue_which_implies_wit_1 : enqueue_which_implies_wit_1.
Axiom proof_of_dequeue_safety_wit_1 : dequeue_safety_wit_1.
Axiom proof_of_dequeue_safety_wit_2 : dequeue_safety_wit_2.
Axiom proof_of_dequeue_return_wit_1 : dequeue_return_wit_1.
Axiom proof_of_dequeue_return_wit_2 : dequeue_return_wit_2.
Axiom proof_of_dequeue_partial_solve_wit_1 : dequeue_partial_solve_wit_1.
Axiom proof_of_dequeue_partial_solve_wit_2 : dequeue_partial_solve_wit_2.
Axiom proof_of_dequeue_partial_solve_wit_3_pure : dequeue_partial_solve_wit_3_pure.
Axiom proof_of_dequeue_partial_solve_wit_3 : dequeue_partial_solve_wit_3.
Axiom proof_of_dequeue_partial_solve_wit_4 : dequeue_partial_solve_wit_4.
Axiom proof_of_dequeue_partial_solve_wit_5 : dequeue_partial_solve_wit_5.
Axiom proof_of_dequeue_partial_solve_wit_6 : dequeue_partial_solve_wit_6.
Axiom proof_of_dequeue_which_implies_wit_1 : dequeue_which_implies_wit_1.
Axiom proof_of_dequeue_which_implies_wit_2 : dequeue_which_implies_wit_2.
Axiom proof_of_dequeue_which_implies_wit_3 : dequeue_which_implies_wit_3.

End VC_Correct.
