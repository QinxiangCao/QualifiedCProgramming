From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.QCP_demos_human Require Import sll_queue_c_program.
From SimpleC.EE.QCP_demos_human Require Import sll_strategy_goal.
From SimpleC.EE.QCP_demos_human Require Import sll_strategy_proof.
From SimpleC.EE.QCP_demos_human Require Import sll_queue_strategy_goal.
From SimpleC.EE.QCP_demos_human Require Import sll_queue_strategy_proof.
From SimpleC.EE.QCP_demos_human Require Import sll_queue_c_program_spec.
Import sll_queue_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_human.sll_lib.
Require Import SimpleC.EE.QCP_demos_human.sll_queue_lib.
Local Open Scope sac_scope.

(*----- Function enqueue -----*)

Definition enqueue_return_wit_1 :=
(
forall (l: (@list Z)) (q: Z) (x: Z) (q_tail: Z) (q_head: Z) (retval: Z) (retval_next: Z) (retval_data: Z)  (PreH1 : (retval <> 0)) (PreH2 : (retval_next = 0)) (PreH3 : (retval_data = 0)) (PreH4 : (q_tail <> 0)),
  ((&(((RE_const (retval) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> retval_next)
  **  ((&(((RE_const (retval) (FET_struct "list"))) ->ₛ "data")) # Int  |-> retval_data)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "tail")) # Ptr  |-> retval)
  **  ((&(((RE_const (q_tail) (FET_struct "list"))) ->ₛ "data")) # Int  |-> x)
  **  ((&(((RE_const (q_tail) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> retval)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "head")) # Ptr  |-> q_head)
  **  (sllseg q_head q_tail l )
|--
  (store_queue q ((@app Z) (l) (((@cons Z) (x) ((@nil Z))))) )
) \/
(
forall (l: (@list Z)) (q: Z) (x: Z) (q_tail: Z) (q_head: Z) (retval: Z) (retval_next: Z) (retval_data: Z)  (PreH1 : (x <= INT_MAX)) (PreH2 : (retval_data <= INT_MAX)) (PreH3 : (x >= INT_MIN)) (PreH4 : (retval_data >= INT_MIN)) (PreH5 : (retval <> 0)) (PreH6 : (retval_next = 0)) (PreH7 : (retval_data = 0)) (PreH8 : (q_tail <> 0)),
  ((&(((RE_const (retval) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> retval_next)
  **  ((&(((RE_const (retval) (FET_struct "list"))) ->ₛ "data")) # Int  |-> retval_data)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "tail")) # Ptr  |-> retval)
  **  ((&(((RE_const (q_tail) (FET_struct "list"))) ->ₛ "data")) # Int  |-> x)
  **  ((&(((RE_const (q_tail) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> retval)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "head")) # Ptr  |-> q_head)
  **  (sllseg q_head q_tail l )
|--
  (store_queue q ((@app Z) (l) (((@cons Z) (x) ((@nil Z))))) )
).

Definition enqueue_return_wit_1_split_goal_spatial :=
forall (l: (@list Z)) (q: Z) (x: Z) (q_tail: Z) (q_head: Z) (retval: Z) (retval_next: Z) (retval_data: Z)  (PreH1 : (x <= INT_MAX)) (PreH2 : (retval_data <= INT_MAX)) (PreH3 : (x >= INT_MIN)) (PreH4 : (retval_data >= INT_MIN)) (PreH5 : (retval <> 0)) (PreH6 : (retval_next = 0)) (PreH7 : (retval_data = 0)) (PreH8 : (q_tail <> 0)),
  ((&(((RE_const (retval) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> retval_next)
  **  ((&(((RE_const (retval) (FET_struct "list"))) ->ₛ "data")) # Int  |-> retval_data)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "tail")) # Ptr  |-> retval)
  **  ((&(((RE_const (q_tail) (FET_struct "list"))) ->ₛ "data")) # Int  |-> x)
  **  ((&(((RE_const (q_tail) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> retval)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "head")) # Ptr  |-> q_head)
  **  (sllseg q_head q_tail l )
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
forall (l: (@list Z)) (q: Z) (u: Z) (v: Z) (q_tail: Z) (q_head: Z)  (PreH1 : (q_tail <> 0)),
  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "tail")) # Ptr  |-> q_tail)
  **  ((&(((RE_const (q_tail) (FET_struct "list"))) ->ₛ "data")) # Int  |-> u)
  **  ((&(((RE_const (q_tail) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> v)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "head")) # Ptr  |-> q_head)
  **  (sllseg q_head q_tail l )
|--
  “ (q_tail <> 0) ”
  &&  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "tail")) # Ptr  |-> q_tail)
  **  ((&(((RE_const (q_tail) (FET_struct "list"))) ->ₛ "data")) # Int  |-> u)
  **  ((&(((RE_const (q_tail) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> v)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "head")) # Ptr  |-> q_head)
  **  (sllseg q_head q_tail l )
.

Definition enqueue_which_implies_wit_1 :=
(
forall (l: (@list Z)) (q: Z) ,
  (store_queue q l )
|--
  EX (u: Z)  (v: Z)  (q_tail: Z)  (q_head: Z) ,
  “ (q_tail <> 0) ”
  &&  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "tail")) # Ptr  |-> q_tail)
  **  ((&(((RE_const (q_tail) (FET_struct "list"))) ->ₛ "data")) # Int  |-> u)
  **  ((&(((RE_const (q_tail) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> v)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "head")) # Ptr  |-> q_head)
  **  (sllseg q_head q_tail l )
) \/
(
forall (l: (@list Z)) (q: Z) ,
  (store_queue q l )
|--
  EX (u: Z)  (v: Z)  (q_tail: Z)  (q_head: Z) ,
  “ (q_tail <> 0) ”
  &&  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "tail")) # Ptr  |-> q_tail)
  **  ((&(((RE_const (q_tail) (FET_struct "list"))) ->ₛ "data")) # Int  |-> u)
  **  ((&(((RE_const (q_tail) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> v)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "head")) # Ptr  |-> q_head)
  **  (sllseg q_head q_tail l )
).

(*----- Function dequeue -----*)

Definition dequeue_return_wit_1 :=
(
forall (x: Z) (l: (@list Z)) (q: Z) (u: Z) (v: Z) (q_tail: Z) (q_head_next: Z)  (PreH1 : (q_tail <> 0)),
  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "tail")) # Ptr  |-> q_tail)
  **  ((&(((RE_const (q_tail) (FET_struct "list"))) ->ₛ "data")) # Int  |-> u)
  **  ((&(((RE_const (q_tail) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> v)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "head")) # Ptr  |-> q_head_next)
  **  (sllseg q_head_next q_tail l )
|--
  “ (x = x) ”
  &&  (store_queue q l )
) \/
(
forall (l: (@list Z)) (q: Z) (u: Z) (v: Z) (q_tail: Z) (q_head_next: Z)  (PreH1 : (u <= INT_MAX)) (PreH2 : (u >= INT_MIN)) (PreH3 : (q_tail <> 0)),
  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "tail")) # Ptr  |-> q_tail)
  **  ((&(((RE_const (q_tail) (FET_struct "list"))) ->ₛ "data")) # Int  |-> u)
  **  ((&(((RE_const (q_tail) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> v)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "head")) # Ptr  |-> q_head_next)
  **  (sllseg q_head_next q_tail l )
|--
  (store_queue q l )
).

Definition dequeue_return_wit_1_split_goal_spatial :=
forall (l: (@list Z)) (q: Z) (u: Z) (v: Z) (q_tail: Z) (q_head_next: Z)  (PreH1 : (u <= INT_MAX)) (PreH2 : (u >= INT_MIN)) (PreH3 : (q_tail <> 0)),
  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "tail")) # Ptr  |-> q_tail)
  **  ((&(((RE_const (q_tail) (FET_struct "list"))) ->ₛ "data")) # Int  |-> u)
  **  ((&(((RE_const (q_tail) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> v)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "head")) # Ptr  |-> q_head_next)
  **  (sllseg q_head_next q_tail l )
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
forall (x: Z) (l: (@list Z)) (q: Z) (u: Z) (v: Z) (q_tail: Z) (q_head: Z) (q_head_next: Z)  (PreH1 : (q_tail <> 0)),
  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "tail")) # Ptr  |-> q_tail)
  **  ((&(((RE_const (q_tail) (FET_struct "list"))) ->ₛ "data")) # Int  |-> u)
  **  ((&(((RE_const (q_tail) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> v)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "head")) # Ptr  |-> q_head_next)
  **  ((&(((RE_const (q_head) (FET_struct "list"))) ->ₛ "data")) # Int  |-> x)
  **  ((&(((RE_const (q_head) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> q_head_next)
  **  (sllseg q_head_next q_tail l )
|--
  “ (q_tail <> 0) ”
  &&  ((&(((RE_const (q_head) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> q_head_next)
  **  ((&(((RE_const (q_head) (FET_struct "list"))) ->ₛ "data")) # Int  |-> x)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "tail")) # Ptr  |-> q_tail)
  **  ((&(((RE_const (q_tail) (FET_struct "list"))) ->ₛ "data")) # Int  |-> u)
  **  ((&(((RE_const (q_tail) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> v)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "head")) # Ptr  |-> q_head_next)
  **  (sllseg q_head_next q_tail l )
.

Definition dequeue_which_implies_wit_1 :=
(
forall (x: Z) (l: (@list Z)) (q: Z) ,
  (store_queue q ((@cons Z) (x) (l)) )
|--
  EX (u: Z)  (v: Z)  (q_tail: Z)  (q_head: Z)  (q_head_next: Z) ,
  “ (q_tail <> 0) ”
  &&  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "tail")) # Ptr  |-> q_tail)
  **  ((&(((RE_const (q_tail) (FET_struct "list"))) ->ₛ "data")) # Int  |-> u)
  **  ((&(((RE_const (q_tail) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> v)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "head")) # Ptr  |-> q_head)
  **  ((&(((RE_const (q_head) (FET_struct "list"))) ->ₛ "data")) # Int  |-> x)
  **  ((&(((RE_const (q_head) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> q_head_next)
  **  (sllseg q_head_next q_tail l )
) \/
(
forall (x: Z) (l: (@list Z)) (q: Z) ,
  (store_queue q ((@cons Z) (x) (l)) )
|--
  EX (u: Z)  (v: Z)  (q_tail: Z)  (q_head: Z)  (q_head_next: Z) ,
  “ (q_tail <> 0) ”
  &&  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "tail")) # Ptr  |-> q_tail)
  **  ((&(((RE_const (q_tail) (FET_struct "list"))) ->ₛ "data")) # Int  |-> u)
  **  ((&(((RE_const (q_tail) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> v)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "head")) # Ptr  |-> q_head)
  **  ((&(((RE_const (q_head) (FET_struct "list"))) ->ₛ "data")) # Int  |-> x)
  **  ((&(((RE_const (q_head) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> q_head_next)
  **  (sllseg q_head_next q_tail l )
).

(*----- Function init_empty_queue -----*)

Definition init_empty_queue_return_wit_1 :=
(
forall (retval: Z) (retval_head: Z) (retval_tail: Z) (retval_2: Z) (retval_next: Z) (retval_data: Z)  (PreH1 : (retval_2 <> 0)) (PreH2 : (retval_next = 0)) (PreH3 : (retval_data = 0)) (PreH4 : (retval <> 0)) (PreH5 : (retval_head = 0)) (PreH6 : (retval_tail = 0)),
  ((&(((RE_const (retval_2) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> retval_next)
  **  ((&(((RE_const (retval_2) (FET_struct "list"))) ->ₛ "data")) # Int  |-> retval_data)
  **  ((&(((RE_const (retval) (FET_struct "queue"))) ->ₛ "head")) # Ptr  |-> retval_2)
  **  ((&(((RE_const (retval) (FET_struct "queue"))) ->ₛ "tail")) # Ptr  |-> retval_2)
|--
  (store_queue retval (@nil Z) )
) \/
(
forall (retval: Z) (retval_head: Z) (retval_tail: Z) (retval_2: Z) (retval_next: Z) (retval_data: Z)  (PreH1 : (retval_data <= INT_MAX)) (PreH2 : (retval_data >= INT_MIN)) (PreH3 : (retval_2 <> 0)) (PreH4 : (retval_next = 0)) (PreH5 : (retval_data = 0)) (PreH6 : (retval <> 0)) (PreH7 : (retval_head = 0)) (PreH8 : (retval_tail = 0)),
  ((&(((RE_const (retval_2) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> retval_next)
  **  ((&(((RE_const (retval_2) (FET_struct "list"))) ->ₛ "data")) # Int  |-> retval_data)
  **  ((&(((RE_const (retval) (FET_struct "queue"))) ->ₛ "head")) # Ptr  |-> retval_2)
  **  ((&(((RE_const (retval) (FET_struct "queue"))) ->ₛ "tail")) # Ptr  |-> retval_2)
|--
  (store_queue retval (@nil Z) )
).

Definition init_empty_queue_return_wit_1_split_goal_spatial :=
forall (retval: Z) (retval_head: Z) (retval_tail: Z) (retval_2: Z) (retval_next: Z) (retval_data: Z)  (PreH1 : (retval_data <= INT_MAX)) (PreH2 : (retval_data >= INT_MIN)) (PreH3 : (retval_2 <> 0)) (PreH4 : (retval_next = 0)) (PreH5 : (retval_data = 0)) (PreH6 : (retval <> 0)) (PreH7 : (retval_head = 0)) (PreH8 : (retval_tail = 0)),
  ((&(((RE_const (retval_2) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> retval_next)
  **  ((&(((RE_const (retval_2) (FET_struct "list"))) ->ₛ "data")) # Int  |-> retval_data)
  **  ((&(((RE_const (retval) (FET_struct "queue"))) ->ₛ "head")) # Ptr  |-> retval_2)
  **  ((&(((RE_const (retval) (FET_struct "queue"))) ->ₛ "tail")) # Ptr  |-> retval_2)
|--
  (store_queue retval (@nil Z) )
.

Definition init_empty_queue_partial_solve_wit_1 :=
  TT && emp 
|--
  TT && emp 
.

Definition init_empty_queue_partial_solve_wit_2 :=
forall (retval: Z) (retval_head: Z) (retval_tail: Z)  (PreH1 : (retval <> 0)) (PreH2 : (retval_head = 0)) (PreH3 : (retval_tail = 0)),
  ((&(((RE_const (retval) (FET_struct "queue"))) ->ₛ "head")) # Ptr  |-> retval_head)
  **  ((&(((RE_const (retval) (FET_struct "queue"))) ->ₛ "tail")) # Ptr  |-> retval_tail)
|--
  “ (retval <> 0) ”
  &&  “ (retval_head = 0) ”
  &&  “ (retval_tail = 0) ”
  &&  ((&(((RE_const (retval) (FET_struct "queue"))) ->ₛ "head")) # Ptr  |-> retval_head)
  **  ((&(((RE_const (retval) (FET_struct "queue"))) ->ₛ "tail")) # Ptr  |-> retval_tail)
.

Module Type VC_Correct.

Include sll_Strategy_Correct.
Include sll_queue_Strategy_Correct.

Axiom proof_of_enqueue_return_wit_1 : enqueue_return_wit_1.
Axiom proof_of_enqueue_partial_solve_wit_1 : enqueue_partial_solve_wit_1.
Axiom proof_of_enqueue_partial_solve_wit_2 : enqueue_partial_solve_wit_2.
Axiom proof_of_enqueue_which_implies_wit_1 : enqueue_which_implies_wit_1.
Axiom proof_of_dequeue_return_wit_1 : dequeue_return_wit_1.
Axiom proof_of_dequeue_partial_solve_wit_1 : dequeue_partial_solve_wit_1.
Axiom proof_of_dequeue_partial_solve_wit_2 : dequeue_partial_solve_wit_2.
Axiom proof_of_dequeue_which_implies_wit_1 : dequeue_which_implies_wit_1.
Axiom proof_of_init_empty_queue_return_wit_1 : init_empty_queue_return_wit_1.
Axiom proof_of_init_empty_queue_partial_solve_wit_1 : init_empty_queue_partial_solve_wit_1.
Axiom proof_of_init_empty_queue_partial_solve_wit_2 : init_empty_queue_partial_solve_wit_2.

End VC_Correct.
