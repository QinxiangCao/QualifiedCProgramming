From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.QCP_demos_LLM Require Import sll_queue_c_program.
From SimpleC.EE.QCP_demos_LLM Require Import sll_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import sll_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import sll_queue_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import sll_queue_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import sll_queue_c_program_spec.
Import sll_queue_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_LLM.sll_lib.
Require Import SimpleC.EE.QCP_demos_LLM.sll_queue_lib.
Local Open Scope sac_scope.

(*----- Function enqueue -----*)

Definition enqueue_entail_wit_1 :=
(
forall (l: (@list Z)) (q: Z) ,
  (store_queue q l )
|--
  EX (qhead: Z)  (qtail: Z)  (u: Z)  (v: Z) ,
  “ (qtail <> 0) ”
  &&  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "head")) # Ptr  |-> qhead)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "tail")) # Ptr  |-> qtail)
  **  ((&(((RE_const (qtail) (FET_struct "list"))) ->ₛ "data")) # Int  |-> u)
  **  ((&(((RE_const (qtail) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> v)
  **  (sllseg qhead qtail l )
) \/
(
forall (l: (@list Z)) (q: Z) ,
  (store_queue q l )
|--
  EX (qhead: Z)  (qtail: Z)  (u: Z)  (v: Z) ,
  “ (qtail <> 0) ”
  &&  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "head")) # Ptr  |-> qhead)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "tail")) # Ptr  |-> qtail)
  **  ((&(((RE_const (qtail) (FET_struct "list"))) ->ₛ "data")) # Int  |-> u)
  **  ((&(((RE_const (qtail) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> v)
  **  (sllseg qhead qtail l )
).

Definition enqueue_return_wit_1 :=
(
forall (l: (@list Z)) (q: Z) (x: Z) (qhead: Z) (qtail: Z) (retval: Z) (retval_next: Z) (retval_data: Z)  (PreH1 : (retval <> 0)) (PreH2 : (retval_next = 0)) (PreH3 : (retval_data = 0)) (PreH4 : (qtail <> 0)),
  ((&(((RE_const (retval) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> retval_next)
  **  ((&(((RE_const (retval) (FET_struct "list"))) ->ₛ "data")) # Int  |-> retval_data)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "head")) # Ptr  |-> qhead)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "tail")) # Ptr  |-> retval)
  **  ((&(((RE_const (qtail) (FET_struct "list"))) ->ₛ "data")) # Int  |-> x)
  **  ((&(((RE_const (qtail) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> retval)
  **  (sllseg qhead qtail l )
|--
  (store_queue q ((@app Z) (l) (((@cons Z) (x) ((@nil Z))))) )
) \/
(
forall (l: (@list Z)) (q: Z) (x: Z) (qhead: Z) (qtail: Z) (retval: Z) (retval_next: Z) (retval_data: Z)  (PreH1 : (x <= INT_MAX)) (PreH2 : (retval_data <= INT_MAX)) (PreH3 : (x >= INT_MIN)) (PreH4 : (retval_data >= INT_MIN)) (PreH5 : (retval <> 0)) (PreH6 : (retval_next = 0)) (PreH7 : (retval_data = 0)) (PreH8 : (qtail <> 0)),
  ((&(((RE_const (retval) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> retval_next)
  **  ((&(((RE_const (retval) (FET_struct "list"))) ->ₛ "data")) # Int  |-> retval_data)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "head")) # Ptr  |-> qhead)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "tail")) # Ptr  |-> retval)
  **  ((&(((RE_const (qtail) (FET_struct "list"))) ->ₛ "data")) # Int  |-> x)
  **  ((&(((RE_const (qtail) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> retval)
  **  (sllseg qhead qtail l )
|--
  (store_queue q ((@app Z) (l) (((@cons Z) (x) ((@nil Z))))) )
).

Definition enqueue_return_wit_1_split_goal_spatial :=
forall (l: (@list Z)) (q: Z) (x: Z) (qhead: Z) (qtail: Z) (retval: Z) (retval_next: Z) (retval_data: Z)  (PreH1 : (x <= INT_MAX)) (PreH2 : (retval_data <= INT_MAX)) (PreH3 : (x >= INT_MIN)) (PreH4 : (retval_data >= INT_MIN)) (PreH5 : (retval <> 0)) (PreH6 : (retval_next = 0)) (PreH7 : (retval_data = 0)) (PreH8 : (qtail <> 0)),
  ((&(((RE_const (retval) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> retval_next)
  **  ((&(((RE_const (retval) (FET_struct "list"))) ->ₛ "data")) # Int  |-> retval_data)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "head")) # Ptr  |-> qhead)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "tail")) # Ptr  |-> retval)
  **  ((&(((RE_const (qtail) (FET_struct "list"))) ->ₛ "data")) # Int  |-> x)
  **  ((&(((RE_const (qtail) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> retval)
  **  (sllseg qhead qtail l )
|--
  (store_queue q ((@app Z) (l) (((@cons Z) (x) ((@nil Z))))) )
.

Definition enqueue_partial_solve_wit_1 :=
forall (l: (@list Z)) (q: Z) (qhead: Z) (qtail: Z) (u: Z) (v: Z)  (PreH1 : (qtail <> 0)),
  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "head")) # Ptr  |-> qhead)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "tail")) # Ptr  |-> qtail)
  **  ((&(((RE_const (qtail) (FET_struct "list"))) ->ₛ "data")) # Int  |-> u)
  **  ((&(((RE_const (qtail) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> v)
  **  (sllseg qhead qtail l )
|--
  “ (qtail <> 0) ”
  &&  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "head")) # Ptr  |-> qhead)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "tail")) # Ptr  |-> qtail)
  **  ((&(((RE_const (qtail) (FET_struct "list"))) ->ₛ "data")) # Int  |-> u)
  **  ((&(((RE_const (qtail) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> v)
  **  (sllseg qhead qtail l )
.

(*----- Function dequeue -----*)

Definition dequeue_entail_wit_1 :=
(
forall (x: Z) (l: (@list Z)) (q: Z) ,
  (store_queue q ((@cons Z) (x) (l)) )
|--
  EX (qhead: Z)  (qtail: Z)  (u: Z)  (v: Z)  (qheadnext: Z) ,
  “ (qhead <> 0) ”
  &&  “ (qtail <> 0) ”
  &&  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "head")) # Ptr  |-> qhead)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "tail")) # Ptr  |-> qtail)
  **  ((&(((RE_const (qhead) (FET_struct "list"))) ->ₛ "data")) # Int  |-> x)
  **  ((&(((RE_const (qhead) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> qheadnext)
  **  ((&(((RE_const (qtail) (FET_struct "list"))) ->ₛ "data")) # Int  |-> u)
  **  ((&(((RE_const (qtail) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> v)
  **  (sllseg qheadnext qtail l )
) \/
(
forall (x: Z) (l: (@list Z)) (q: Z) ,
  (store_queue q ((@cons Z) (x) (l)) )
|--
  EX (qhead: Z)  (qtail: Z)  (u: Z)  (v: Z)  (qheadnext: Z) ,
  “ (qhead <> 0) ”
  &&  “ (qtail <> 0) ”
  &&  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "head")) # Ptr  |-> qhead)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "tail")) # Ptr  |-> qtail)
  **  ((&(((RE_const (qhead) (FET_struct "list"))) ->ₛ "data")) # Int  |-> x)
  **  ((&(((RE_const (qhead) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> qheadnext)
  **  ((&(((RE_const (qtail) (FET_struct "list"))) ->ₛ "data")) # Int  |-> u)
  **  ((&(((RE_const (qtail) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> v)
  **  (sllseg qheadnext qtail l )
).

Definition dequeue_return_wit_1 :=
(
forall (x: Z) (l: (@list Z)) (q: Z) (qhead: Z) (qtail: Z) (u: Z) (v: Z) (qheadnext: Z)  (PreH1 : (qhead <> 0)) (PreH2 : (qtail <> 0)),
  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "head")) # Ptr  |-> qheadnext)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "tail")) # Ptr  |-> qtail)
  **  ((&(((RE_const (qtail) (FET_struct "list"))) ->ₛ "data")) # Int  |-> u)
  **  ((&(((RE_const (qtail) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> v)
  **  (sllseg qheadnext qtail l )
|--
  “ (x = x) ”
  &&  (store_queue q l )
) \/
(
forall (l: (@list Z)) (q: Z) (qhead: Z) (qtail: Z) (u: Z) (v: Z) (qheadnext: Z)  (PreH1 : (u <= INT_MAX)) (PreH2 : (u >= INT_MIN)) (PreH3 : (qhead <> 0)) (PreH4 : (qtail <> 0)),
  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "head")) # Ptr  |-> qheadnext)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "tail")) # Ptr  |-> qtail)
  **  ((&(((RE_const (qtail) (FET_struct "list"))) ->ₛ "data")) # Int  |-> u)
  **  ((&(((RE_const (qtail) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> v)
  **  (sllseg qheadnext qtail l )
|--
  (store_queue q l )
).

Definition dequeue_return_wit_1_split_goal_spatial :=
forall (l: (@list Z)) (q: Z) (qhead: Z) (qtail: Z) (u: Z) (v: Z) (qheadnext: Z)  (PreH1 : (u <= INT_MAX)) (PreH2 : (u >= INT_MIN)) (PreH3 : (qhead <> 0)) (PreH4 : (qtail <> 0)),
  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "head")) # Ptr  |-> qheadnext)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "tail")) # Ptr  |-> qtail)
  **  ((&(((RE_const (qtail) (FET_struct "list"))) ->ₛ "data")) # Int  |-> u)
  **  ((&(((RE_const (qtail) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> v)
  **  (sllseg qheadnext qtail l )
|--
  (store_queue q l )
.

Definition dequeue_partial_solve_wit_1 :=
forall (x: Z) (l: (@list Z)) (q: Z) (qhead: Z) (qtail: Z) (u: Z) (v: Z) (qheadnext: Z)  (PreH1 : (qhead <> 0)) (PreH2 : (qtail <> 0)),
  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "head")) # Ptr  |-> qheadnext)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "tail")) # Ptr  |-> qtail)
  **  ((&(((RE_const (qhead) (FET_struct "list"))) ->ₛ "data")) # Int  |-> x)
  **  ((&(((RE_const (qhead) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> qheadnext)
  **  ((&(((RE_const (qtail) (FET_struct "list"))) ->ₛ "data")) # Int  |-> u)
  **  ((&(((RE_const (qtail) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> v)
  **  (sllseg qheadnext qtail l )
|--
  “ (qhead <> 0) ”
  &&  “ (qtail <> 0) ”
  &&  ((&(((RE_const (qhead) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> qheadnext)
  **  ((&(((RE_const (qhead) (FET_struct "list"))) ->ₛ "data")) # Int  |-> x)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "head")) # Ptr  |-> qheadnext)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "tail")) # Ptr  |-> qtail)
  **  ((&(((RE_const (qtail) (FET_struct "list"))) ->ₛ "data")) # Int  |-> u)
  **  ((&(((RE_const (qtail) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> v)
  **  (sllseg qheadnext qtail l )
.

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

Axiom proof_of_enqueue_entail_wit_1 : enqueue_entail_wit_1.
Axiom proof_of_enqueue_return_wit_1 : enqueue_return_wit_1.
Axiom proof_of_enqueue_partial_solve_wit_1 : enqueue_partial_solve_wit_1.
Axiom proof_of_dequeue_entail_wit_1 : dequeue_entail_wit_1.
Axiom proof_of_dequeue_return_wit_1 : dequeue_return_wit_1.
Axiom proof_of_dequeue_partial_solve_wit_1 : dequeue_partial_solve_wit_1.
Axiom proof_of_init_empty_queue_return_wit_1 : init_empty_queue_return_wit_1.
Axiom proof_of_init_empty_queue_partial_solve_wit_1 : init_empty_queue_partial_solve_wit_1.
Axiom proof_of_init_empty_queue_partial_solve_wit_2 : init_empty_queue_partial_solve_wit_2.

End VC_Correct.
