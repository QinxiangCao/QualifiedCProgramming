From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_human.sll_lib.
Require Import SimpleC.EE.QCP_demos_human.sll_queue_lib.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_human Require Import sll_strategy_goal.
From SimpleC.EE.QCP_demos_human Require Import sll_strategy_proof.
From SimpleC.EE.QCP_demos_human Require Import sll_queue_strategy_goal.
From SimpleC.EE.QCP_demos_human Require Import sll_queue_strategy_proof.

Module Specs.
Module init_empty_queue.
Definition default : naive_C_Rules.Spec ([],  * struct "queue")%ctype :=
  fun F =>
HoareFun ([],  * struct "queue")%ctype
  (fun _ =>
  (TT && emp ))
  (fun _ retval =>
  ((store_queue retval (@nil Z) )))
  F.
End init_empty_queue.
Module dequeue.
Definition default : naive_C_Rules.Spec ([ * struct "queue"], i32)%ctype :=
  fun F =>
ALL (x: Z),
ALL (l: (@list Z)),
HoareFun ([ * struct "queue"], i32)%ctype
  (fun q =>
  ((store_queue q ((@cons Z) (x) (l)) )))
  (fun q retval =>
  (“ (retval = x) ”
  &&  (store_queue q l )))
  F.
End dequeue.
Module enqueue.
Definition default : naive_C_Rules.Spec ([ * struct "queue"; i32], void)%ctype :=
  fun F =>
ALL (l: (@list Z)),
HoareFun ([ * struct "queue"; i32], void)%ctype
  (fun '((_ as q), (_ as x)) =>
  ((store_queue q l )))
  (fun '((_ as q), (_ as x)) (_ : unit) =>
  ((store_queue q ((@app Z) (l) (((@cons Z) (x) ((@nil Z))))) )))
  F.
End enqueue.
Module free_queue_cell.
Definition default : naive_C_Rules.Spec ([ * struct "queue"], void)%ctype :=
  fun F =>
HoareFun ([ * struct "queue"], void)%ctype
  (fun p =>
  (EX (x: Z)  (y: Z) ,
  ((&((p)  # "queue" ->ₛ "head")) # Ptr  |-> x)
  **  ((&((p)  # "queue" ->ₛ "tail")) # Ptr  |-> y)))
  (fun p (_ : unit) =>
  (TT && emp ))
  F.
End free_queue_cell.
Module malloc_queue_cell.
Definition default : naive_C_Rules.Spec ([],  * struct "queue")%ctype :=
  fun F =>
HoareFun ([],  * struct "queue")%ctype
  (fun _ =>
  (TT && emp ))
  (fun _ retval =>
  (EX (retval_head: Z)  (retval_tail: Z) ,
  “ (retval <> 0) ”
  &&  “ (retval_head = 0) ”
  &&  “ (retval_tail = 0) ”
  &&  ((&((retval)  # "queue" ->ₛ "head")) # Ptr  |-> retval_head)
  **  ((&((retval)  # "queue" ->ₛ "tail")) # Ptr  |-> retval_tail)))
  F.
End malloc_queue_cell.
Module free_list_cell.
Definition default : naive_C_Rules.Spec ([ * struct "list"], void)%ctype :=
  fun F =>
HoareFun ([ * struct "list"], void)%ctype
  (fun p =>
  (EX (x: Z)  (y: Z) ,
  ((&((p)  # "list" ->ₛ "next")) # Ptr  |-> x)
  **  ((&((p)  # "list" ->ₛ "data")) # Int  |-> y)))
  (fun p (_ : unit) =>
  (TT && emp ))
  F.
End free_list_cell.
Module malloc_list_cell.
Definition default : naive_C_Rules.Spec ([],  * struct "list")%ctype :=
  fun F =>
HoareFun ([],  * struct "list")%ctype
  (fun _ =>
  (TT && emp ))
  (fun _ retval =>
  (EX (retval_next: Z)  (retval_data: Z) ,
  “ (retval <> 0) ”
  &&  “ (retval_next = 0) ”
  &&  “ (retval_data = 0) ”
  &&  ((&((retval)  # "list" ->ₛ "next")) # Ptr  |-> retval_next)
  **  ((&((retval)  # "list" ->ₛ "data")) # Int  |-> retval_data)))
  F.
End malloc_list_cell.
End Specs.

Module FnPtrSpec.
Module init_empty_queue.
Definition default : Assertion :=
  func_ptr_spec ( &( "init_empty_queue" ) ) Specs.init_empty_queue.default.
End init_empty_queue.
Module dequeue.
Definition default : Assertion :=
  func_ptr_spec ( &( "dequeue" ) ) Specs.dequeue.default.
End dequeue.
Module enqueue.
Definition default : Assertion :=
  func_ptr_spec ( &( "enqueue" ) ) Specs.enqueue.default.
End enqueue.
Module free_queue_cell.
Definition default : Assertion :=
  func_ptr_spec ( &( "free_queue_cell" ) ) Specs.free_queue_cell.default.
End free_queue_cell.
Module malloc_queue_cell.
Definition default : Assertion :=
  func_ptr_spec ( &( "malloc_queue_cell" ) ) Specs.malloc_queue_cell.default.
End malloc_queue_cell.
Module free_list_cell.
Definition default : Assertion :=
  func_ptr_spec ( &( "free_list_cell" ) ) Specs.free_list_cell.default.
End free_list_cell.
Module malloc_list_cell.
Definition default : Assertion :=
  func_ptr_spec ( &( "malloc_list_cell" ) ) Specs.malloc_list_cell.default.
End malloc_list_cell.
End FnPtrSpec.

(*----- Function enqueue -----*)

Definition enqueue_return_wit_1 :=
(
forall (l: (@list Z)) (q: Z) (x: Z) (q_tail: Z) (q_head: Z) (retval: Z) (retval_next: Z) (retval_data: Z)  (PreH1 : (retval <> 0)) (PreH2 : (retval_next = 0)) (PreH3 : (retval_data = 0)) (PreH4 : (q_tail <> 0)),
  ((&((retval)  # "list" ->ₛ "next")) # Ptr  |-> retval_next)
  **  ((&((retval)  # "list" ->ₛ "data")) # Int  |-> retval_data)
  **  ((&((q)  # "queue" ->ₛ "tail")) # Ptr  |-> retval)
  **  ((&((q_tail)  # "list" ->ₛ "data")) # Int  |-> x)
  **  ((&((q_tail)  # "list" ->ₛ "next")) # Ptr  |-> retval)
  **  ((&((q)  # "queue" ->ₛ "head")) # Ptr  |-> q_head)
  **  (sllseg q_head q_tail l )
|--
  (store_queue q ((@app Z) (l) (((@cons Z) (x) ((@nil Z))))) )
) \/
(
forall (l: (@list Z)) (q: Z) (x: Z) (q_tail: Z) (q_head: Z) (retval: Z) (retval_next: Z) (retval_data: Z)  (PreH1 : (x <= INT_MAX)) (PreH2 : (retval_data <= INT_MAX)) (PreH3 : (x >= INT_MIN)) (PreH4 : (retval_data >= INT_MIN)) (PreH5 : (retval <> 0)) (PreH6 : (retval_next = 0)) (PreH7 : (retval_data = 0)) (PreH8 : (q_tail <> 0)),
  ((&((retval)  # "list" ->ₛ "next")) # Ptr  |-> retval_next)
  **  ((&((retval)  # "list" ->ₛ "data")) # Int  |-> retval_data)
  **  ((&((q)  # "queue" ->ₛ "tail")) # Ptr  |-> retval)
  **  ((&((q_tail)  # "list" ->ₛ "data")) # Int  |-> x)
  **  ((&((q_tail)  # "list" ->ₛ "next")) # Ptr  |-> retval)
  **  ((&((q)  # "queue" ->ₛ "head")) # Ptr  |-> q_head)
  **  (sllseg q_head q_tail l )
|--
  (store_queue q ((@app Z) (l) (((@cons Z) (x) ((@nil Z))))) )
).

Definition enqueue_return_wit_1_split_goal_spatial :=
forall (l: (@list Z)) (q: Z) (x: Z) (q_tail: Z) (q_head: Z) (retval: Z) (retval_next: Z) (retval_data: Z)  (PreH1 : (x <= INT_MAX)) (PreH2 : (retval_data <= INT_MAX)) (PreH3 : (x >= INT_MIN)) (PreH4 : (retval_data >= INT_MIN)) (PreH5 : (retval <> 0)) (PreH6 : (retval_next = 0)) (PreH7 : (retval_data = 0)) (PreH8 : (q_tail <> 0)),
  ((&((retval)  # "list" ->ₛ "next")) # Ptr  |-> retval_next)
  **  ((&((retval)  # "list" ->ₛ "data")) # Int  |-> retval_data)
  **  ((&((q)  # "queue" ->ₛ "tail")) # Ptr  |-> retval)
  **  ((&((q_tail)  # "list" ->ₛ "data")) # Int  |-> x)
  **  ((&((q_tail)  # "list" ->ₛ "next")) # Ptr  |-> retval)
  **  ((&((q)  # "queue" ->ₛ "head")) # Ptr  |-> q_head)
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
  ((&((q)  # "queue" ->ₛ "tail")) # Ptr  |-> q_tail)
  **  ((&((q_tail)  # "list" ->ₛ "data")) # Int  |-> u)
  **  ((&((q_tail)  # "list" ->ₛ "next")) # Ptr  |-> v)
  **  ((&((q)  # "queue" ->ₛ "head")) # Ptr  |-> q_head)
  **  (sllseg q_head q_tail l )
|--
  “ (q_tail <> 0) ”
  &&  ((&((q)  # "queue" ->ₛ "tail")) # Ptr  |-> q_tail)
  **  ((&((q_tail)  # "list" ->ₛ "data")) # Int  |-> u)
  **  ((&((q_tail)  # "list" ->ₛ "next")) # Ptr  |-> v)
  **  ((&((q)  # "queue" ->ₛ "head")) # Ptr  |-> q_head)
  **  (sllseg q_head q_tail l )
.

Definition enqueue_which_implies_wit_1 :=
(
forall (l: (@list Z)) (q: Z) ,
  (store_queue q l )
|--
  EX (u: Z)  (v: Z)  (q_tail: Z)  (q_head: Z) ,
  “ (q_tail <> 0) ”
  &&  ((&((q)  # "queue" ->ₛ "tail")) # Ptr  |-> q_tail)
  **  ((&((q_tail)  # "list" ->ₛ "data")) # Int  |-> u)
  **  ((&((q_tail)  # "list" ->ₛ "next")) # Ptr  |-> v)
  **  ((&((q)  # "queue" ->ₛ "head")) # Ptr  |-> q_head)
  **  (sllseg q_head q_tail l )
) \/
(
forall (l: (@list Z)) (q: Z) ,
  (store_queue q l )
|--
  EX (u: Z)  (v: Z)  (q_tail: Z)  (q_head: Z) ,
  “ (q_tail <> 0) ”
  &&  ((&((q)  # "queue" ->ₛ "tail")) # Ptr  |-> q_tail)
  **  ((&((q_tail)  # "list" ->ₛ "data")) # Int  |-> u)
  **  ((&((q_tail)  # "list" ->ₛ "next")) # Ptr  |-> v)
  **  ((&((q)  # "queue" ->ₛ "head")) # Ptr  |-> q_head)
  **  (sllseg q_head q_tail l )
).

(*----- Function dequeue -----*)

Definition dequeue_return_wit_1 :=
(
forall (x: Z) (l: (@list Z)) (q: Z) (u: Z) (v: Z) (q_tail: Z) (q_head_next: Z)  (PreH1 : (q_tail <> 0)),
  ((&((q)  # "queue" ->ₛ "tail")) # Ptr  |-> q_tail)
  **  ((&((q_tail)  # "list" ->ₛ "data")) # Int  |-> u)
  **  ((&((q_tail)  # "list" ->ₛ "next")) # Ptr  |-> v)
  **  ((&((q)  # "queue" ->ₛ "head")) # Ptr  |-> q_head_next)
  **  (sllseg q_head_next q_tail l )
|--
  “ (x = x) ”
  &&  (store_queue q l )
) \/
(
forall (l: (@list Z)) (q: Z) (u: Z) (v: Z) (q_tail: Z) (q_head_next: Z)  (PreH1 : (u <= INT_MAX)) (PreH2 : (u >= INT_MIN)) (PreH3 : (q_tail <> 0)),
  ((&((q)  # "queue" ->ₛ "tail")) # Ptr  |-> q_tail)
  **  ((&((q_tail)  # "list" ->ₛ "data")) # Int  |-> u)
  **  ((&((q_tail)  # "list" ->ₛ "next")) # Ptr  |-> v)
  **  ((&((q)  # "queue" ->ₛ "head")) # Ptr  |-> q_head_next)
  **  (sllseg q_head_next q_tail l )
|--
  (store_queue q l )
).

Definition dequeue_return_wit_1_split_goal_spatial :=
forall (l: (@list Z)) (q: Z) (u: Z) (v: Z) (q_tail: Z) (q_head_next: Z)  (PreH1 : (u <= INT_MAX)) (PreH2 : (u >= INT_MIN)) (PreH3 : (q_tail <> 0)),
  ((&((q)  # "queue" ->ₛ "tail")) # Ptr  |-> q_tail)
  **  ((&((q_tail)  # "list" ->ₛ "data")) # Int  |-> u)
  **  ((&((q_tail)  # "list" ->ₛ "next")) # Ptr  |-> v)
  **  ((&((q)  # "queue" ->ₛ "head")) # Ptr  |-> q_head_next)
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
  ((&((q)  # "queue" ->ₛ "tail")) # Ptr  |-> q_tail)
  **  ((&((q_tail)  # "list" ->ₛ "data")) # Int  |-> u)
  **  ((&((q_tail)  # "list" ->ₛ "next")) # Ptr  |-> v)
  **  ((&((q)  # "queue" ->ₛ "head")) # Ptr  |-> q_head_next)
  **  ((&((q_head)  # "list" ->ₛ "data")) # Int  |-> x)
  **  ((&((q_head)  # "list" ->ₛ "next")) # Ptr  |-> q_head_next)
  **  (sllseg q_head_next q_tail l )
|--
  “ (q_tail <> 0) ”
  &&  ((&((q_head)  # "list" ->ₛ "next")) # Ptr  |-> q_head_next)
  **  ((&((q_head)  # "list" ->ₛ "data")) # Int  |-> x)
  **  ((&((q)  # "queue" ->ₛ "tail")) # Ptr  |-> q_tail)
  **  ((&((q_tail)  # "list" ->ₛ "data")) # Int  |-> u)
  **  ((&((q_tail)  # "list" ->ₛ "next")) # Ptr  |-> v)
  **  ((&((q)  # "queue" ->ₛ "head")) # Ptr  |-> q_head_next)
  **  (sllseg q_head_next q_tail l )
.

Definition dequeue_which_implies_wit_1 :=
(
forall (x: Z) (l: (@list Z)) (q: Z) ,
  (store_queue q ((@cons Z) (x) (l)) )
|--
  EX (u: Z)  (v: Z)  (q_tail: Z)  (q_head: Z)  (q_head_next: Z) ,
  “ (q_tail <> 0) ”
  &&  ((&((q)  # "queue" ->ₛ "tail")) # Ptr  |-> q_tail)
  **  ((&((q_tail)  # "list" ->ₛ "data")) # Int  |-> u)
  **  ((&((q_tail)  # "list" ->ₛ "next")) # Ptr  |-> v)
  **  ((&((q)  # "queue" ->ₛ "head")) # Ptr  |-> q_head)
  **  ((&((q_head)  # "list" ->ₛ "data")) # Int  |-> x)
  **  ((&((q_head)  # "list" ->ₛ "next")) # Ptr  |-> q_head_next)
  **  (sllseg q_head_next q_tail l )
) \/
(
forall (x: Z) (l: (@list Z)) (q: Z) ,
  (store_queue q ((@cons Z) (x) (l)) )
|--
  EX (u: Z)  (v: Z)  (q_tail: Z)  (q_head: Z)  (q_head_next: Z) ,
  “ (q_tail <> 0) ”
  &&  ((&((q)  # "queue" ->ₛ "tail")) # Ptr  |-> q_tail)
  **  ((&((q_tail)  # "list" ->ₛ "data")) # Int  |-> u)
  **  ((&((q_tail)  # "list" ->ₛ "next")) # Ptr  |-> v)
  **  ((&((q)  # "queue" ->ₛ "head")) # Ptr  |-> q_head)
  **  ((&((q_head)  # "list" ->ₛ "data")) # Int  |-> x)
  **  ((&((q_head)  # "list" ->ₛ "next")) # Ptr  |-> q_head_next)
  **  (sllseg q_head_next q_tail l )
).

(*----- Function init_empty_queue -----*)

Definition init_empty_queue_return_wit_1 :=
(
forall (retval: Z) (retval_head: Z) (retval_tail: Z) (retval_2: Z) (retval_next: Z) (retval_data: Z)  (PreH1 : (retval_2 <> 0)) (PreH2 : (retval_next = 0)) (PreH3 : (retval_data = 0)) (PreH4 : (retval <> 0)) (PreH5 : (retval_head = 0)) (PreH6 : (retval_tail = 0)),
  ((&((retval_2)  # "list" ->ₛ "next")) # Ptr  |-> retval_next)
  **  ((&((retval_2)  # "list" ->ₛ "data")) # Int  |-> retval_data)
  **  ((&((retval)  # "queue" ->ₛ "head")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "queue" ->ₛ "tail")) # Ptr  |-> retval_2)
|--
  (store_queue retval (@nil Z) )
) \/
(
forall (retval: Z) (retval_head: Z) (retval_tail: Z) (retval_2: Z) (retval_next: Z) (retval_data: Z)  (PreH1 : (retval_data <= INT_MAX)) (PreH2 : (retval_data >= INT_MIN)) (PreH3 : (retval_2 <> 0)) (PreH4 : (retval_next = 0)) (PreH5 : (retval_data = 0)) (PreH6 : (retval <> 0)) (PreH7 : (retval_head = 0)) (PreH8 : (retval_tail = 0)),
  ((&((retval_2)  # "list" ->ₛ "next")) # Ptr  |-> retval_next)
  **  ((&((retval_2)  # "list" ->ₛ "data")) # Int  |-> retval_data)
  **  ((&((retval)  # "queue" ->ₛ "head")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "queue" ->ₛ "tail")) # Ptr  |-> retval_2)
|--
  (store_queue retval (@nil Z) )
).

Definition init_empty_queue_return_wit_1_split_goal_spatial :=
forall (retval: Z) (retval_head: Z) (retval_tail: Z) (retval_2: Z) (retval_next: Z) (retval_data: Z)  (PreH1 : (retval_data <= INT_MAX)) (PreH2 : (retval_data >= INT_MIN)) (PreH3 : (retval_2 <> 0)) (PreH4 : (retval_next = 0)) (PreH5 : (retval_data = 0)) (PreH6 : (retval <> 0)) (PreH7 : (retval_head = 0)) (PreH8 : (retval_tail = 0)),
  ((&((retval_2)  # "list" ->ₛ "next")) # Ptr  |-> retval_next)
  **  ((&((retval_2)  # "list" ->ₛ "data")) # Int  |-> retval_data)
  **  ((&((retval)  # "queue" ->ₛ "head")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "queue" ->ₛ "tail")) # Ptr  |-> retval_2)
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
  ((&((retval)  # "queue" ->ₛ "head")) # Ptr  |-> retval_head)
  **  ((&((retval)  # "queue" ->ₛ "tail")) # Ptr  |-> retval_tail)
|--
  “ (retval <> 0) ”
  &&  “ (retval_head = 0) ”
  &&  “ (retval_tail = 0) ”
  &&  ((&((retval)  # "queue" ->ₛ "head")) # Ptr  |-> retval_head)
  **  ((&((retval)  # "queue" ->ₛ "tail")) # Ptr  |-> retval_tail)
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
