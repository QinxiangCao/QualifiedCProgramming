From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.QCP_demos_human Require Import dll_queue_c_program.
From SimpleC.EE.QCP_demos_human Require Import dll_queue_strategy_goal.
From SimpleC.EE.QCP_demos_human Require Import dll_queue_strategy_proof.
From SimpleC.EE.QCP_demos_human Require Import dll_queue_c_program_spec.
Import dll_queue_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_human.dll_queue_lib.
Local Open Scope sac_scope.

(*----- Function enqueue -----*)

Definition enqueue_safety_wit_1 :=
forall (l: (@list Z)) (q: Z) (x: Z) (q_tail: Z) (q_head: Z) (retval: Z)  (PreH1 : (retval <> 0)),
  ((&(((RE_const (retval) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> 0)
  **  ((&(((RE_const (retval) (FET_struct "list"))) ->ₛ "prev")) # Ptr  |-> 0)
  **  ((&(((RE_const (retval) (FET_struct "list"))) ->ₛ "data")) # Int  |-> x)
  **  ((( &( "p" ) )) # Ptr  |-> retval)
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "tail")) # Ptr  |-> q_tail)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "head")) # Ptr  |-> q_head)
  **  (dllseg q_head 0 0 q_tail l )
  **  ((( &( "x" ) )) # Int  |-> x)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition enqueue_safety_wit_2 :=
forall (l: (@list Z)) (q: Z) (x: Z) (q_tail: Z) (q_head: Z) (retval: Z)  (PreH1 : (q_head = 0)) (PreH2 : (retval <> 0)),
  ((&(((RE_const (retval) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> 0)
  **  ((&(((RE_const (retval) (FET_struct "list"))) ->ₛ "prev")) # Ptr  |-> 0)
  **  ((&(((RE_const (retval) (FET_struct "list"))) ->ₛ "data")) # Int  |-> x)
  **  ((( &( "p" ) )) # Ptr  |-> retval)
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "tail")) # Ptr  |-> retval)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "head")) # Ptr  |-> retval)
  **  (dllseg q_head 0 0 q_tail l )
  **  ((( &( "x" ) )) # Int  |-> x)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition enqueue_safety_wit_3 :=
forall (l: (@list Z)) (q: Z) (x: Z) (q_tail: Z) (q_head: Z) (retval: Z)  (PreH1 : (q_head = 0)) (PreH2 : (retval <> 0)),
  ((&(((RE_const (retval) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> 0)
  **  ((&(((RE_const (retval) (FET_struct "list"))) ->ₛ "prev")) # Ptr  |-> 0)
  **  ((&(((RE_const (retval) (FET_struct "list"))) ->ₛ "data")) # Int  |-> x)
  **  ((( &( "p" ) )) # Ptr  |-> retval)
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "tail")) # Ptr  |-> retval)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "head")) # Ptr  |-> retval)
  **  (dllseg q_head 0 0 q_tail l )
  **  ((( &( "x" ) )) # Int  |-> x)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition enqueue_safety_wit_4 :=
forall (l: (@list Z)) (q: Z) (x: Z) (q_tail: Z) (q_head: Z) (retval: Z) (l0: (@list Z)) (q_tail_data: Z) (q_tail_next: Z) (q_tail_prev: Z)  (PreH1 : (q_tail <> 0)) (PreH2 : (l = ((@app Z) (l0) (((@cons Z) (q_tail_data) ((@nil Z))))))) (PreH3 : (q_tail_next = 0)) (PreH4 : (q_head <> 0)) (PreH5 : (retval <> 0)),
  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "tail")) # Ptr  |-> retval)
  **  ((&(((RE_const (q_tail) (FET_struct "list"))) ->ₛ "data")) # Int  |-> q_tail_data)
  **  ((&(((RE_const (q_tail) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> retval)
  **  ((&(((RE_const (q_tail) (FET_struct "list"))) ->ₛ "prev")) # Ptr  |-> q_tail_prev)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "head")) # Ptr  |-> q_head)
  **  (dllseg q_head q_tail 0 q_tail_prev l0 )
  **  ((&(((RE_const (retval) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> 0)
  **  ((&(((RE_const (retval) (FET_struct "list"))) ->ₛ "prev")) # Ptr  |-> q_tail)
  **  ((&(((RE_const (retval) (FET_struct "list"))) ->ₛ "data")) # Int  |-> x)
  **  ((( &( "p" ) )) # Ptr  |-> retval)
  **  ((( &( "x" ) )) # Int  |-> x)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition enqueue_return_wit_1 :=
(
forall (l: (@list Z)) (q: Z) (x: Z) (q_tail: Z) (q_head: Z) (retval: Z)  (PreH1 : (q_head = 0)) (PreH2 : (retval <> 0)),
  ((&(((RE_const (retval) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> 0)
  **  ((&(((RE_const (retval) (FET_struct "list"))) ->ₛ "prev")) # Ptr  |-> 0)
  **  ((&(((RE_const (retval) (FET_struct "list"))) ->ₛ "data")) # Int  |-> x)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "tail")) # Ptr  |-> retval)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "head")) # Ptr  |-> retval)
  **  (dllseg q_head 0 0 q_tail l )
|--
  (store_queue q ((@app Z) (l) (((@cons Z) (x) ((@nil Z))))) )
) \/
(
forall (l: (@list Z)) (q: Z) (x: Z) (q_tail: Z) (q_head: Z) (retval: Z)  (PreH1 : (x <= INT_MAX)) (PreH2 : (x >= INT_MIN)) (PreH3 : (q_head = 0)) (PreH4 : (retval <> 0)),
  ((&(((RE_const (retval) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> 0)
  **  ((&(((RE_const (retval) (FET_struct "list"))) ->ₛ "prev")) # Ptr  |-> 0)
  **  ((&(((RE_const (retval) (FET_struct "list"))) ->ₛ "data")) # Int  |-> x)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "tail")) # Ptr  |-> retval)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "head")) # Ptr  |-> retval)
  **  (dllseg q_head 0 0 q_tail l )
|--
  (store_queue q ((@app Z) (l) (((@cons Z) (x) ((@nil Z))))) )
).

Definition enqueue_return_wit_1_split_goal_spatial :=
forall (l: (@list Z)) (q: Z) (x: Z) (q_tail: Z) (q_head: Z) (retval: Z)  (PreH1 : (x <= INT_MAX)) (PreH2 : (x >= INT_MIN)) (PreH3 : (q_head = 0)) (PreH4 : (retval <> 0)),
  ((&(((RE_const (retval) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> 0)
  **  ((&(((RE_const (retval) (FET_struct "list"))) ->ₛ "prev")) # Ptr  |-> 0)
  **  ((&(((RE_const (retval) (FET_struct "list"))) ->ₛ "data")) # Int  |-> x)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "tail")) # Ptr  |-> retval)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "head")) # Ptr  |-> retval)
  **  (dllseg q_head 0 0 q_tail l )
|--
  (store_queue q ((@app Z) (l) (((@cons Z) (x) ((@nil Z))))) )
.

Definition enqueue_return_wit_2 :=
(
forall (l: (@list Z)) (q: Z) (x: Z) (q_tail: Z) (q_head: Z) (retval: Z) (l0: (@list Z)) (q_tail_data: Z) (q_tail_next: Z) (q_tail_prev: Z)  (PreH1 : (q_tail <> 0)) (PreH2 : (l = ((@app Z) (l0) (((@cons Z) (q_tail_data) ((@nil Z))))))) (PreH3 : (q_tail_next = 0)) (PreH4 : (q_head <> 0)) (PreH5 : (retval <> 0)),
  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "tail")) # Ptr  |-> retval)
  **  ((&(((RE_const (q_tail) (FET_struct "list"))) ->ₛ "data")) # Int  |-> q_tail_data)
  **  ((&(((RE_const (q_tail) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> retval)
  **  ((&(((RE_const (q_tail) (FET_struct "list"))) ->ₛ "prev")) # Ptr  |-> q_tail_prev)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "head")) # Ptr  |-> q_head)
  **  (dllseg q_head q_tail 0 q_tail_prev l0 )
  **  ((&(((RE_const (retval) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> 0)
  **  ((&(((RE_const (retval) (FET_struct "list"))) ->ₛ "prev")) # Ptr  |-> q_tail)
  **  ((&(((RE_const (retval) (FET_struct "list"))) ->ₛ "data")) # Int  |-> x)
|--
  (store_queue q ((@app Z) (l) (((@cons Z) (x) ((@nil Z))))) )
) \/
(
forall (l: (@list Z)) (q: Z) (x: Z) (q_tail: Z) (q_head: Z) (retval: Z) (l0: (@list Z)) (q_tail_data: Z) (q_tail_next: Z) (q_tail_prev: Z)  (PreH1 : (x <= INT_MAX)) (PreH2 : (q_tail_data <= INT_MAX)) (PreH3 : (x >= INT_MIN)) (PreH4 : (q_tail_data >= INT_MIN)) (PreH5 : (q_tail <> 0)) (PreH6 : (l = ((@app Z) (l0) (((@cons Z) (q_tail_data) ((@nil Z))))))) (PreH7 : (q_tail_next = 0)) (PreH8 : (q_head <> 0)) (PreH9 : (retval <> 0)),
  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "tail")) # Ptr  |-> retval)
  **  ((&(((RE_const (q_tail) (FET_struct "list"))) ->ₛ "data")) # Int  |-> q_tail_data)
  **  ((&(((RE_const (q_tail) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> retval)
  **  ((&(((RE_const (q_tail) (FET_struct "list"))) ->ₛ "prev")) # Ptr  |-> q_tail_prev)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "head")) # Ptr  |-> q_head)
  **  (dllseg q_head q_tail 0 q_tail_prev l0 )
  **  ((&(((RE_const (retval) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> 0)
  **  ((&(((RE_const (retval) (FET_struct "list"))) ->ₛ "prev")) # Ptr  |-> q_tail)
  **  ((&(((RE_const (retval) (FET_struct "list"))) ->ₛ "data")) # Int  |-> x)
|--
  (store_queue q ((@app Z) (l) (((@cons Z) (x) ((@nil Z))))) )
).

Definition enqueue_return_wit_2_split_goal_spatial :=
forall (l: (@list Z)) (q: Z) (x: Z) (q_tail: Z) (q_head: Z) (retval: Z) (l0: (@list Z)) (q_tail_data: Z) (q_tail_next: Z) (q_tail_prev: Z)  (PreH1 : (x <= INT_MAX)) (PreH2 : (q_tail_data <= INT_MAX)) (PreH3 : (x >= INT_MIN)) (PreH4 : (q_tail_data >= INT_MIN)) (PreH5 : (q_tail <> 0)) (PreH6 : (l = ((@app Z) (l0) (((@cons Z) (q_tail_data) ((@nil Z))))))) (PreH7 : (q_tail_next = 0)) (PreH8 : (q_head <> 0)) (PreH9 : (retval <> 0)),
  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "tail")) # Ptr  |-> retval)
  **  ((&(((RE_const (q_tail) (FET_struct "list"))) ->ₛ "data")) # Int  |-> q_tail_data)
  **  ((&(((RE_const (q_tail) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> retval)
  **  ((&(((RE_const (q_tail) (FET_struct "list"))) ->ₛ "prev")) # Ptr  |-> q_tail_prev)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "head")) # Ptr  |-> q_head)
  **  (dllseg q_head q_tail 0 q_tail_prev l0 )
  **  ((&(((RE_const (retval) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> 0)
  **  ((&(((RE_const (retval) (FET_struct "list"))) ->ₛ "prev")) # Ptr  |-> q_tail)
  **  ((&(((RE_const (retval) (FET_struct "list"))) ->ₛ "data")) # Int  |-> x)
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
forall (l: (@list Z)) (q: Z) (q_tail: Z) (q_head: Z) ,
  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "tail")) # Ptr  |-> q_tail)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "head")) # Ptr  |-> q_head)
  **  (dllseg q_head 0 0 q_tail l )
|--
  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "tail")) # Ptr  |-> q_tail)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "head")) # Ptr  |-> q_head)
  **  (dllseg q_head 0 0 q_tail l )
.

Definition enqueue_partial_solve_wit_3 :=
forall (l: (@list Z)) (q: Z) (x: Z) (q_tail: Z) (q_head: Z) (retval: Z)  (PreH1 : (q_head <> 0)) (PreH2 : (retval <> 0)),
  ((&(((RE_const (retval) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> 0)
  **  ((&(((RE_const (retval) (FET_struct "list"))) ->ₛ "prev")) # Ptr  |-> 0)
  **  ((&(((RE_const (retval) (FET_struct "list"))) ->ₛ "data")) # Int  |-> x)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "tail")) # Ptr  |-> q_tail)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "head")) # Ptr  |-> q_head)
  **  (dllseg q_head 0 0 q_tail l )
|--
  “ (q_head <> 0) ”
  &&  “ (q_head <> 0) ”
  &&  “ (retval <> 0) ”
  &&  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "head")) # Ptr  |-> q_head)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "tail")) # Ptr  |-> q_tail)
  **  (dllseg q_head 0 0 q_tail l )
  **  ((&(((RE_const (retval) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> 0)
  **  ((&(((RE_const (retval) (FET_struct "list"))) ->ₛ "prev")) # Ptr  |-> 0)
  **  ((&(((RE_const (retval) (FET_struct "list"))) ->ₛ "data")) # Int  |-> x)
.

Definition enqueue_which_implies_wit_1 :=
(
forall (l: (@list Z)) (q: Z) ,
  (store_queue q l )
|--
  EX (q_tail: Z)  (q_head: Z) ,
  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "tail")) # Ptr  |-> q_tail)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "head")) # Ptr  |-> q_head)
  **  (dllseg q_head 0 0 q_tail l )
) \/
(
forall (l: (@list Z)) (q: Z) ,
  (store_queue q l )
|--
  EX (q_tail: Z)  (q_head: Z) ,
  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "tail")) # Ptr  |-> q_tail)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "head")) # Ptr  |-> q_head)
  **  (dllseg q_head 0 0 q_tail l )
).

Definition enqueue_which_implies_wit_2 :=
(
forall (l: (@list Z)) (q: Z) (q_head: Z) (q_tail: Z)  (PreH1 : (q_head <> 0)),
  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "head")) # Ptr  |-> q_head)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "tail")) # Ptr  |-> q_tail)
  **  (dllseg q_head 0 0 q_tail l )
|--
  EX (l0: (@list Z))  (q_tail_data: Z)  (q_tail_next: Z)  (q_tail_prev: Z) ,
  “ (q_tail <> 0) ”
  &&  “ (l = ((@app Z) (l0) (((@cons Z) (q_tail_data) ((@nil Z)))))) ”
  &&  “ (q_tail_next = 0) ”
  &&  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "tail")) # Ptr  |-> q_tail)
  **  ((&(((RE_const (q_tail) (FET_struct "list"))) ->ₛ "data")) # Int  |-> q_tail_data)
  **  ((&(((RE_const (q_tail) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> q_tail_next)
  **  ((&(((RE_const (q_tail) (FET_struct "list"))) ->ₛ "prev")) # Ptr  |-> q_tail_prev)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "head")) # Ptr  |-> q_head)
  **  (dllseg q_head q_tail 0 q_tail_prev l0 )
) \/
(
forall (l: (@list Z)) (q_head: Z) (q_tail: Z)  (PreH1 : (q_head <> 0)),
  (dllseg q_head 0 0 q_tail l )
|--
  EX (l0: (@list Z))  (q_tail_data: Z)  (q_tail_prev: Z) ,
  “ (q_tail <> 0) ”
  &&  “ (l = ((@app Z) (l0) (((@cons Z) (q_tail_data) ((@nil Z)))))) ”
  &&  ((&(((RE_const (q_tail) (FET_struct "list"))) ->ₛ "data")) # Int  |-> q_tail_data)
  **  ((&(((RE_const (q_tail) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> 0)
  **  ((&(((RE_const (q_tail) (FET_struct "list"))) ->ₛ "prev")) # Ptr  |-> q_tail_prev)
  **  (dllseg q_head q_tail 0 q_tail_prev l0 )
).

(*----- Function dequeue -----*)

Definition dequeue_safety_wit_1 :=
forall (x: Z) (l: (@list Z)) (q: Z) (q_head: Z) (q_head_prev: Z) (q_tail: Z) (q_head_next: Z)  (PreH1 : (q_head_prev = 0)),
  ((( &( "x0" ) )) # Int  |-> x)
  **  ((( &( "p" ) )) # Ptr  |-> q_head)
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "head")) # Ptr  |-> q_head_next)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "tail")) # Ptr  |-> q_tail)
  **  (dllseg q_head_next 0 q_head q_tail l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition dequeue_safety_wit_2 :=
forall (x: Z) (l: (@list Z)) (q: Z) (q_head: Z) (q_head_prev: Z) (q_tail: Z) (q_head_next: Z)  (PreH1 : (q_head_next = 0)) (PreH2 : (q_head_prev = 0)),
  ((( &( "x0" ) )) # Int  |-> x)
  **  ((( &( "p" ) )) # Ptr  |-> q_head)
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "head")) # Ptr  |-> q_head_next)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "tail")) # Ptr  |-> q_tail)
  **  (dllseg q_head_next 0 q_head q_tail l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition dequeue_safety_wit_3 :=
forall (x: Z) (l: (@list Z)) (q: Z) (q_head: Z) (q_head_prev: Z) (q_tail: Z) (q_head_next: Z) (l0: (@list Z)) (q_head_data: Z) (q_head_next_2: Z)  (PreH1 : (l = ((@cons Z) (q_head_data) (l0)))) (PreH2 : (q_head_next <> 0)) (PreH3 : (q_head_prev = 0)),
  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "head")) # Ptr  |-> q_head_next)
  **  ((&(((RE_const (q_head_next) (FET_struct "list"))) ->ₛ "data")) # Int  |-> q_head_data)
  **  ((&(((RE_const (q_head_next) (FET_struct "list"))) ->ₛ "prev")) # Ptr  |-> q_head)
  **  ((( &( "p" ) )) # Ptr  |-> q_head)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "tail")) # Ptr  |-> q_tail)
  **  ((&(((RE_const (q_head_next) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> q_head_next_2)
  **  (dllseg q_head_next_2 0 q_head_next q_tail l0 )
  **  ((( &( "x0" ) )) # Int  |-> x)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition dequeue_return_wit_1 :=
(
forall (x: Z) (l: (@list Z)) (q: Z) (q_head: Z) (q_head_prev: Z) (q_tail: Z) (q_head_next: Z)  (PreH1 : (q_head_next = 0)) (PreH2 : (q_head_prev = 0)),
  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "head")) # Ptr  |-> q_head_next)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "tail")) # Ptr  |-> 0)
  **  (dllseg q_head_next 0 q_head q_tail l )
|--
  “ (x = x) ”
  &&  (store_queue q l )
) \/
(
forall (l: (@list Z)) (q: Z) (q_head: Z) (q_head_prev: Z) (q_tail: Z) (q_head_next: Z)  (PreH1 : (q_head_next = 0)) (PreH2 : (q_head_prev = 0)),
  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "head")) # Ptr  |-> q_head_next)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "tail")) # Ptr  |-> 0)
  **  (dllseg q_head_next 0 q_head q_tail l )
|--
  (store_queue q l )
).

Definition dequeue_return_wit_1_split_goal_spatial :=
forall (l: (@list Z)) (q: Z) (q_head: Z) (q_head_prev: Z) (q_tail: Z) (q_head_next: Z)  (PreH1 : (q_head_next = 0)) (PreH2 : (q_head_prev = 0)),
  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "head")) # Ptr  |-> q_head_next)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "tail")) # Ptr  |-> 0)
  **  (dllseg q_head_next 0 q_head q_tail l )
|--
  (store_queue q l )
.

Definition dequeue_return_wit_2 :=
(
forall (x: Z) (l: (@list Z)) (q: Z) (q_head_prev: Z) (q_tail: Z) (q_head_next: Z) (l0: (@list Z)) (q_head_data: Z) (q_head_next_2: Z)  (PreH1 : (l = ((@cons Z) (q_head_data) (l0)))) (PreH2 : (q_head_next <> 0)) (PreH3 : (q_head_prev = 0)),
  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "head")) # Ptr  |-> q_head_next)
  **  ((&(((RE_const (q_head_next) (FET_struct "list"))) ->ₛ "data")) # Int  |-> q_head_data)
  **  ((&(((RE_const (q_head_next) (FET_struct "list"))) ->ₛ "prev")) # Ptr  |-> 0)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "tail")) # Ptr  |-> q_tail)
  **  ((&(((RE_const (q_head_next) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> q_head_next_2)
  **  (dllseg q_head_next_2 0 q_head_next q_tail l0 )
|--
  “ (x = x) ”
  &&  (store_queue q l )
) \/
(
forall (l: (@list Z)) (q: Z) (q_head_prev: Z) (q_tail: Z) (q_head_next: Z) (l0: (@list Z)) (q_head_data: Z) (q_head_next_2: Z)  (PreH1 : (q_head_data <= INT_MAX)) (PreH2 : (q_head_data >= INT_MIN)) (PreH3 : (l = ((@cons Z) (q_head_data) (l0)))) (PreH4 : (q_head_next <> 0)) (PreH5 : (q_head_prev = 0)),
  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "head")) # Ptr  |-> q_head_next)
  **  ((&(((RE_const (q_head_next) (FET_struct "list"))) ->ₛ "data")) # Int  |-> q_head_data)
  **  ((&(((RE_const (q_head_next) (FET_struct "list"))) ->ₛ "prev")) # Ptr  |-> 0)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "tail")) # Ptr  |-> q_tail)
  **  ((&(((RE_const (q_head_next) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> q_head_next_2)
  **  (dllseg q_head_next_2 0 q_head_next q_tail l0 )
|--
  (store_queue q l )
).

Definition dequeue_return_wit_2_split_goal_spatial :=
forall (l: (@list Z)) (q: Z) (q_head_prev: Z) (q_tail: Z) (q_head_next: Z) (l0: (@list Z)) (q_head_data: Z) (q_head_next_2: Z)  (PreH1 : (q_head_data <= INT_MAX)) (PreH2 : (q_head_data >= INT_MIN)) (PreH3 : (l = ((@cons Z) (q_head_data) (l0)))) (PreH4 : (q_head_next <> 0)) (PreH5 : (q_head_prev = 0)),
  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "head")) # Ptr  |-> q_head_next)
  **  ((&(((RE_const (q_head_next) (FET_struct "list"))) ->ₛ "data")) # Int  |-> q_head_data)
  **  ((&(((RE_const (q_head_next) (FET_struct "list"))) ->ₛ "prev")) # Ptr  |-> 0)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "tail")) # Ptr  |-> q_tail)
  **  ((&(((RE_const (q_head_next) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> q_head_next_2)
  **  (dllseg q_head_next_2 0 q_head_next q_tail l0 )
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
forall (x: Z) (l: (@list Z)) (q: Z) (q_head: Z) (q_head_prev: Z) (q_tail: Z) (q_head_next: Z)  (PreH1 : (q_head_prev = 0)),
  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "head")) # Ptr  |-> q_head_next)
  **  ((&(((RE_const (q_head) (FET_struct "list"))) ->ₛ "prev")) # Ptr  |-> q_head_prev)
  **  ((&(((RE_const (q_head) (FET_struct "list"))) ->ₛ "data")) # Int  |-> x)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "tail")) # Ptr  |-> q_tail)
  **  ((&(((RE_const (q_head) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> q_head_next)
  **  (dllseg q_head_next 0 q_head q_tail l )
|--
  “ (q_head_prev = 0) ”
  &&  ((&(((RE_const (q_head) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> q_head_next)
  **  ((&(((RE_const (q_head) (FET_struct "list"))) ->ₛ "prev")) # Ptr  |-> q_head_prev)
  **  ((&(((RE_const (q_head) (FET_struct "list"))) ->ₛ "data")) # Int  |-> x)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "head")) # Ptr  |-> q_head_next)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "tail")) # Ptr  |-> q_tail)
  **  (dllseg q_head_next 0 q_head q_tail l )
.

Definition dequeue_partial_solve_wit_3 :=
forall (l: (@list Z)) (q: Z) (q_head: Z) (q_head_prev: Z) (q_tail: Z) (q_head_next: Z)  (PreH1 : (q_head_next <> 0)) (PreH2 : (q_head_prev = 0)),
  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "head")) # Ptr  |-> q_head_next)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "tail")) # Ptr  |-> q_tail)
  **  (dllseg q_head_next 0 q_head q_tail l )
|--
  “ (q_head_next <> 0) ”
  &&  “ (q_head_next <> 0) ”
  &&  “ (q_head_prev = 0) ”
  &&  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "head")) # Ptr  |-> q_head_next)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "tail")) # Ptr  |-> q_tail)
  **  (dllseg q_head_next 0 q_head q_tail l )
.

Definition dequeue_which_implies_wit_1 :=
(
forall (x: Z) (l: (@list Z)) (q: Z) ,
  (store_queue q ((@cons Z) (x) (l)) )
|--
  EX (q_head: Z)  (q_head_prev: Z)  (q_tail: Z)  (q_head_next: Z) ,
  “ (q_head_prev = 0) ”
  &&  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "head")) # Ptr  |-> q_head)
  **  ((&(((RE_const (q_head) (FET_struct "list"))) ->ₛ "prev")) # Ptr  |-> q_head_prev)
  **  ((&(((RE_const (q_head) (FET_struct "list"))) ->ₛ "data")) # Int  |-> x)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "tail")) # Ptr  |-> q_tail)
  **  ((&(((RE_const (q_head) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> q_head_next)
  **  (dllseg q_head_next 0 q_head q_tail l )
) \/
(
forall (x: Z) (l: (@list Z)) (q: Z) ,
  (store_queue q ((@cons Z) (x) (l)) )
|--
  EX (q_head: Z)  (q_tail: Z)  (q_head_next: Z) ,
  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "head")) # Ptr  |-> q_head)
  **  ((&(((RE_const (q_head) (FET_struct "list"))) ->ₛ "prev")) # Ptr  |-> 0)
  **  ((&(((RE_const (q_head) (FET_struct "list"))) ->ₛ "data")) # Int  |-> x)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "tail")) # Ptr  |-> q_tail)
  **  ((&(((RE_const (q_head) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> q_head_next)
  **  (dllseg q_head_next 0 q_head q_tail l )
).

Definition dequeue_which_implies_wit_2 :=
(
forall (l: (@list Z)) (q: Z) (q_head: Z) (q_tail: Z) (p: Z)  (PreH1 : (q_head <> 0)),
  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "head")) # Ptr  |-> q_head)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "tail")) # Ptr  |-> q_tail)
  **  (dllseg q_head 0 p q_tail l )
|--
  EX (l0: (@list Z))  (q_head_data: Z)  (q_head_next: Z) ,
  “ (l = ((@cons Z) (q_head_data) (l0))) ”
  &&  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "head")) # Ptr  |-> q_head)
  **  ((&(((RE_const (q_head) (FET_struct "list"))) ->ₛ "data")) # Int  |-> q_head_data)
  **  ((&(((RE_const (q_head) (FET_struct "list"))) ->ₛ "prev")) # Ptr  |-> p)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "tail")) # Ptr  |-> q_tail)
  **  ((&(((RE_const (q_head) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> q_head_next)
  **  (dllseg q_head_next 0 q_head q_tail l0 )
) \/
(
forall (l: (@list Z)) (q_head: Z) (q_tail: Z) (p: Z)  (PreH1 : (q_head <> 0)),
  (dllseg q_head 0 p q_tail l )
|--
  EX (l0: (@list Z))  (q_head_data: Z)  (q_head_next: Z) ,
  “ (l = ((@cons Z) (q_head_data) (l0))) ”
  &&  ((&(((RE_const (q_head) (FET_struct "list"))) ->ₛ "data")) # Int  |-> q_head_data)
  **  ((&(((RE_const (q_head) (FET_struct "list"))) ->ₛ "prev")) # Ptr  |-> p)
  **  ((&(((RE_const (q_head) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> q_head_next)
  **  (dllseg q_head_next 0 q_head q_tail l0 )
).

Module Type VC_Correct.

Include dll_queue_Strategy_Correct.

Axiom proof_of_enqueue_safety_wit_1 : enqueue_safety_wit_1.
Axiom proof_of_enqueue_safety_wit_2 : enqueue_safety_wit_2.
Axiom proof_of_enqueue_safety_wit_3 : enqueue_safety_wit_3.
Axiom proof_of_enqueue_safety_wit_4 : enqueue_safety_wit_4.
Axiom proof_of_enqueue_return_wit_1 : enqueue_return_wit_1.
Axiom proof_of_enqueue_return_wit_2 : enqueue_return_wit_2.
Axiom proof_of_enqueue_partial_solve_wit_1 : enqueue_partial_solve_wit_1.
Axiom proof_of_enqueue_partial_solve_wit_2 : enqueue_partial_solve_wit_2.
Axiom proof_of_enqueue_partial_solve_wit_3 : enqueue_partial_solve_wit_3.
Axiom proof_of_enqueue_which_implies_wit_1 : enqueue_which_implies_wit_1.
Axiom proof_of_enqueue_which_implies_wit_2 : enqueue_which_implies_wit_2.
Axiom proof_of_dequeue_safety_wit_1 : dequeue_safety_wit_1.
Axiom proof_of_dequeue_safety_wit_2 : dequeue_safety_wit_2.
Axiom proof_of_dequeue_safety_wit_3 : dequeue_safety_wit_3.
Axiom proof_of_dequeue_return_wit_1 : dequeue_return_wit_1.
Axiom proof_of_dequeue_return_wit_2 : dequeue_return_wit_2.
Axiom proof_of_dequeue_partial_solve_wit_1 : dequeue_partial_solve_wit_1.
Axiom proof_of_dequeue_partial_solve_wit_2 : dequeue_partial_solve_wit_2.
Axiom proof_of_dequeue_partial_solve_wit_3 : dequeue_partial_solve_wit_3.
Axiom proof_of_dequeue_which_implies_wit_1 : dequeue_which_implies_wit_1.
Axiom proof_of_dequeue_which_implies_wit_2 : dequeue_which_implies_wit_2.

End VC_Correct.
