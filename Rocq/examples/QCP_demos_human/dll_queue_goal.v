From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_human.dll_queue_lib.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_human Require Import dll_queue_strategy_goal.
From SimpleC.EE.QCP_demos_human Require Import dll_queue_strategy_proof.

Module Specs.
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
Module free_list_cell.
Definition default : naive_C_Rules.Spec ([ * struct "list"], void)%ctype :=
  fun F =>
HoareFun ([ * struct "list"], void)%ctype
  (fun p =>
  (EX (x: Z)  (y: Z)  (z: Z) ,
  ((&((p)  # "list" ->ₛ "next")) # Ptr  |-> x)
  **  ((&((p)  # "list" ->ₛ "prev")) # Ptr  |-> y)
  **  ((&((p)  # "list" ->ₛ "data")) # Int  |-> z)))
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
  (“ (retval <> 0) ”
  &&  ((&((retval)  # "list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval)  # "list" ->ₛ "prev")) # Ptr  |-> 0)
  **  ((&((retval)  # "list" ->ₛ "data")) # Int  |-> 0)))
  F.
End malloc_list_cell.
End Specs.

Module FnPtrSpec.
Module dequeue.
Definition default : Assertion :=
  func_ptr_spec ( &( "dequeue" ) ) Specs.dequeue.default.
End dequeue.
Module enqueue.
Definition default : Assertion :=
  func_ptr_spec ( &( "enqueue" ) ) Specs.enqueue.default.
End enqueue.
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

Definition enqueue_safety_wit_1 :=
forall (l: (@list Z)) (q: Z) (x: Z) (q_tail: Z) (q_head: Z) (retval: Z)  (PreH1 : (retval <> 0)),
  ((&((retval)  # "list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval)  # "list" ->ₛ "prev")) # Ptr  |-> 0)
  **  ((&((retval)  # "list" ->ₛ "data")) # Int  |-> x)
  **  ((( &( "p" ) )) # Ptr  |-> retval)
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((&((q)  # "queue" ->ₛ "tail")) # Ptr  |-> q_tail)
  **  ((&((q)  # "queue" ->ₛ "head")) # Ptr  |-> q_head)
  **  (dllseg q_head 0 0 q_tail l )
  **  ((( &( "x" ) )) # Int  |-> x)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition enqueue_safety_wit_2 :=
forall (l: (@list Z)) (q: Z) (x: Z) (q_tail: Z) (q_head: Z) (retval: Z)  (PreH1 : (q_head = 0)) (PreH2 : (retval <> 0)),
  ((&((retval)  # "list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval)  # "list" ->ₛ "prev")) # Ptr  |-> 0)
  **  ((&((retval)  # "list" ->ₛ "data")) # Int  |-> x)
  **  ((( &( "p" ) )) # Ptr  |-> retval)
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((&((q)  # "queue" ->ₛ "tail")) # Ptr  |-> retval)
  **  ((&((q)  # "queue" ->ₛ "head")) # Ptr  |-> retval)
  **  (dllseg q_head 0 0 q_tail l )
  **  ((( &( "x" ) )) # Int  |-> x)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition enqueue_safety_wit_3 :=
forall (l: (@list Z)) (q: Z) (x: Z) (q_tail: Z) (q_head: Z) (retval: Z)  (PreH1 : (q_head = 0)) (PreH2 : (retval <> 0)),
  ((&((retval)  # "list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval)  # "list" ->ₛ "prev")) # Ptr  |-> 0)
  **  ((&((retval)  # "list" ->ₛ "data")) # Int  |-> x)
  **  ((( &( "p" ) )) # Ptr  |-> retval)
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((&((q)  # "queue" ->ₛ "tail")) # Ptr  |-> retval)
  **  ((&((q)  # "queue" ->ₛ "head")) # Ptr  |-> retval)
  **  (dllseg q_head 0 0 q_tail l )
  **  ((( &( "x" ) )) # Int  |-> x)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition enqueue_safety_wit_4 :=
forall (l: (@list Z)) (q: Z) (x: Z) (q_tail: Z) (q_head: Z) (retval: Z) (l0: (@list Z)) (q_tail_data: Z) (q_tail_next: Z) (q_tail_prev: Z)  (PreH1 : (q_tail <> 0)) (PreH2 : (l = ((@app Z) (l0) (((@cons Z) (q_tail_data) ((@nil Z))))))) (PreH3 : (q_tail_next = 0)) (PreH4 : (q_head <> 0)) (PreH5 : (retval <> 0)),
  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((&((q)  # "queue" ->ₛ "tail")) # Ptr  |-> retval)
  **  ((&((q_tail)  # "list" ->ₛ "data")) # Int  |-> q_tail_data)
  **  ((&((q_tail)  # "list" ->ₛ "next")) # Ptr  |-> retval)
  **  ((&((q_tail)  # "list" ->ₛ "prev")) # Ptr  |-> q_tail_prev)
  **  ((&((q)  # "queue" ->ₛ "head")) # Ptr  |-> q_head)
  **  (dllseg q_head q_tail 0 q_tail_prev l0 )
  **  ((&((retval)  # "list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval)  # "list" ->ₛ "prev")) # Ptr  |-> q_tail)
  **  ((&((retval)  # "list" ->ₛ "data")) # Int  |-> x)
  **  ((( &( "p" ) )) # Ptr  |-> retval)
  **  ((( &( "x" ) )) # Int  |-> x)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition enqueue_return_wit_1 :=
(
forall (l: (@list Z)) (q: Z) (x: Z) (q_tail: Z) (q_head: Z) (retval: Z)  (PreH1 : (q_head = 0)) (PreH2 : (retval <> 0)),
  ((&((retval)  # "list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval)  # "list" ->ₛ "prev")) # Ptr  |-> 0)
  **  ((&((retval)  # "list" ->ₛ "data")) # Int  |-> x)
  **  ((&((q)  # "queue" ->ₛ "tail")) # Ptr  |-> retval)
  **  ((&((q)  # "queue" ->ₛ "head")) # Ptr  |-> retval)
  **  (dllseg q_head 0 0 q_tail l )
|--
  (store_queue q ((@app Z) (l) (((@cons Z) (x) ((@nil Z))))) )
) \/
(
forall (l: (@list Z)) (q: Z) (x: Z) (q_tail: Z) (q_head: Z) (retval: Z)  (PreH1 : (x <= INT_MAX)) (PreH2 : (x >= INT_MIN)) (PreH3 : (q_head = 0)) (PreH4 : (retval <> 0)),
  ((&((retval)  # "list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval)  # "list" ->ₛ "prev")) # Ptr  |-> 0)
  **  ((&((retval)  # "list" ->ₛ "data")) # Int  |-> x)
  **  ((&((q)  # "queue" ->ₛ "tail")) # Ptr  |-> retval)
  **  ((&((q)  # "queue" ->ₛ "head")) # Ptr  |-> retval)
  **  (dllseg q_head 0 0 q_tail l )
|--
  (store_queue q ((@app Z) (l) (((@cons Z) (x) ((@nil Z))))) )
).

Definition enqueue_return_wit_1_split_goal_spatial :=
forall (l: (@list Z)) (q: Z) (x: Z) (q_tail: Z) (q_head: Z) (retval: Z)  (PreH1 : (x <= INT_MAX)) (PreH2 : (x >= INT_MIN)) (PreH3 : (q_head = 0)) (PreH4 : (retval <> 0)),
  ((&((retval)  # "list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval)  # "list" ->ₛ "prev")) # Ptr  |-> 0)
  **  ((&((retval)  # "list" ->ₛ "data")) # Int  |-> x)
  **  ((&((q)  # "queue" ->ₛ "tail")) # Ptr  |-> retval)
  **  ((&((q)  # "queue" ->ₛ "head")) # Ptr  |-> retval)
  **  (dllseg q_head 0 0 q_tail l )
|--
  (store_queue q ((@app Z) (l) (((@cons Z) (x) ((@nil Z))))) )
.

Definition enqueue_return_wit_2 :=
(
forall (l: (@list Z)) (q: Z) (x: Z) (q_tail: Z) (q_head: Z) (retval: Z) (l0: (@list Z)) (q_tail_data: Z) (q_tail_next: Z) (q_tail_prev: Z)  (PreH1 : (q_tail <> 0)) (PreH2 : (l = ((@app Z) (l0) (((@cons Z) (q_tail_data) ((@nil Z))))))) (PreH3 : (q_tail_next = 0)) (PreH4 : (q_head <> 0)) (PreH5 : (retval <> 0)),
  ((&((q)  # "queue" ->ₛ "tail")) # Ptr  |-> retval)
  **  ((&((q_tail)  # "list" ->ₛ "data")) # Int  |-> q_tail_data)
  **  ((&((q_tail)  # "list" ->ₛ "next")) # Ptr  |-> retval)
  **  ((&((q_tail)  # "list" ->ₛ "prev")) # Ptr  |-> q_tail_prev)
  **  ((&((q)  # "queue" ->ₛ "head")) # Ptr  |-> q_head)
  **  (dllseg q_head q_tail 0 q_tail_prev l0 )
  **  ((&((retval)  # "list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval)  # "list" ->ₛ "prev")) # Ptr  |-> q_tail)
  **  ((&((retval)  # "list" ->ₛ "data")) # Int  |-> x)
|--
  (store_queue q ((@app Z) (l) (((@cons Z) (x) ((@nil Z))))) )
) \/
(
forall (l: (@list Z)) (q: Z) (x: Z) (q_tail: Z) (q_head: Z) (retval: Z) (l0: (@list Z)) (q_tail_data: Z) (q_tail_next: Z) (q_tail_prev: Z)  (PreH1 : (x <= INT_MAX)) (PreH2 : (q_tail_data <= INT_MAX)) (PreH3 : (x >= INT_MIN)) (PreH4 : (q_tail_data >= INT_MIN)) (PreH5 : (q_tail <> 0)) (PreH6 : (l = ((@app Z) (l0) (((@cons Z) (q_tail_data) ((@nil Z))))))) (PreH7 : (q_tail_next = 0)) (PreH8 : (q_head <> 0)) (PreH9 : (retval <> 0)),
  ((&((q)  # "queue" ->ₛ "tail")) # Ptr  |-> retval)
  **  ((&((q_tail)  # "list" ->ₛ "data")) # Int  |-> q_tail_data)
  **  ((&((q_tail)  # "list" ->ₛ "next")) # Ptr  |-> retval)
  **  ((&((q_tail)  # "list" ->ₛ "prev")) # Ptr  |-> q_tail_prev)
  **  ((&((q)  # "queue" ->ₛ "head")) # Ptr  |-> q_head)
  **  (dllseg q_head q_tail 0 q_tail_prev l0 )
  **  ((&((retval)  # "list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval)  # "list" ->ₛ "prev")) # Ptr  |-> q_tail)
  **  ((&((retval)  # "list" ->ₛ "data")) # Int  |-> x)
|--
  (store_queue q ((@app Z) (l) (((@cons Z) (x) ((@nil Z))))) )
).

Definition enqueue_return_wit_2_split_goal_spatial :=
forall (l: (@list Z)) (q: Z) (x: Z) (q_tail: Z) (q_head: Z) (retval: Z) (l0: (@list Z)) (q_tail_data: Z) (q_tail_next: Z) (q_tail_prev: Z)  (PreH1 : (x <= INT_MAX)) (PreH2 : (q_tail_data <= INT_MAX)) (PreH3 : (x >= INT_MIN)) (PreH4 : (q_tail_data >= INT_MIN)) (PreH5 : (q_tail <> 0)) (PreH6 : (l = ((@app Z) (l0) (((@cons Z) (q_tail_data) ((@nil Z))))))) (PreH7 : (q_tail_next = 0)) (PreH8 : (q_head <> 0)) (PreH9 : (retval <> 0)),
  ((&((q)  # "queue" ->ₛ "tail")) # Ptr  |-> retval)
  **  ((&((q_tail)  # "list" ->ₛ "data")) # Int  |-> q_tail_data)
  **  ((&((q_tail)  # "list" ->ₛ "next")) # Ptr  |-> retval)
  **  ((&((q_tail)  # "list" ->ₛ "prev")) # Ptr  |-> q_tail_prev)
  **  ((&((q)  # "queue" ->ₛ "head")) # Ptr  |-> q_head)
  **  (dllseg q_head q_tail 0 q_tail_prev l0 )
  **  ((&((retval)  # "list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval)  # "list" ->ₛ "prev")) # Ptr  |-> q_tail)
  **  ((&((retval)  # "list" ->ₛ "data")) # Int  |-> x)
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
  ((&((q)  # "queue" ->ₛ "tail")) # Ptr  |-> q_tail)
  **  ((&((q)  # "queue" ->ₛ "head")) # Ptr  |-> q_head)
  **  (dllseg q_head 0 0 q_tail l )
|--
  ((&((q)  # "queue" ->ₛ "tail")) # Ptr  |-> q_tail)
  **  ((&((q)  # "queue" ->ₛ "head")) # Ptr  |-> q_head)
  **  (dllseg q_head 0 0 q_tail l )
.

Definition enqueue_partial_solve_wit_3 :=
forall (l: (@list Z)) (q: Z) (x: Z) (q_tail: Z) (q_head: Z) (retval: Z)  (PreH1 : (q_head <> 0)) (PreH2 : (retval <> 0)),
  ((&((retval)  # "list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval)  # "list" ->ₛ "prev")) # Ptr  |-> 0)
  **  ((&((retval)  # "list" ->ₛ "data")) # Int  |-> x)
  **  ((&((q)  # "queue" ->ₛ "tail")) # Ptr  |-> q_tail)
  **  ((&((q)  # "queue" ->ₛ "head")) # Ptr  |-> q_head)
  **  (dllseg q_head 0 0 q_tail l )
|--
  “ (q_head <> 0) ”
  &&  “ (q_head <> 0) ”
  &&  “ (retval <> 0) ”
  &&  ((&((q)  # "queue" ->ₛ "head")) # Ptr  |-> q_head)
  **  ((&((q)  # "queue" ->ₛ "tail")) # Ptr  |-> q_tail)
  **  (dllseg q_head 0 0 q_tail l )
  **  ((&((retval)  # "list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval)  # "list" ->ₛ "prev")) # Ptr  |-> 0)
  **  ((&((retval)  # "list" ->ₛ "data")) # Int  |-> x)
.

Definition enqueue_which_implies_wit_1 :=
(
forall (l: (@list Z)) (q: Z) ,
  (store_queue q l )
|--
  EX (q_tail: Z)  (q_head: Z) ,
  ((&((q)  # "queue" ->ₛ "tail")) # Ptr  |-> q_tail)
  **  ((&((q)  # "queue" ->ₛ "head")) # Ptr  |-> q_head)
  **  (dllseg q_head 0 0 q_tail l )
) \/
(
forall (l: (@list Z)) (q: Z) ,
  (store_queue q l )
|--
  EX (q_tail: Z)  (q_head: Z) ,
  ((&((q)  # "queue" ->ₛ "tail")) # Ptr  |-> q_tail)
  **  ((&((q)  # "queue" ->ₛ "head")) # Ptr  |-> q_head)
  **  (dllseg q_head 0 0 q_tail l )
).

Definition enqueue_which_implies_wit_2 :=
(
forall (l: (@list Z)) (q: Z) (q_head: Z) (q_tail: Z)  (PreH1 : (q_head <> 0)),
  ((&((q)  # "queue" ->ₛ "head")) # Ptr  |-> q_head)
  **  ((&((q)  # "queue" ->ₛ "tail")) # Ptr  |-> q_tail)
  **  (dllseg q_head 0 0 q_tail l )
|--
  EX (l0: (@list Z))  (q_tail_data: Z)  (q_tail_next: Z)  (q_tail_prev: Z) ,
  “ (q_tail <> 0) ”
  &&  “ (l = ((@app Z) (l0) (((@cons Z) (q_tail_data) ((@nil Z)))))) ”
  &&  “ (q_tail_next = 0) ”
  &&  ((&((q)  # "queue" ->ₛ "tail")) # Ptr  |-> q_tail)
  **  ((&((q_tail)  # "list" ->ₛ "data")) # Int  |-> q_tail_data)
  **  ((&((q_tail)  # "list" ->ₛ "next")) # Ptr  |-> q_tail_next)
  **  ((&((q_tail)  # "list" ->ₛ "prev")) # Ptr  |-> q_tail_prev)
  **  ((&((q)  # "queue" ->ₛ "head")) # Ptr  |-> q_head)
  **  (dllseg q_head q_tail 0 q_tail_prev l0 )
) \/
(
forall (l: (@list Z)) (q_head: Z) (q_tail: Z)  (PreH1 : (q_head <> 0)),
  (dllseg q_head 0 0 q_tail l )
|--
  EX (l0: (@list Z))  (q_tail_data: Z)  (q_tail_prev: Z) ,
  “ (q_tail <> 0) ”
  &&  “ (l = ((@app Z) (l0) (((@cons Z) (q_tail_data) ((@nil Z)))))) ”
  &&  ((&((q_tail)  # "list" ->ₛ "data")) # Int  |-> q_tail_data)
  **  ((&((q_tail)  # "list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((q_tail)  # "list" ->ₛ "prev")) # Ptr  |-> q_tail_prev)
  **  (dllseg q_head q_tail 0 q_tail_prev l0 )
).

(*----- Function dequeue -----*)

Definition dequeue_safety_wit_1 :=
forall (x: Z) (l: (@list Z)) (q: Z) (q_head: Z) (q_head_prev: Z) (q_tail: Z) (q_head_next: Z)  (PreH1 : (q_head_prev = 0)),
  ((( &( "x0" ) )) # Int  |-> x)
  **  ((( &( "p" ) )) # Ptr  |-> q_head)
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((&((q)  # "queue" ->ₛ "head")) # Ptr  |-> q_head_next)
  **  ((&((q)  # "queue" ->ₛ "tail")) # Ptr  |-> q_tail)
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
  **  ((&((q)  # "queue" ->ₛ "head")) # Ptr  |-> q_head_next)
  **  ((&((q)  # "queue" ->ₛ "tail")) # Ptr  |-> q_tail)
  **  (dllseg q_head_next 0 q_head q_tail l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition dequeue_safety_wit_3 :=
forall (x: Z) (l: (@list Z)) (q: Z) (q_head: Z) (q_head_prev: Z) (q_tail: Z) (q_head_next: Z) (l0: (@list Z)) (q_head_data: Z) (q_head_next_2: Z)  (PreH1 : (l = ((@cons Z) (q_head_data) (l0)))) (PreH2 : (q_head_next <> 0)) (PreH3 : (q_head_prev = 0)),
  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((&((q)  # "queue" ->ₛ "head")) # Ptr  |-> q_head_next)
  **  ((&((q_head_next)  # "list" ->ₛ "data")) # Int  |-> q_head_data)
  **  ((&((q_head_next)  # "list" ->ₛ "prev")) # Ptr  |-> q_head)
  **  ((( &( "p" ) )) # Ptr  |-> q_head)
  **  ((&((q)  # "queue" ->ₛ "tail")) # Ptr  |-> q_tail)
  **  ((&((q_head_next)  # "list" ->ₛ "next")) # Ptr  |-> q_head_next_2)
  **  (dllseg q_head_next_2 0 q_head_next q_tail l0 )
  **  ((( &( "x0" ) )) # Int  |-> x)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition dequeue_return_wit_1 :=
(
forall (x: Z) (l: (@list Z)) (q: Z) (q_head: Z) (q_head_prev: Z) (q_tail: Z) (q_head_next: Z)  (PreH1 : (q_head_next = 0)) (PreH2 : (q_head_prev = 0)),
  ((&((q)  # "queue" ->ₛ "head")) # Ptr  |-> q_head_next)
  **  ((&((q)  # "queue" ->ₛ "tail")) # Ptr  |-> 0)
  **  (dllseg q_head_next 0 q_head q_tail l )
|--
  “ (x = x) ”
  &&  (store_queue q l )
) \/
(
forall (l: (@list Z)) (q: Z) (q_head: Z) (q_head_prev: Z) (q_tail: Z) (q_head_next: Z)  (PreH1 : (q_head_next = 0)) (PreH2 : (q_head_prev = 0)),
  ((&((q)  # "queue" ->ₛ "head")) # Ptr  |-> q_head_next)
  **  ((&((q)  # "queue" ->ₛ "tail")) # Ptr  |-> 0)
  **  (dllseg q_head_next 0 q_head q_tail l )
|--
  (store_queue q l )
).

Definition dequeue_return_wit_1_split_goal_spatial :=
forall (l: (@list Z)) (q: Z) (q_head: Z) (q_head_prev: Z) (q_tail: Z) (q_head_next: Z)  (PreH1 : (q_head_next = 0)) (PreH2 : (q_head_prev = 0)),
  ((&((q)  # "queue" ->ₛ "head")) # Ptr  |-> q_head_next)
  **  ((&((q)  # "queue" ->ₛ "tail")) # Ptr  |-> 0)
  **  (dllseg q_head_next 0 q_head q_tail l )
|--
  (store_queue q l )
.

Definition dequeue_return_wit_2 :=
(
forall (x: Z) (l: (@list Z)) (q: Z) (q_head_prev: Z) (q_tail: Z) (q_head_next: Z) (l0: (@list Z)) (q_head_data: Z) (q_head_next_2: Z)  (PreH1 : (l = ((@cons Z) (q_head_data) (l0)))) (PreH2 : (q_head_next <> 0)) (PreH3 : (q_head_prev = 0)),
  ((&((q)  # "queue" ->ₛ "head")) # Ptr  |-> q_head_next)
  **  ((&((q_head_next)  # "list" ->ₛ "data")) # Int  |-> q_head_data)
  **  ((&((q_head_next)  # "list" ->ₛ "prev")) # Ptr  |-> 0)
  **  ((&((q)  # "queue" ->ₛ "tail")) # Ptr  |-> q_tail)
  **  ((&((q_head_next)  # "list" ->ₛ "next")) # Ptr  |-> q_head_next_2)
  **  (dllseg q_head_next_2 0 q_head_next q_tail l0 )
|--
  “ (x = x) ”
  &&  (store_queue q l )
) \/
(
forall (l: (@list Z)) (q: Z) (q_head_prev: Z) (q_tail: Z) (q_head_next: Z) (l0: (@list Z)) (q_head_data: Z) (q_head_next_2: Z)  (PreH1 : (q_head_data <= INT_MAX)) (PreH2 : (q_head_data >= INT_MIN)) (PreH3 : (l = ((@cons Z) (q_head_data) (l0)))) (PreH4 : (q_head_next <> 0)) (PreH5 : (q_head_prev = 0)),
  ((&((q)  # "queue" ->ₛ "head")) # Ptr  |-> q_head_next)
  **  ((&((q_head_next)  # "list" ->ₛ "data")) # Int  |-> q_head_data)
  **  ((&((q_head_next)  # "list" ->ₛ "prev")) # Ptr  |-> 0)
  **  ((&((q)  # "queue" ->ₛ "tail")) # Ptr  |-> q_tail)
  **  ((&((q_head_next)  # "list" ->ₛ "next")) # Ptr  |-> q_head_next_2)
  **  (dllseg q_head_next_2 0 q_head_next q_tail l0 )
|--
  (store_queue q l )
).

Definition dequeue_return_wit_2_split_goal_spatial :=
forall (l: (@list Z)) (q: Z) (q_head_prev: Z) (q_tail: Z) (q_head_next: Z) (l0: (@list Z)) (q_head_data: Z) (q_head_next_2: Z)  (PreH1 : (q_head_data <= INT_MAX)) (PreH2 : (q_head_data >= INT_MIN)) (PreH3 : (l = ((@cons Z) (q_head_data) (l0)))) (PreH4 : (q_head_next <> 0)) (PreH5 : (q_head_prev = 0)),
  ((&((q)  # "queue" ->ₛ "head")) # Ptr  |-> q_head_next)
  **  ((&((q_head_next)  # "list" ->ₛ "data")) # Int  |-> q_head_data)
  **  ((&((q_head_next)  # "list" ->ₛ "prev")) # Ptr  |-> 0)
  **  ((&((q)  # "queue" ->ₛ "tail")) # Ptr  |-> q_tail)
  **  ((&((q_head_next)  # "list" ->ₛ "next")) # Ptr  |-> q_head_next_2)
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
  ((&((q)  # "queue" ->ₛ "head")) # Ptr  |-> q_head_next)
  **  ((&((q_head)  # "list" ->ₛ "prev")) # Ptr  |-> q_head_prev)
  **  ((&((q_head)  # "list" ->ₛ "data")) # Int  |-> x)
  **  ((&((q)  # "queue" ->ₛ "tail")) # Ptr  |-> q_tail)
  **  ((&((q_head)  # "list" ->ₛ "next")) # Ptr  |-> q_head_next)
  **  (dllseg q_head_next 0 q_head q_tail l )
|--
  “ (q_head_prev = 0) ”
  &&  ((&((q_head)  # "list" ->ₛ "next")) # Ptr  |-> q_head_next)
  **  ((&((q_head)  # "list" ->ₛ "prev")) # Ptr  |-> q_head_prev)
  **  ((&((q_head)  # "list" ->ₛ "data")) # Int  |-> x)
  **  ((&((q)  # "queue" ->ₛ "head")) # Ptr  |-> q_head_next)
  **  ((&((q)  # "queue" ->ₛ "tail")) # Ptr  |-> q_tail)
  **  (dllseg q_head_next 0 q_head q_tail l )
.

Definition dequeue_partial_solve_wit_3 :=
forall (l: (@list Z)) (q: Z) (q_head: Z) (q_head_prev: Z) (q_tail: Z) (q_head_next: Z)  (PreH1 : (q_head_next <> 0)) (PreH2 : (q_head_prev = 0)),
  ((&((q)  # "queue" ->ₛ "head")) # Ptr  |-> q_head_next)
  **  ((&((q)  # "queue" ->ₛ "tail")) # Ptr  |-> q_tail)
  **  (dllseg q_head_next 0 q_head q_tail l )
|--
  “ (q_head_next <> 0) ”
  &&  “ (q_head_next <> 0) ”
  &&  “ (q_head_prev = 0) ”
  &&  ((&((q)  # "queue" ->ₛ "head")) # Ptr  |-> q_head_next)
  **  ((&((q)  # "queue" ->ₛ "tail")) # Ptr  |-> q_tail)
  **  (dllseg q_head_next 0 q_head q_tail l )
.

Definition dequeue_which_implies_wit_1 :=
(
forall (x: Z) (l: (@list Z)) (q: Z) ,
  (store_queue q ((@cons Z) (x) (l)) )
|--
  EX (q_head: Z)  (q_head_prev: Z)  (q_tail: Z)  (q_head_next: Z) ,
  “ (q_head_prev = 0) ”
  &&  ((&((q)  # "queue" ->ₛ "head")) # Ptr  |-> q_head)
  **  ((&((q_head)  # "list" ->ₛ "prev")) # Ptr  |-> q_head_prev)
  **  ((&((q_head)  # "list" ->ₛ "data")) # Int  |-> x)
  **  ((&((q)  # "queue" ->ₛ "tail")) # Ptr  |-> q_tail)
  **  ((&((q_head)  # "list" ->ₛ "next")) # Ptr  |-> q_head_next)
  **  (dllseg q_head_next 0 q_head q_tail l )
) \/
(
forall (x: Z) (l: (@list Z)) (q: Z) ,
  (store_queue q ((@cons Z) (x) (l)) )
|--
  EX (q_head: Z)  (q_tail: Z)  (q_head_next: Z) ,
  ((&((q)  # "queue" ->ₛ "head")) # Ptr  |-> q_head)
  **  ((&((q_head)  # "list" ->ₛ "prev")) # Ptr  |-> 0)
  **  ((&((q_head)  # "list" ->ₛ "data")) # Int  |-> x)
  **  ((&((q)  # "queue" ->ₛ "tail")) # Ptr  |-> q_tail)
  **  ((&((q_head)  # "list" ->ₛ "next")) # Ptr  |-> q_head_next)
  **  (dllseg q_head_next 0 q_head q_tail l )
).

Definition dequeue_which_implies_wit_2 :=
(
forall (l: (@list Z)) (q: Z) (q_head: Z) (q_tail: Z) (p: Z)  (PreH1 : (q_head <> 0)),
  ((&((q)  # "queue" ->ₛ "head")) # Ptr  |-> q_head)
  **  ((&((q)  # "queue" ->ₛ "tail")) # Ptr  |-> q_tail)
  **  (dllseg q_head 0 p q_tail l )
|--
  EX (l0: (@list Z))  (q_head_data: Z)  (q_head_next: Z) ,
  “ (l = ((@cons Z) (q_head_data) (l0))) ”
  &&  ((&((q)  # "queue" ->ₛ "head")) # Ptr  |-> q_head)
  **  ((&((q_head)  # "list" ->ₛ "data")) # Int  |-> q_head_data)
  **  ((&((q_head)  # "list" ->ₛ "prev")) # Ptr  |-> p)
  **  ((&((q)  # "queue" ->ₛ "tail")) # Ptr  |-> q_tail)
  **  ((&((q_head)  # "list" ->ₛ "next")) # Ptr  |-> q_head_next)
  **  (dllseg q_head_next 0 q_head q_tail l0 )
) \/
(
forall (l: (@list Z)) (q_head: Z) (q_tail: Z) (p: Z)  (PreH1 : (q_head <> 0)),
  (dllseg q_head 0 p q_tail l )
|--
  EX (l0: (@list Z))  (q_head_data: Z)  (q_head_next: Z) ,
  “ (l = ((@cons Z) (q_head_data) (l0))) ”
  &&  ((&((q_head)  # "list" ->ₛ "data")) # Int  |-> q_head_data)
  **  ((&((q_head)  # "list" ->ₛ "prev")) # Ptr  |-> p)
  **  ((&((q_head)  # "list" ->ₛ "next")) # Ptr  |-> q_head_next)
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
