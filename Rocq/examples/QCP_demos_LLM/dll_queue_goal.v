From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_LLM.dll_queue_lib.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import dll_queue_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import dll_queue_strategy_proof.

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
forall (l: (@list Z)) (q: Z) (x: Z) (qhead: Z) (qtail: Z) (retval: Z)  (PreH1 : (retval <> 0)),
  ((&((retval)  # "list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval)  # "list" ->ₛ "prev")) # Ptr  |-> 0)
  **  ((&((retval)  # "list" ->ₛ "data")) # Int  |-> x)
  **  ((( &( "p" ) )) # Ptr  |-> retval)
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  (dllseg qhead 0 0 qtail l )
  **  ((&((q)  # "queue" ->ₛ "head")) # Ptr  |-> qhead)
  **  ((&((q)  # "queue" ->ₛ "tail")) # Ptr  |-> qtail)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition enqueue_safety_wit_2 :=
forall (l: (@list Z)) (q: Z) (x: Z) (qhead: Z) (qtail: Z) (retval: Z)  (PreH1 : (qhead = 0)) (PreH2 : (retval <> 0)),
  ((&((retval)  # "list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval)  # "list" ->ₛ "prev")) # Ptr  |-> 0)
  **  ((&((retval)  # "list" ->ₛ "data")) # Int  |-> x)
  **  ((( &( "p" ) )) # Ptr  |-> retval)
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  (dllseg qhead 0 0 qtail l )
  **  ((&((q)  # "queue" ->ₛ "head")) # Ptr  |-> retval)
  **  ((&((q)  # "queue" ->ₛ "tail")) # Ptr  |-> retval)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition enqueue_safety_wit_3 :=
forall (l: (@list Z)) (q: Z) (x: Z) (qhead: Z) (qtail: Z) (retval: Z)  (PreH1 : (qhead = 0)) (PreH2 : (retval <> 0)),
  ((&((retval)  # "list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval)  # "list" ->ₛ "prev")) # Ptr  |-> 0)
  **  ((&((retval)  # "list" ->ₛ "data")) # Int  |-> x)
  **  ((( &( "p" ) )) # Ptr  |-> retval)
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  (dllseg qhead 0 0 qtail l )
  **  ((&((q)  # "queue" ->ₛ "head")) # Ptr  |-> retval)
  **  ((&((q)  # "queue" ->ₛ "tail")) # Ptr  |-> retval)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition enqueue_safety_wit_4 :=
forall (l: (@list Z)) (q: Z) (x: Z) (l0: (@list Z)) (qtailv: Z) (qtail: Z) (qhead: Z) (qtailnext: Z) (qtailprev: Z) (p: Z)  (PreH1 : (p <> 0)) (PreH2 : (qtail <> 0)) (PreH3 : (qhead <> 0)) (PreH4 : (l = ((@app Z) (l0) (((@cons Z) (qtailv) ((@nil Z))))))) (PreH5 : (qtailnext = 0)),
  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  (dllseg qhead qtail 0 qtailprev l0 )
  **  ((&((q)  # "queue" ->ₛ "tail")) # Ptr  |-> p)
  **  ((&((q)  # "queue" ->ₛ "head")) # Ptr  |-> qhead)
  **  ((&((qtail)  # "list" ->ₛ "next")) # Ptr  |-> p)
  **  ((&((qtail)  # "list" ->ₛ "prev")) # Ptr  |-> qtailprev)
  **  ((&((qtail)  # "list" ->ₛ "data")) # Int  |-> qtailv)
  **  ((&((p)  # "list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((p)  # "list" ->ₛ "prev")) # Ptr  |-> qtail)
  **  ((&((p)  # "list" ->ₛ "data")) # Int  |-> x)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition enqueue_entail_wit_1 :=
(
forall (l: (@list Z)) (q: Z) ,
  (store_queue q l )
|--
  EX (qhead: Z)  (qtail: Z) ,
  (dllseg qhead 0 0 qtail l )
  **  ((&((q)  # "queue" ->ₛ "head")) # Ptr  |-> qhead)
  **  ((&((q)  # "queue" ->ₛ "tail")) # Ptr  |-> qtail)
) \/
(
forall (l: (@list Z)) (q: Z) ,
  (store_queue q l )
|--
  EX (qhead: Z)  (qtail: Z) ,
  (dllseg qhead 0 0 qtail l )
  **  ((&((q)  # "queue" ->ₛ "head")) # Ptr  |-> qhead)
  **  ((&((q)  # "queue" ->ₛ "tail")) # Ptr  |-> qtail)
).

Definition enqueue_entail_wit_2 :=
(
forall (l: (@list Z)) (q: Z) (x: Z) (qhead: Z) (qtail: Z) (retval: Z)  (PreH1 : (qhead <> 0)) (PreH2 : (retval <> 0)),
  ((&((retval)  # "list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval)  # "list" ->ₛ "prev")) # Ptr  |-> 0)
  **  ((&((retval)  # "list" ->ₛ "data")) # Int  |-> x)
  **  (dllseg qhead 0 0 qtail l )
  **  ((&((q)  # "queue" ->ₛ "head")) # Ptr  |-> qhead)
  **  ((&((q)  # "queue" ->ₛ "tail")) # Ptr  |-> qtail)
|--
  EX (l0: (@list Z))  (qtailv: Z)  (qtail_2: Z)  (qhead_2: Z)  (qtailnext: Z)  (qtailprev: Z) ,
  “ (retval <> 0) ”
  &&  “ (qtail_2 <> 0) ”
  &&  “ (qhead_2 <> 0) ”
  &&  “ (l = ((@app Z) (l0) (((@cons Z) (qtailv) ((@nil Z)))))) ”
  &&  “ (qtailnext = 0) ”
  &&  (dllseg qhead_2 qtail_2 0 qtailprev l0 )
  **  ((&((q)  # "queue" ->ₛ "tail")) # Ptr  |-> qtail_2)
  **  ((&((q)  # "queue" ->ₛ "head")) # Ptr  |-> qhead_2)
  **  ((&((qtail_2)  # "list" ->ₛ "next")) # Ptr  |-> qtailnext)
  **  ((&((qtail_2)  # "list" ->ₛ "prev")) # Ptr  |-> qtailprev)
  **  ((&((qtail_2)  # "list" ->ₛ "data")) # Int  |-> qtailv)
  **  ((&((retval)  # "list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval)  # "list" ->ₛ "prev")) # Ptr  |-> 0)
  **  ((&((retval)  # "list" ->ₛ "data")) # Int  |-> x)
) \/
(
forall (l: (@list Z)) (qhead: Z) (qtail: Z) (retval: Z)  (PreH1 : (qhead <> 0)) (PreH2 : (retval <> 0)),
  (dllseg qhead 0 0 qtail l )
|--
  EX (l0: (@list Z))  (qtailv: Z)  (qtailprev: Z) ,
  “ (retval <> 0) ”
  &&  “ (qtail <> 0) ”
  &&  “ (qhead <> 0) ”
  &&  “ (l = ((@app Z) (l0) (((@cons Z) (qtailv) ((@nil Z)))))) ”
  &&  (dllseg qhead qtail 0 qtailprev l0 )
  **  ((&((qtail)  # "list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((qtail)  # "list" ->ₛ "prev")) # Ptr  |-> qtailprev)
  **  ((&((qtail)  # "list" ->ₛ "data")) # Int  |-> qtailv)
).

Definition enqueue_return_wit_1 :=
(
forall (l: (@list Z)) (q: Z) (x: Z) (qhead: Z) (qtail: Z) (retval: Z)  (PreH1 : (qhead = 0)) (PreH2 : (retval <> 0)),
  ((&((retval)  # "list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval)  # "list" ->ₛ "prev")) # Ptr  |-> 0)
  **  ((&((retval)  # "list" ->ₛ "data")) # Int  |-> x)
  **  (dllseg qhead 0 0 qtail l )
  **  ((&((q)  # "queue" ->ₛ "head")) # Ptr  |-> retval)
  **  ((&((q)  # "queue" ->ₛ "tail")) # Ptr  |-> retval)
|--
  (store_queue q ((@app Z) (l) (((@cons Z) (x) ((@nil Z))))) )
) \/
(
forall (l: (@list Z)) (q: Z) (x: Z) (qhead: Z) (qtail: Z) (retval: Z)  (PreH1 : (x <= INT_MAX)) (PreH2 : (x >= INT_MIN)) (PreH3 : (qhead = 0)) (PreH4 : (retval <> 0)),
  ((&((retval)  # "list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval)  # "list" ->ₛ "prev")) # Ptr  |-> 0)
  **  ((&((retval)  # "list" ->ₛ "data")) # Int  |-> x)
  **  (dllseg qhead 0 0 qtail l )
  **  ((&((q)  # "queue" ->ₛ "head")) # Ptr  |-> retval)
  **  ((&((q)  # "queue" ->ₛ "tail")) # Ptr  |-> retval)
|--
  (store_queue q ((@app Z) (l) (((@cons Z) (x) ((@nil Z))))) )
).

Definition enqueue_return_wit_1_split_goal_spatial :=
forall (l: (@list Z)) (q: Z) (x: Z) (qhead: Z) (qtail: Z) (retval: Z)  (PreH1 : (x <= INT_MAX)) (PreH2 : (x >= INT_MIN)) (PreH3 : (qhead = 0)) (PreH4 : (retval <> 0)),
  ((&((retval)  # "list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval)  # "list" ->ₛ "prev")) # Ptr  |-> 0)
  **  ((&((retval)  # "list" ->ₛ "data")) # Int  |-> x)
  **  (dllseg qhead 0 0 qtail l )
  **  ((&((q)  # "queue" ->ₛ "head")) # Ptr  |-> retval)
  **  ((&((q)  # "queue" ->ₛ "tail")) # Ptr  |-> retval)
|--
  (store_queue q ((@app Z) (l) (((@cons Z) (x) ((@nil Z))))) )
.

Definition enqueue_return_wit_2 :=
(
forall (l: (@list Z)) (q: Z) (x: Z) (l0: (@list Z)) (qtailv: Z) (qtail: Z) (qhead: Z) (qtailnext: Z) (qtailprev: Z) (p: Z)  (PreH1 : (p <> 0)) (PreH2 : (qtail <> 0)) (PreH3 : (qhead <> 0)) (PreH4 : (l = ((@app Z) (l0) (((@cons Z) (qtailv) ((@nil Z))))))) (PreH5 : (qtailnext = 0)),
  (dllseg qhead qtail 0 qtailprev l0 )
  **  ((&((q)  # "queue" ->ₛ "tail")) # Ptr  |-> p)
  **  ((&((q)  # "queue" ->ₛ "head")) # Ptr  |-> qhead)
  **  ((&((qtail)  # "list" ->ₛ "next")) # Ptr  |-> p)
  **  ((&((qtail)  # "list" ->ₛ "prev")) # Ptr  |-> qtailprev)
  **  ((&((qtail)  # "list" ->ₛ "data")) # Int  |-> qtailv)
  **  ((&((p)  # "list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((p)  # "list" ->ₛ "prev")) # Ptr  |-> qtail)
  **  ((&((p)  # "list" ->ₛ "data")) # Int  |-> x)
|--
  (store_queue q ((@app Z) (l) (((@cons Z) (x) ((@nil Z))))) )
) \/
(
forall (l: (@list Z)) (q: Z) (x: Z) (l0: (@list Z)) (qtailv: Z) (qtail: Z) (qhead: Z) (qtailnext: Z) (qtailprev: Z) (p: Z)  (PreH1 : (x <= INT_MAX)) (PreH2 : (qtailv <= INT_MAX)) (PreH3 : (x >= INT_MIN)) (PreH4 : (qtailv >= INT_MIN)) (PreH5 : (p <> 0)) (PreH6 : (qtail <> 0)) (PreH7 : (qhead <> 0)) (PreH8 : (l = ((@app Z) (l0) (((@cons Z) (qtailv) ((@nil Z))))))) (PreH9 : (qtailnext = 0)),
  (dllseg qhead qtail 0 qtailprev l0 )
  **  ((&((q)  # "queue" ->ₛ "tail")) # Ptr  |-> p)
  **  ((&((q)  # "queue" ->ₛ "head")) # Ptr  |-> qhead)
  **  ((&((qtail)  # "list" ->ₛ "next")) # Ptr  |-> p)
  **  ((&((qtail)  # "list" ->ₛ "prev")) # Ptr  |-> qtailprev)
  **  ((&((qtail)  # "list" ->ₛ "data")) # Int  |-> qtailv)
  **  ((&((p)  # "list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((p)  # "list" ->ₛ "prev")) # Ptr  |-> qtail)
  **  ((&((p)  # "list" ->ₛ "data")) # Int  |-> x)
|--
  (store_queue q ((@app Z) (l) (((@cons Z) (x) ((@nil Z))))) )
).

Definition enqueue_return_wit_2_split_goal_spatial :=
forall (l: (@list Z)) (q: Z) (x: Z) (l0: (@list Z)) (qtailv: Z) (qtail: Z) (qhead: Z) (qtailnext: Z) (qtailprev: Z) (p: Z)  (PreH1 : (x <= INT_MAX)) (PreH2 : (qtailv <= INT_MAX)) (PreH3 : (x >= INT_MIN)) (PreH4 : (qtailv >= INT_MIN)) (PreH5 : (p <> 0)) (PreH6 : (qtail <> 0)) (PreH7 : (qhead <> 0)) (PreH8 : (l = ((@app Z) (l0) (((@cons Z) (qtailv) ((@nil Z))))))) (PreH9 : (qtailnext = 0)),
  (dllseg qhead qtail 0 qtailprev l0 )
  **  ((&((q)  # "queue" ->ₛ "tail")) # Ptr  |-> p)
  **  ((&((q)  # "queue" ->ₛ "head")) # Ptr  |-> qhead)
  **  ((&((qtail)  # "list" ->ₛ "next")) # Ptr  |-> p)
  **  ((&((qtail)  # "list" ->ₛ "prev")) # Ptr  |-> qtailprev)
  **  ((&((qtail)  # "list" ->ₛ "data")) # Int  |-> qtailv)
  **  ((&((p)  # "list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((p)  # "list" ->ₛ "prev")) # Ptr  |-> qtail)
  **  ((&((p)  # "list" ->ₛ "data")) # Int  |-> x)
|--
  (store_queue q ((@app Z) (l) (((@cons Z) (x) ((@nil Z))))) )
.

Definition enqueue_partial_solve_wit_1 :=
forall (l: (@list Z)) (q: Z) (qhead: Z) (qtail: Z) ,
  (dllseg qhead 0 0 qtail l )
  **  ((&((q)  # "queue" ->ₛ "head")) # Ptr  |-> qhead)
  **  ((&((q)  # "queue" ->ₛ "tail")) # Ptr  |-> qtail)
|--
  (dllseg qhead 0 0 qtail l )
  **  ((&((q)  # "queue" ->ₛ "head")) # Ptr  |-> qhead)
  **  ((&((q)  # "queue" ->ₛ "tail")) # Ptr  |-> qtail)
.

(*----- Function dequeue -----*)

Definition dequeue_safety_wit_1 :=
forall (x: Z) (l: (@list Z)) (q: Z) (qhead: Z) (qtail: Z) (qheadnext: Z)  (PreH1 : (qhead <> 0)),
  ((( &( "x0" ) )) # Int  |-> x)
  **  ((( &( "p" ) )) # Ptr  |-> qhead)
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  (dllseg qheadnext 0 qhead qtail l )
  **  ((&((q)  # "queue" ->ₛ "head")) # Ptr  |-> qheadnext)
  **  ((&((q)  # "queue" ->ₛ "tail")) # Ptr  |-> qtail)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition dequeue_safety_wit_2 :=
forall (x: Z) (l: (@list Z)) (q: Z) (qhead: Z) (qtail: Z) (qheadnext: Z)  (PreH1 : (qheadnext = 0)) (PreH2 : (qhead <> 0)),
  ((( &( "x0" ) )) # Int  |-> x)
  **  ((( &( "p" ) )) # Ptr  |-> qhead)
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  (dllseg qheadnext 0 qhead qtail l )
  **  ((&((q)  # "queue" ->ₛ "head")) # Ptr  |-> qheadnext)
  **  ((&((q)  # "queue" ->ₛ "tail")) # Ptr  |-> qtail)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition dequeue_safety_wit_3 :=
forall (x: Z) (l: (@list Z)) (q: Z) (qhead: Z) (qtail: Z) (headv: Z) (qheadnext: Z) (l0: (@list Z)) (p: Z)  (PreH1 : (qhead <> 0)) (PreH2 : (l = ((@cons Z) (headv) (l0)))),
  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((( &( "x0" ) )) # Int  |-> x)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((&((qhead)  # "list" ->ₛ "prev")) # Ptr  |-> p)
  **  ((&((qhead)  # "list" ->ₛ "data")) # Int  |-> headv)
  **  ((&((qhead)  # "list" ->ₛ "next")) # Ptr  |-> qheadnext)
  **  (dllseg qheadnext 0 qhead qtail l0 )
  **  ((&((q)  # "queue" ->ₛ "head")) # Ptr  |-> qhead)
  **  ((&((q)  # "queue" ->ₛ "tail")) # Ptr  |-> qtail)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition dequeue_entail_wit_1 :=
(
forall (x: Z) (l: (@list Z)) (q: Z) ,
  (store_queue q ((@cons Z) (x) (l)) )
|--
  EX (qhead: Z)  (qtail: Z)  (qheadnext: Z) ,
  “ (qhead <> 0) ”
  &&  ((&((qhead)  # "list" ->ₛ "prev")) # Ptr  |-> 0)
  **  ((&((qhead)  # "list" ->ₛ "data")) # Int  |-> x)
  **  ((&((qhead)  # "list" ->ₛ "next")) # Ptr  |-> qheadnext)
  **  (dllseg qheadnext 0 qhead qtail l )
  **  ((&((q)  # "queue" ->ₛ "head")) # Ptr  |-> qhead)
  **  ((&((q)  # "queue" ->ₛ "tail")) # Ptr  |-> qtail)
) \/
(
forall (x: Z) (l: (@list Z)) (q: Z) ,
  (store_queue q ((@cons Z) (x) (l)) )
|--
  EX (qhead: Z)  (qtail: Z)  (qheadnext: Z) ,
  “ (qhead <> 0) ”
  &&  ((&((qhead)  # "list" ->ₛ "prev")) # Ptr  |-> 0)
  **  ((&((qhead)  # "list" ->ₛ "data")) # Int  |-> x)
  **  ((&((qhead)  # "list" ->ₛ "next")) # Ptr  |-> qheadnext)
  **  (dllseg qheadnext 0 qhead qtail l )
  **  ((&((q)  # "queue" ->ₛ "head")) # Ptr  |-> qhead)
  **  ((&((q)  # "queue" ->ₛ "tail")) # Ptr  |-> qtail)
).

Definition dequeue_entail_wit_2 :=
(
forall (l: (@list Z)) (q: Z) (qhead: Z) (qtail: Z) (qheadnext: Z)  (PreH1 : (qheadnext <> 0)) (PreH2 : (qhead <> 0)),
  (dllseg qheadnext 0 qhead qtail l )
  **  ((&((q)  # "queue" ->ₛ "head")) # Ptr  |-> qheadnext)
  **  ((&((q)  # "queue" ->ₛ "tail")) # Ptr  |-> qtail)
|--
  EX (qhead_2: Z)  (qtail_2: Z)  (headv: Z)  (qheadnext_2: Z)  (l0: (@list Z)) ,
  “ (qhead_2 <> 0) ”
  &&  “ (l = ((@cons Z) (headv) (l0))) ”
  &&  ((&((qhead_2)  # "list" ->ₛ "prev")) # Ptr  |-> qhead)
  **  ((&((qhead_2)  # "list" ->ₛ "data")) # Int  |-> headv)
  **  ((&((qhead_2)  # "list" ->ₛ "next")) # Ptr  |-> qheadnext_2)
  **  (dllseg qheadnext_2 0 qhead_2 qtail_2 l0 )
  **  ((&((q)  # "queue" ->ₛ "head")) # Ptr  |-> qhead_2)
  **  ((&((q)  # "queue" ->ₛ "tail")) # Ptr  |-> qtail_2)
) \/
(
forall (l: (@list Z)) (qhead: Z) (qtail: Z) (qheadnext: Z)  (PreH1 : (qheadnext <> 0)) (PreH2 : (qhead <> 0)),
  (dllseg qheadnext 0 qhead qtail l )
|--
  EX (headv: Z)  (qheadnext_2: Z)  (l0: (@list Z)) ,
  “ (qheadnext <> 0) ”
  &&  “ (l = ((@cons Z) (headv) (l0))) ”
  &&  ((&((qheadnext)  # "list" ->ₛ "prev")) # Ptr  |-> qhead)
  **  ((&((qheadnext)  # "list" ->ₛ "data")) # Int  |-> headv)
  **  ((&((qheadnext)  # "list" ->ₛ "next")) # Ptr  |-> qheadnext_2)
  **  (dllseg qheadnext_2 0 qheadnext qtail l0 )
).

Definition dequeue_return_wit_1 :=
(
forall (x: Z) (l: (@list Z)) (q: Z) (qhead: Z) (qtail: Z) (qheadnext: Z)  (PreH1 : (qheadnext = 0)) (PreH2 : (qhead <> 0)),
  (dllseg qheadnext 0 qhead qtail l )
  **  ((&((q)  # "queue" ->ₛ "head")) # Ptr  |-> qheadnext)
  **  ((&((q)  # "queue" ->ₛ "tail")) # Ptr  |-> 0)
|--
  “ (x = x) ”
  &&  (store_queue q l )
) \/
(
forall (l: (@list Z)) (q: Z) (qhead: Z) (qtail: Z) (qheadnext: Z)  (PreH1 : (qheadnext = 0)) (PreH2 : (qhead <> 0)),
  (dllseg qheadnext 0 qhead qtail l )
  **  ((&((q)  # "queue" ->ₛ "head")) # Ptr  |-> qheadnext)
  **  ((&((q)  # "queue" ->ₛ "tail")) # Ptr  |-> 0)
|--
  (store_queue q l )
).

Definition dequeue_return_wit_1_split_goal_spatial :=
forall (l: (@list Z)) (q: Z) (qhead: Z) (qtail: Z) (qheadnext: Z)  (PreH1 : (qheadnext = 0)) (PreH2 : (qhead <> 0)),
  (dllseg qheadnext 0 qhead qtail l )
  **  ((&((q)  # "queue" ->ₛ "head")) # Ptr  |-> qheadnext)
  **  ((&((q)  # "queue" ->ₛ "tail")) # Ptr  |-> 0)
|--
  (store_queue q l )
.

Definition dequeue_return_wit_2 :=
(
forall (x: Z) (l: (@list Z)) (q: Z) (qhead: Z) (qtail: Z) (headv: Z) (qheadnext: Z) (l0: (@list Z))  (PreH1 : (qhead <> 0)) (PreH2 : (l = ((@cons Z) (headv) (l0)))),
  ((&((qhead)  # "list" ->ₛ "prev")) # Ptr  |-> 0)
  **  ((&((qhead)  # "list" ->ₛ "data")) # Int  |-> headv)
  **  ((&((qhead)  # "list" ->ₛ "next")) # Ptr  |-> qheadnext)
  **  (dllseg qheadnext 0 qhead qtail l0 )
  **  ((&((q)  # "queue" ->ₛ "head")) # Ptr  |-> qhead)
  **  ((&((q)  # "queue" ->ₛ "tail")) # Ptr  |-> qtail)
|--
  “ (x = x) ”
  &&  (store_queue q l )
) \/
(
forall (l: (@list Z)) (q: Z) (qhead: Z) (qtail: Z) (headv: Z) (qheadnext: Z) (l0: (@list Z))  (PreH1 : (headv <= INT_MAX)) (PreH2 : (headv >= INT_MIN)) (PreH3 : (qhead <> 0)) (PreH4 : (l = ((@cons Z) (headv) (l0)))),
  ((&((qhead)  # "list" ->ₛ "prev")) # Ptr  |-> 0)
  **  ((&((qhead)  # "list" ->ₛ "data")) # Int  |-> headv)
  **  ((&((qhead)  # "list" ->ₛ "next")) # Ptr  |-> qheadnext)
  **  (dllseg qheadnext 0 qhead qtail l0 )
  **  ((&((q)  # "queue" ->ₛ "head")) # Ptr  |-> qhead)
  **  ((&((q)  # "queue" ->ₛ "tail")) # Ptr  |-> qtail)
|--
  (store_queue q l )
).

Definition dequeue_return_wit_2_split_goal_spatial :=
forall (l: (@list Z)) (q: Z) (qhead: Z) (qtail: Z) (headv: Z) (qheadnext: Z) (l0: (@list Z))  (PreH1 : (headv <= INT_MAX)) (PreH2 : (headv >= INT_MIN)) (PreH3 : (qhead <> 0)) (PreH4 : (l = ((@cons Z) (headv) (l0)))),
  ((&((qhead)  # "list" ->ₛ "prev")) # Ptr  |-> 0)
  **  ((&((qhead)  # "list" ->ₛ "data")) # Int  |-> headv)
  **  ((&((qhead)  # "list" ->ₛ "next")) # Ptr  |-> qheadnext)
  **  (dllseg qheadnext 0 qhead qtail l0 )
  **  ((&((q)  # "queue" ->ₛ "head")) # Ptr  |-> qhead)
  **  ((&((q)  # "queue" ->ₛ "tail")) # Ptr  |-> qtail)
|--
  (store_queue q l )
.

Definition dequeue_partial_solve_wit_1 :=
forall (x: Z) (l: (@list Z)) (q: Z) (qhead: Z) (qtail: Z) (qheadnext: Z)  (PreH1 : (qhead <> 0)),
  ((&((qhead)  # "list" ->ₛ "prev")) # Ptr  |-> 0)
  **  ((&((qhead)  # "list" ->ₛ "data")) # Int  |-> x)
  **  ((&((qhead)  # "list" ->ₛ "next")) # Ptr  |-> qheadnext)
  **  (dllseg qheadnext 0 qhead qtail l )
  **  ((&((q)  # "queue" ->ₛ "head")) # Ptr  |-> qheadnext)
  **  ((&((q)  # "queue" ->ₛ "tail")) # Ptr  |-> qtail)
|--
  “ (qhead <> 0) ”
  &&  ((&((qhead)  # "list" ->ₛ "next")) # Ptr  |-> qheadnext)
  **  ((&((qhead)  # "list" ->ₛ "prev")) # Ptr  |-> 0)
  **  ((&((qhead)  # "list" ->ₛ "data")) # Int  |-> x)
  **  (dllseg qheadnext 0 qhead qtail l )
  **  ((&((q)  # "queue" ->ₛ "head")) # Ptr  |-> qheadnext)
  **  ((&((q)  # "queue" ->ₛ "tail")) # Ptr  |-> qtail)
.

Module Type VC_Correct.

Include dll_queue_Strategy_Correct.

Axiom proof_of_enqueue_safety_wit_1 : enqueue_safety_wit_1.
Axiom proof_of_enqueue_safety_wit_2 : enqueue_safety_wit_2.
Axiom proof_of_enqueue_safety_wit_3 : enqueue_safety_wit_3.
Axiom proof_of_enqueue_safety_wit_4 : enqueue_safety_wit_4.
Axiom proof_of_enqueue_entail_wit_1 : enqueue_entail_wit_1.
Axiom proof_of_enqueue_entail_wit_2 : enqueue_entail_wit_2.
Axiom proof_of_enqueue_return_wit_1 : enqueue_return_wit_1.
Axiom proof_of_enqueue_return_wit_2 : enqueue_return_wit_2.
Axiom proof_of_enqueue_partial_solve_wit_1 : enqueue_partial_solve_wit_1.
Axiom proof_of_dequeue_safety_wit_1 : dequeue_safety_wit_1.
Axiom proof_of_dequeue_safety_wit_2 : dequeue_safety_wit_2.
Axiom proof_of_dequeue_safety_wit_3 : dequeue_safety_wit_3.
Axiom proof_of_dequeue_entail_wit_1 : dequeue_entail_wit_1.
Axiom proof_of_dequeue_entail_wit_2 : dequeue_entail_wit_2.
Axiom proof_of_dequeue_return_wit_1 : dequeue_return_wit_1.
Axiom proof_of_dequeue_return_wit_2 : dequeue_return_wit_2.
Axiom proof_of_dequeue_partial_solve_wit_1 : dequeue_partial_solve_wit_1.

End VC_Correct.
