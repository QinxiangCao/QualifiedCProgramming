From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.QCP_demos_LLM Require Import dll_queue_c_program.
From SimpleC.EE.QCP_demos_LLM Require Import dll_queue_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import dll_queue_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import dll_queue_c_program_spec.
Import dll_queue_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_LLM.dll_queue_lib.
Local Open Scope sac_scope.

(*----- Function enqueue -----*)

Definition enqueue_safety_wit_1 :=
forall (l: (@list Z)) (q: Z) (x: Z) (qhead: Z) (qtail: Z) (retval: Z)  (PreH1 : (retval <> 0)),
  ((&(((RE_const (retval) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> 0)
  **  ((&(((RE_const (retval) (FET_struct "list"))) ->ₛ "prev")) # Ptr  |-> 0)
  **  ((&(((RE_const (retval) (FET_struct "list"))) ->ₛ "data")) # Int  |-> x)
  **  ((( &( "p" ) )) # Ptr  |-> retval)
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  (dllseg qhead 0 0 qtail l )
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "head")) # Ptr  |-> qhead)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "tail")) # Ptr  |-> qtail)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition enqueue_safety_wit_2 :=
forall (l: (@list Z)) (q: Z) (x: Z) (qhead: Z) (qtail: Z) (retval: Z)  (PreH1 : (qhead = 0)) (PreH2 : (retval <> 0)),
  ((&(((RE_const (retval) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> 0)
  **  ((&(((RE_const (retval) (FET_struct "list"))) ->ₛ "prev")) # Ptr  |-> 0)
  **  ((&(((RE_const (retval) (FET_struct "list"))) ->ₛ "data")) # Int  |-> x)
  **  ((( &( "p" ) )) # Ptr  |-> retval)
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  (dllseg qhead 0 0 qtail l )
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "head")) # Ptr  |-> retval)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "tail")) # Ptr  |-> retval)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition enqueue_safety_wit_3 :=
forall (l: (@list Z)) (q: Z) (x: Z) (qhead: Z) (qtail: Z) (retval: Z)  (PreH1 : (qhead = 0)) (PreH2 : (retval <> 0)),
  ((&(((RE_const (retval) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> 0)
  **  ((&(((RE_const (retval) (FET_struct "list"))) ->ₛ "prev")) # Ptr  |-> 0)
  **  ((&(((RE_const (retval) (FET_struct "list"))) ->ₛ "data")) # Int  |-> x)
  **  ((( &( "p" ) )) # Ptr  |-> retval)
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  (dllseg qhead 0 0 qtail l )
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "head")) # Ptr  |-> retval)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "tail")) # Ptr  |-> retval)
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
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "tail")) # Ptr  |-> p)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "head")) # Ptr  |-> qhead)
  **  ((&(((RE_const (qtail) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> p)
  **  ((&(((RE_const (qtail) (FET_struct "list"))) ->ₛ "prev")) # Ptr  |-> qtailprev)
  **  ((&(((RE_const (qtail) (FET_struct "list"))) ->ₛ "data")) # Int  |-> qtailv)
  **  ((&(((RE_const (p) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> 0)
  **  ((&(((RE_const (p) (FET_struct "list"))) ->ₛ "prev")) # Ptr  |-> qtail)
  **  ((&(((RE_const (p) (FET_struct "list"))) ->ₛ "data")) # Int  |-> x)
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
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "head")) # Ptr  |-> qhead)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "tail")) # Ptr  |-> qtail)
) \/
(
forall (l: (@list Z)) (q: Z) ,
  (store_queue q l )
|--
  EX (qhead: Z)  (qtail: Z) ,
  (dllseg qhead 0 0 qtail l )
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "head")) # Ptr  |-> qhead)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "tail")) # Ptr  |-> qtail)
).

Definition enqueue_entail_wit_2 :=
(
forall (l: (@list Z)) (q: Z) (x: Z) (qhead: Z) (qtail: Z) (retval: Z)  (PreH1 : (qhead <> 0)) (PreH2 : (retval <> 0)),
  ((&(((RE_const (retval) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> 0)
  **  ((&(((RE_const (retval) (FET_struct "list"))) ->ₛ "prev")) # Ptr  |-> 0)
  **  ((&(((RE_const (retval) (FET_struct "list"))) ->ₛ "data")) # Int  |-> x)
  **  (dllseg qhead 0 0 qtail l )
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "head")) # Ptr  |-> qhead)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "tail")) # Ptr  |-> qtail)
|--
  EX (l0: (@list Z))  (qtailv: Z)  (qtail_2: Z)  (qhead_2: Z)  (qtailnext: Z)  (qtailprev: Z) ,
  “ (retval <> 0) ”
  &&  “ (qtail_2 <> 0) ”
  &&  “ (qhead_2 <> 0) ”
  &&  “ (l = ((@app Z) (l0) (((@cons Z) (qtailv) ((@nil Z)))))) ”
  &&  “ (qtailnext = 0) ”
  &&  (dllseg qhead_2 qtail_2 0 qtailprev l0 )
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "tail")) # Ptr  |-> qtail_2)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "head")) # Ptr  |-> qhead_2)
  **  ((&(((RE_const (qtail_2) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> qtailnext)
  **  ((&(((RE_const (qtail_2) (FET_struct "list"))) ->ₛ "prev")) # Ptr  |-> qtailprev)
  **  ((&(((RE_const (qtail_2) (FET_struct "list"))) ->ₛ "data")) # Int  |-> qtailv)
  **  ((&(((RE_const (retval) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> 0)
  **  ((&(((RE_const (retval) (FET_struct "list"))) ->ₛ "prev")) # Ptr  |-> 0)
  **  ((&(((RE_const (retval) (FET_struct "list"))) ->ₛ "data")) # Int  |-> x)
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
  **  ((&(((RE_const (qtail) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> 0)
  **  ((&(((RE_const (qtail) (FET_struct "list"))) ->ₛ "prev")) # Ptr  |-> qtailprev)
  **  ((&(((RE_const (qtail) (FET_struct "list"))) ->ₛ "data")) # Int  |-> qtailv)
).

Definition enqueue_return_wit_1 :=
(
forall (l: (@list Z)) (q: Z) (x: Z) (qhead: Z) (qtail: Z) (retval: Z)  (PreH1 : (qhead = 0)) (PreH2 : (retval <> 0)),
  ((&(((RE_const (retval) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> 0)
  **  ((&(((RE_const (retval) (FET_struct "list"))) ->ₛ "prev")) # Ptr  |-> 0)
  **  ((&(((RE_const (retval) (FET_struct "list"))) ->ₛ "data")) # Int  |-> x)
  **  (dllseg qhead 0 0 qtail l )
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "head")) # Ptr  |-> retval)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "tail")) # Ptr  |-> retval)
|--
  (store_queue q ((@app Z) (l) (((@cons Z) (x) ((@nil Z))))) )
) \/
(
forall (l: (@list Z)) (q: Z) (x: Z) (qhead: Z) (qtail: Z) (retval: Z)  (PreH1 : (x <= INT_MAX)) (PreH2 : (x >= INT_MIN)) (PreH3 : (qhead = 0)) (PreH4 : (retval <> 0)),
  ((&(((RE_const (retval) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> 0)
  **  ((&(((RE_const (retval) (FET_struct "list"))) ->ₛ "prev")) # Ptr  |-> 0)
  **  ((&(((RE_const (retval) (FET_struct "list"))) ->ₛ "data")) # Int  |-> x)
  **  (dllseg qhead 0 0 qtail l )
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "head")) # Ptr  |-> retval)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "tail")) # Ptr  |-> retval)
|--
  (store_queue q ((@app Z) (l) (((@cons Z) (x) ((@nil Z))))) )
).

Definition enqueue_return_wit_1_split_goal_spatial :=
forall (l: (@list Z)) (q: Z) (x: Z) (qhead: Z) (qtail: Z) (retval: Z)  (PreH1 : (x <= INT_MAX)) (PreH2 : (x >= INT_MIN)) (PreH3 : (qhead = 0)) (PreH4 : (retval <> 0)),
  ((&(((RE_const (retval) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> 0)
  **  ((&(((RE_const (retval) (FET_struct "list"))) ->ₛ "prev")) # Ptr  |-> 0)
  **  ((&(((RE_const (retval) (FET_struct "list"))) ->ₛ "data")) # Int  |-> x)
  **  (dllseg qhead 0 0 qtail l )
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "head")) # Ptr  |-> retval)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "tail")) # Ptr  |-> retval)
|--
  (store_queue q ((@app Z) (l) (((@cons Z) (x) ((@nil Z))))) )
.

Definition enqueue_return_wit_2 :=
(
forall (l: (@list Z)) (q: Z) (x: Z) (l0: (@list Z)) (qtailv: Z) (qtail: Z) (qhead: Z) (qtailnext: Z) (qtailprev: Z) (p: Z)  (PreH1 : (p <> 0)) (PreH2 : (qtail <> 0)) (PreH3 : (qhead <> 0)) (PreH4 : (l = ((@app Z) (l0) (((@cons Z) (qtailv) ((@nil Z))))))) (PreH5 : (qtailnext = 0)),
  (dllseg qhead qtail 0 qtailprev l0 )
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "tail")) # Ptr  |-> p)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "head")) # Ptr  |-> qhead)
  **  ((&(((RE_const (qtail) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> p)
  **  ((&(((RE_const (qtail) (FET_struct "list"))) ->ₛ "prev")) # Ptr  |-> qtailprev)
  **  ((&(((RE_const (qtail) (FET_struct "list"))) ->ₛ "data")) # Int  |-> qtailv)
  **  ((&(((RE_const (p) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> 0)
  **  ((&(((RE_const (p) (FET_struct "list"))) ->ₛ "prev")) # Ptr  |-> qtail)
  **  ((&(((RE_const (p) (FET_struct "list"))) ->ₛ "data")) # Int  |-> x)
|--
  (store_queue q ((@app Z) (l) (((@cons Z) (x) ((@nil Z))))) )
) \/
(
forall (l: (@list Z)) (q: Z) (x: Z) (l0: (@list Z)) (qtailv: Z) (qtail: Z) (qhead: Z) (qtailnext: Z) (qtailprev: Z) (p: Z)  (PreH1 : (x <= INT_MAX)) (PreH2 : (qtailv <= INT_MAX)) (PreH3 : (x >= INT_MIN)) (PreH4 : (qtailv >= INT_MIN)) (PreH5 : (p <> 0)) (PreH6 : (qtail <> 0)) (PreH7 : (qhead <> 0)) (PreH8 : (l = ((@app Z) (l0) (((@cons Z) (qtailv) ((@nil Z))))))) (PreH9 : (qtailnext = 0)),
  (dllseg qhead qtail 0 qtailprev l0 )
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "tail")) # Ptr  |-> p)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "head")) # Ptr  |-> qhead)
  **  ((&(((RE_const (qtail) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> p)
  **  ((&(((RE_const (qtail) (FET_struct "list"))) ->ₛ "prev")) # Ptr  |-> qtailprev)
  **  ((&(((RE_const (qtail) (FET_struct "list"))) ->ₛ "data")) # Int  |-> qtailv)
  **  ((&(((RE_const (p) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> 0)
  **  ((&(((RE_const (p) (FET_struct "list"))) ->ₛ "prev")) # Ptr  |-> qtail)
  **  ((&(((RE_const (p) (FET_struct "list"))) ->ₛ "data")) # Int  |-> x)
|--
  (store_queue q ((@app Z) (l) (((@cons Z) (x) ((@nil Z))))) )
).

Definition enqueue_return_wit_2_split_goal_spatial :=
forall (l: (@list Z)) (q: Z) (x: Z) (l0: (@list Z)) (qtailv: Z) (qtail: Z) (qhead: Z) (qtailnext: Z) (qtailprev: Z) (p: Z)  (PreH1 : (x <= INT_MAX)) (PreH2 : (qtailv <= INT_MAX)) (PreH3 : (x >= INT_MIN)) (PreH4 : (qtailv >= INT_MIN)) (PreH5 : (p <> 0)) (PreH6 : (qtail <> 0)) (PreH7 : (qhead <> 0)) (PreH8 : (l = ((@app Z) (l0) (((@cons Z) (qtailv) ((@nil Z))))))) (PreH9 : (qtailnext = 0)),
  (dllseg qhead qtail 0 qtailprev l0 )
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "tail")) # Ptr  |-> p)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "head")) # Ptr  |-> qhead)
  **  ((&(((RE_const (qtail) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> p)
  **  ((&(((RE_const (qtail) (FET_struct "list"))) ->ₛ "prev")) # Ptr  |-> qtailprev)
  **  ((&(((RE_const (qtail) (FET_struct "list"))) ->ₛ "data")) # Int  |-> qtailv)
  **  ((&(((RE_const (p) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> 0)
  **  ((&(((RE_const (p) (FET_struct "list"))) ->ₛ "prev")) # Ptr  |-> qtail)
  **  ((&(((RE_const (p) (FET_struct "list"))) ->ₛ "data")) # Int  |-> x)
|--
  (store_queue q ((@app Z) (l) (((@cons Z) (x) ((@nil Z))))) )
.

Definition enqueue_partial_solve_wit_1 :=
forall (l: (@list Z)) (q: Z) (qhead: Z) (qtail: Z) ,
  (dllseg qhead 0 0 qtail l )
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "head")) # Ptr  |-> qhead)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "tail")) # Ptr  |-> qtail)
|--
  (dllseg qhead 0 0 qtail l )
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "head")) # Ptr  |-> qhead)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "tail")) # Ptr  |-> qtail)
.

(*----- Function dequeue -----*)

Definition dequeue_safety_wit_1 :=
forall (x: Z) (l: (@list Z)) (q: Z) (qhead: Z) (qtail: Z) (qheadnext: Z)  (PreH1 : (qhead <> 0)),
  ((( &( "x0" ) )) # Int  |-> x)
  **  ((( &( "p" ) )) # Ptr  |-> qhead)
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  (dllseg qheadnext 0 qhead qtail l )
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "head")) # Ptr  |-> qheadnext)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "tail")) # Ptr  |-> qtail)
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
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "head")) # Ptr  |-> qheadnext)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "tail")) # Ptr  |-> qtail)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition dequeue_safety_wit_3 :=
forall (x: Z) (l: (@list Z)) (q: Z) (qhead: Z) (qtail: Z) (headv: Z) (qheadnext: Z) (l0: (@list Z)) (p: Z)  (PreH1 : (qhead <> 0)) (PreH2 : (l = ((@cons Z) (headv) (l0)))),
  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((( &( "x0" ) )) # Int  |-> x)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((&(((RE_const (qhead) (FET_struct "list"))) ->ₛ "prev")) # Ptr  |-> p)
  **  ((&(((RE_const (qhead) (FET_struct "list"))) ->ₛ "data")) # Int  |-> headv)
  **  ((&(((RE_const (qhead) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> qheadnext)
  **  (dllseg qheadnext 0 qhead qtail l0 )
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "head")) # Ptr  |-> qhead)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "tail")) # Ptr  |-> qtail)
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
  &&  ((&(((RE_const (qhead) (FET_struct "list"))) ->ₛ "prev")) # Ptr  |-> 0)
  **  ((&(((RE_const (qhead) (FET_struct "list"))) ->ₛ "data")) # Int  |-> x)
  **  ((&(((RE_const (qhead) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> qheadnext)
  **  (dllseg qheadnext 0 qhead qtail l )
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "head")) # Ptr  |-> qhead)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "tail")) # Ptr  |-> qtail)
) \/
(
forall (x: Z) (l: (@list Z)) (q: Z) ,
  (store_queue q ((@cons Z) (x) (l)) )
|--
  EX (qhead: Z)  (qtail: Z)  (qheadnext: Z) ,
  “ (qhead <> 0) ”
  &&  ((&(((RE_const (qhead) (FET_struct "list"))) ->ₛ "prev")) # Ptr  |-> 0)
  **  ((&(((RE_const (qhead) (FET_struct "list"))) ->ₛ "data")) # Int  |-> x)
  **  ((&(((RE_const (qhead) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> qheadnext)
  **  (dllseg qheadnext 0 qhead qtail l )
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "head")) # Ptr  |-> qhead)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "tail")) # Ptr  |-> qtail)
).

Definition dequeue_entail_wit_2 :=
(
forall (l: (@list Z)) (q: Z) (qhead: Z) (qtail: Z) (qheadnext: Z)  (PreH1 : (qheadnext <> 0)) (PreH2 : (qhead <> 0)),
  (dllseg qheadnext 0 qhead qtail l )
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "head")) # Ptr  |-> qheadnext)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "tail")) # Ptr  |-> qtail)
|--
  EX (qhead_2: Z)  (qtail_2: Z)  (headv: Z)  (qheadnext_2: Z)  (l0: (@list Z)) ,
  “ (qhead_2 <> 0) ”
  &&  “ (l = ((@cons Z) (headv) (l0))) ”
  &&  ((&(((RE_const (qhead_2) (FET_struct "list"))) ->ₛ "prev")) # Ptr  |-> qhead)
  **  ((&(((RE_const (qhead_2) (FET_struct "list"))) ->ₛ "data")) # Int  |-> headv)
  **  ((&(((RE_const (qhead_2) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> qheadnext_2)
  **  (dllseg qheadnext_2 0 qhead_2 qtail_2 l0 )
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "head")) # Ptr  |-> qhead_2)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "tail")) # Ptr  |-> qtail_2)
) \/
(
forall (l: (@list Z)) (qhead: Z) (qtail: Z) (qheadnext: Z)  (PreH1 : (qheadnext <> 0)) (PreH2 : (qhead <> 0)),
  (dllseg qheadnext 0 qhead qtail l )
|--
  EX (headv: Z)  (qheadnext_2: Z)  (l0: (@list Z)) ,
  “ (qheadnext <> 0) ”
  &&  “ (l = ((@cons Z) (headv) (l0))) ”
  &&  ((&(((RE_const (qheadnext) (FET_struct "list"))) ->ₛ "prev")) # Ptr  |-> qhead)
  **  ((&(((RE_const (qheadnext) (FET_struct "list"))) ->ₛ "data")) # Int  |-> headv)
  **  ((&(((RE_const (qheadnext) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> qheadnext_2)
  **  (dllseg qheadnext_2 0 qheadnext qtail l0 )
).

Definition dequeue_return_wit_1 :=
(
forall (x: Z) (l: (@list Z)) (q: Z) (qhead: Z) (qtail: Z) (qheadnext: Z)  (PreH1 : (qheadnext = 0)) (PreH2 : (qhead <> 0)),
  (dllseg qheadnext 0 qhead qtail l )
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "head")) # Ptr  |-> qheadnext)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "tail")) # Ptr  |-> 0)
|--
  “ (x = x) ”
  &&  (store_queue q l )
) \/
(
forall (l: (@list Z)) (q: Z) (qhead: Z) (qtail: Z) (qheadnext: Z)  (PreH1 : (qheadnext = 0)) (PreH2 : (qhead <> 0)),
  (dllseg qheadnext 0 qhead qtail l )
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "head")) # Ptr  |-> qheadnext)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "tail")) # Ptr  |-> 0)
|--
  (store_queue q l )
).

Definition dequeue_return_wit_1_split_goal_spatial :=
forall (l: (@list Z)) (q: Z) (qhead: Z) (qtail: Z) (qheadnext: Z)  (PreH1 : (qheadnext = 0)) (PreH2 : (qhead <> 0)),
  (dllseg qheadnext 0 qhead qtail l )
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "head")) # Ptr  |-> qheadnext)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "tail")) # Ptr  |-> 0)
|--
  (store_queue q l )
.

Definition dequeue_return_wit_2 :=
(
forall (x: Z) (l: (@list Z)) (q: Z) (qhead: Z) (qtail: Z) (headv: Z) (qheadnext: Z) (l0: (@list Z))  (PreH1 : (qhead <> 0)) (PreH2 : (l = ((@cons Z) (headv) (l0)))),
  ((&(((RE_const (qhead) (FET_struct "list"))) ->ₛ "prev")) # Ptr  |-> 0)
  **  ((&(((RE_const (qhead) (FET_struct "list"))) ->ₛ "data")) # Int  |-> headv)
  **  ((&(((RE_const (qhead) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> qheadnext)
  **  (dllseg qheadnext 0 qhead qtail l0 )
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "head")) # Ptr  |-> qhead)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "tail")) # Ptr  |-> qtail)
|--
  “ (x = x) ”
  &&  (store_queue q l )
) \/
(
forall (l: (@list Z)) (q: Z) (qhead: Z) (qtail: Z) (headv: Z) (qheadnext: Z) (l0: (@list Z))  (PreH1 : (headv <= INT_MAX)) (PreH2 : (headv >= INT_MIN)) (PreH3 : (qhead <> 0)) (PreH4 : (l = ((@cons Z) (headv) (l0)))),
  ((&(((RE_const (qhead) (FET_struct "list"))) ->ₛ "prev")) # Ptr  |-> 0)
  **  ((&(((RE_const (qhead) (FET_struct "list"))) ->ₛ "data")) # Int  |-> headv)
  **  ((&(((RE_const (qhead) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> qheadnext)
  **  (dllseg qheadnext 0 qhead qtail l0 )
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "head")) # Ptr  |-> qhead)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "tail")) # Ptr  |-> qtail)
|--
  (store_queue q l )
).

Definition dequeue_return_wit_2_split_goal_spatial :=
forall (l: (@list Z)) (q: Z) (qhead: Z) (qtail: Z) (headv: Z) (qheadnext: Z) (l0: (@list Z))  (PreH1 : (headv <= INT_MAX)) (PreH2 : (headv >= INT_MIN)) (PreH3 : (qhead <> 0)) (PreH4 : (l = ((@cons Z) (headv) (l0)))),
  ((&(((RE_const (qhead) (FET_struct "list"))) ->ₛ "prev")) # Ptr  |-> 0)
  **  ((&(((RE_const (qhead) (FET_struct "list"))) ->ₛ "data")) # Int  |-> headv)
  **  ((&(((RE_const (qhead) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> qheadnext)
  **  (dllseg qheadnext 0 qhead qtail l0 )
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "head")) # Ptr  |-> qhead)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "tail")) # Ptr  |-> qtail)
|--
  (store_queue q l )
.

Definition dequeue_partial_solve_wit_1 :=
forall (x: Z) (l: (@list Z)) (q: Z) (qhead: Z) (qtail: Z) (qheadnext: Z)  (PreH1 : (qhead <> 0)),
  ((&(((RE_const (qhead) (FET_struct "list"))) ->ₛ "prev")) # Ptr  |-> 0)
  **  ((&(((RE_const (qhead) (FET_struct "list"))) ->ₛ "data")) # Int  |-> x)
  **  ((&(((RE_const (qhead) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> qheadnext)
  **  (dllseg qheadnext 0 qhead qtail l )
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "head")) # Ptr  |-> qheadnext)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "tail")) # Ptr  |-> qtail)
|--
  “ (qhead <> 0) ”
  &&  ((&(((RE_const (qhead) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> qheadnext)
  **  ((&(((RE_const (qhead) (FET_struct "list"))) ->ₛ "prev")) # Ptr  |-> 0)
  **  ((&(((RE_const (qhead) (FET_struct "list"))) ->ₛ "data")) # Int  |-> x)
  **  (dllseg qheadnext 0 qhead qtail l )
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "head")) # Ptr  |-> qheadnext)
  **  ((&(((RE_const (q) (FET_struct "queue"))) ->ₛ "tail")) # Ptr  |-> qtail)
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
