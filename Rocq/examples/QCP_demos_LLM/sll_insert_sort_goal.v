From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.QCP_demos_LLM Require Import sll_insert_sort_c_program.
From SimpleC.EE.QCP_demos_LLM Require Import sll_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import sll_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import sll_insert_sort_c_program_spec.
Import sll_insert_sort_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_LLM.sll_lib.
Require Import SimpleC.EE.QCP_demos_LLM.sll_insert_sort_lib.
Local Open Scope sac_scope.

(*----- Function insertion -----*)

Definition insertion_safety_wit_1 :=
forall (l: (@list Z)) (a: Z) (p: Z) (node: Z) (l1: (@list Z)) (l2: (@list Z)) (p2: Z) (p2_v: Z)  (PreH1 : (node <> 0)) (PreH2 : (l = ((@app Z) (l1) (l2)))) (PreH3 : (strict_upperbound a l1 )),
  ((( &( "node" ) )) # Ptr  |-> node)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((&(((RE_const (node) (FET_struct "list"))) ->ₛ "data")) # Int  |-> a)
  **  ((( &( "p2" ) )) # Ptr  |-> p2)
  **  (sllbseg ( &( "res" ) ) p2 l1 )
  **  ((p2) # Ptr  |-> p2_v)
  **  (sll p2_v l2 )
  **  ((&(((RE_const (node) (FET_struct "list"))) ->ₛ "next")) # Ptr  |->_)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition insertion_entail_wit_1 :=
(
forall (l: (@list Z)) (a: Z) (p: Z) (node: Z)  (PreH1 : (node <> 0)),
  ((&(((RE_const (node) (FET_struct "list"))) ->ₛ "data")) # Int  |-> a)
  **  (sll p l )
  **  ((&(((RE_const (node) (FET_struct "list"))) ->ₛ "next")) # Ptr  |->_)
|--
  EX (l1: (@list Z))  (l2: (@list Z)) ,
  “ (node <> 0) ”
  &&  “ (l = ((@app Z) (l1) (l2))) ”
  &&  “ (strict_upperbound a l1 ) ”
  &&  ((&(((RE_const (node) (FET_struct "list"))) ->ₛ "data")) # Int  |-> a)
  **  (sllbseg ( &( "res" ) ) ( &( "res" ) ) l1 )
  **  (sll p l2 )
  **  ((&(((RE_const (node) (FET_struct "list"))) ->ₛ "next")) # Ptr  |->_)
) \/
(
forall (l: (@list Z)) (a: Z) (node: Z)  (PreH1 : (node <> 0)),
  TT && emp 
|--
  EX (l1: (@list Z)) ,
  “ (node <> 0) ”
  &&  “ (l = ((@app Z) (l1) (l))) ”
  &&  “ (strict_upperbound a l1 ) ”
  &&  (sllbseg ( &( "res" ) ) ( &( "res" ) ) l1 )
).

Definition insertion_entail_wit_2 :=
(
forall (l: (@list Z)) (a: Z) (node: Z) (l1: (@list Z)) (l2: (@list Z)) (p2: Z) (p2_v: Z) (x: Z) (l0: (@list Z)) (y: Z)  (PreH1 : (x < a)) (PreH2 : (l2 = ((@cons Z) (x) (l0)))) (PreH3 : (p2_v <> 0)) (PreH4 : (node <> 0)) (PreH5 : (l = ((@app Z) (l1) (l2)))) (PreH6 : (strict_upperbound a l1 )),
  ((&(((RE_const (p2_v) (FET_struct "list"))) ->ₛ "data")) # Int  |-> x)
  **  (sll y l0 )
  **  ((&(((RE_const (p2_v) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> y)
  **  ((&(((RE_const (node) (FET_struct "list"))) ->ₛ "data")) # Int  |-> a)
  **  (sllbseg ( &( "res" ) ) p2 l1 )
  **  ((p2) # Ptr  |-> p2_v)
  **  ((&(((RE_const (node) (FET_struct "list"))) ->ₛ "next")) # Ptr  |->_)
|--
  EX (l1_2: (@list Z))  (l2_2: (@list Z))  (p2_v_2: Z) ,
  “ (node <> 0) ”
  &&  “ (l = ((@app Z) (l1_2) (l2_2))) ”
  &&  “ (strict_upperbound a l1_2 ) ”
  &&  ((&(((RE_const (node) (FET_struct "list"))) ->ₛ "data")) # Int  |-> a)
  **  (sllbseg ( &( "res" ) ) &(((RE_const (p2_v) (FET_struct "list"))) ->ₛ "next") l1_2 )
  **  ((&(((RE_const (p2_v) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> p2_v_2)
  **  (sll p2_v_2 l2_2 )
  **  ((&(((RE_const (node) (FET_struct "list"))) ->ₛ "next")) # Ptr  |->_)
) \/
(
forall (l: (@list Z)) (a: Z) (node: Z) (l1: (@list Z)) (l2: (@list Z)) (p2: Z) (p2_v: Z) (x: Z) (l0: (@list Z))  (PreH1 : (x <= INT_MAX)) (PreH2 : (x >= INT_MIN)) (PreH3 : (x < a)) (PreH4 : (l2 = ((@cons Z) (x) (l0)))) (PreH5 : (p2_v <> 0)) (PreH6 : (node <> 0)) (PreH7 : (l = ((@app Z) (l1) (l2)))) (PreH8 : (strict_upperbound a l1 )),
  ((&(((RE_const (p2_v) (FET_struct "list"))) ->ₛ "data")) # Int  |-> x)
  **  (sllbseg ( &( "res" ) ) p2 l1 )
  **  ((p2) # Ptr  |-> p2_v)
|--
  EX (l1_2: (@list Z)) ,
  “ (node <> 0) ”
  &&  “ (l = ((@app Z) (l1_2) (l0))) ”
  &&  “ (strict_upperbound a l1_2 ) ”
  &&  (sllbseg ( &( "res" ) ) &(((RE_const (p2_v) (FET_struct "list"))) ->ₛ "next") l1_2 )
).

Definition insertion_entail_wit_3_1 :=
forall (l: (@list Z)) (a: Z) (node: Z) (l1: (@list Z)) (l2: (@list Z)) (p2: Z) (p2_v: Z)  (PreH1 : (p2_v = 0)) (PreH2 : (node <> 0)) (PreH3 : (l = ((@app Z) (l1) (l2)))) (PreH4 : (strict_upperbound a l1 )),
  ((&(((RE_const (node) (FET_struct "list"))) ->ₛ "data")) # Int  |-> a)
  **  (sllbseg ( &( "res" ) ) p2 l1 )
  **  ((p2) # Ptr  |-> p2_v)
  **  (sll p2_v l2 )
  **  ((&(((RE_const (node) (FET_struct "list"))) ->ₛ "next")) # Ptr  |->_)
|--
  (EX (l1_2: (@list Z)) ,
  “ (node <> 0) ”
  &&  “ (l = ((@app Z) (l1_2) ((@nil Z)))) ”
  &&  “ (strict_upperbound a l1_2 ) ”
  &&  ((&(((RE_const (node) (FET_struct "list"))) ->ₛ "data")) # Int  |-> a)
  **  (sllbseg ( &( "res" ) ) p2 l1_2 )
  **  ((p2) # Ptr  |-> 0)
  **  ((&(((RE_const (node) (FET_struct "list"))) ->ₛ "next")) # Ptr  |->_))
  ||
  (EX (l1_3: (@list Z))  (x: Z)  (l0: (@list Z))  (u: Z)  (unext: Z) ,
  “ (node <> 0) ”
  &&  “ (u <> 0) ”
  &&  “ (x >= a) ”
  &&  “ (l = ((@app Z) (l1_3) (((@cons Z) (x) (l0))))) ”
  &&  “ (strict_upperbound a l1_3 ) ”
  &&  ((&(((RE_const (node) (FET_struct "list"))) ->ₛ "data")) # Int  |-> a)
  **  (sllbseg ( &( "res" ) ) p2 l1_3 )
  **  ((p2) # Ptr  |-> u)
  **  ((&(((RE_const (u) (FET_struct "list"))) ->ₛ "data")) # Int  |-> x)
  **  ((&(((RE_const (u) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> unext)
  **  (sll unext l0 )
  **  ((&(((RE_const (node) (FET_struct "list"))) ->ₛ "next")) # Ptr  |->_))
.

Definition insertion_entail_wit_3_2 :=
forall (l: (@list Z)) (a: Z) (node: Z) (l1: (@list Z)) (l2: (@list Z)) (p2: Z) (p2_v: Z) (x: Z) (l0: (@list Z)) (y: Z)  (PreH1 : (x >= a)) (PreH2 : (l2 = ((@cons Z) (x) (l0)))) (PreH3 : (p2_v <> 0)) (PreH4 : (node <> 0)) (PreH5 : (l = ((@app Z) (l1) (l2)))) (PreH6 : (strict_upperbound a l1 )),
  ((&(((RE_const (p2_v) (FET_struct "list"))) ->ₛ "data")) # Int  |-> x)
  **  (sll y l0 )
  **  ((&(((RE_const (p2_v) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> y)
  **  ((&(((RE_const (node) (FET_struct "list"))) ->ₛ "data")) # Int  |-> a)
  **  (sllbseg ( &( "res" ) ) p2 l1 )
  **  ((p2) # Ptr  |-> p2_v)
  **  ((&(((RE_const (node) (FET_struct "list"))) ->ₛ "next")) # Ptr  |->_)
|--
  (EX (l1_2: (@list Z)) ,
  “ (node <> 0) ”
  &&  “ (l = ((@app Z) (l1_2) ((@nil Z)))) ”
  &&  “ (strict_upperbound a l1_2 ) ”
  &&  ((&(((RE_const (node) (FET_struct "list"))) ->ₛ "data")) # Int  |-> a)
  **  (sllbseg ( &( "res" ) ) p2 l1_2 )
  **  ((p2) # Ptr  |-> 0)
  **  ((&(((RE_const (node) (FET_struct "list"))) ->ₛ "next")) # Ptr  |->_))
  ||
  (EX (l1_3: (@list Z))  (x_2: Z)  (l0_2: (@list Z))  (u: Z)  (unext: Z) ,
  “ (node <> 0) ”
  &&  “ (u <> 0) ”
  &&  “ (x_2 >= a) ”
  &&  “ (l = ((@app Z) (l1_3) (((@cons Z) (x_2) (l0_2))))) ”
  &&  “ (strict_upperbound a l1_3 ) ”
  &&  ((&(((RE_const (node) (FET_struct "list"))) ->ₛ "data")) # Int  |-> a)
  **  (sllbseg ( &( "res" ) ) p2 l1_3 )
  **  ((p2) # Ptr  |-> u)
  **  ((&(((RE_const (u) (FET_struct "list"))) ->ₛ "data")) # Int  |-> x_2)
  **  ((&(((RE_const (u) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> unext)
  **  (sll unext l0_2 )
  **  ((&(((RE_const (node) (FET_struct "list"))) ->ₛ "next")) # Ptr  |->_))
.

Definition insertion_entail_wit_4_1 :=
forall (l: (@list Z)) (a: Z) (node: Z) (l1: (@list Z)) (p2: Z)  (PreH1 : (node <> 0)) (PreH2 : (l = ((@app Z) (l1) ((@nil Z))))) (PreH3 : (strict_upperbound a l1 )),
  ((&(((RE_const (node) (FET_struct "list"))) ->ₛ "data")) # Int  |-> a)
  **  (sllbseg ( &( "res" ) ) p2 l1 )
  **  ((p2) # Ptr  |-> node)
  **  ((&(((RE_const (node) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> 0)
|--
  (EX (resv: Z)  (l1_2: (@list Z)) ,
  “ (node <> 0) ”
  &&  “ (l = ((@app Z) (l1_2) ((@nil Z)))) ”
  &&  “ (strict_upperbound a l1_2 ) ”
  &&  ((( &( "res" ) )) # Ptr  |-> resv)
  **  (sllseg resv node l1_2 )
  **  ((&(((RE_const (node) (FET_struct "list"))) ->ₛ "data")) # Int  |-> a)
  **  ((&(((RE_const (node) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> 0))
  ||
  (EX (resv_2: Z)  (l1_3: (@list Z))  (x: Z)  (l0: (@list Z))  (u: Z)  (unext: Z) ,
  “ (node <> 0) ”
  &&  “ (u <> 0) ”
  &&  “ (x >= a) ”
  &&  “ (l = ((@app Z) (l1_3) (((@cons Z) (x) (l0))))) ”
  &&  “ (strict_upperbound a l1_3 ) ”
  &&  ((( &( "res" ) )) # Ptr  |-> resv_2)
  **  (sllseg resv_2 node l1_3 )
  **  ((&(((RE_const (node) (FET_struct "list"))) ->ₛ "data")) # Int  |-> a)
  **  ((&(((RE_const (node) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> u)
  **  ((&(((RE_const (u) (FET_struct "list"))) ->ₛ "data")) # Int  |-> x)
  **  ((&(((RE_const (u) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> unext)
  **  (sll unext l0 ))
.

Definition insertion_entail_wit_4_2 :=
forall (l: (@list Z)) (a: Z) (node: Z) (l1: (@list Z)) (x: Z) (l0: (@list Z)) (u: Z) (unext: Z) (p2: Z)  (PreH1 : (node <> 0)) (PreH2 : (u <> 0)) (PreH3 : (x >= a)) (PreH4 : (l = ((@app Z) (l1) (((@cons Z) (x) (l0)))))) (PreH5 : (strict_upperbound a l1 )),
  ((&(((RE_const (node) (FET_struct "list"))) ->ₛ "data")) # Int  |-> a)
  **  (sllbseg ( &( "res" ) ) p2 l1 )
  **  ((p2) # Ptr  |-> node)
  **  ((&(((RE_const (u) (FET_struct "list"))) ->ₛ "data")) # Int  |-> x)
  **  ((&(((RE_const (u) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> unext)
  **  (sll unext l0 )
  **  ((&(((RE_const (node) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> u)
|--
  (EX (resv: Z)  (l1_2: (@list Z)) ,
  “ (node <> 0) ”
  &&  “ (l = ((@app Z) (l1_2) ((@nil Z)))) ”
  &&  “ (strict_upperbound a l1_2 ) ”
  &&  ((( &( "res" ) )) # Ptr  |-> resv)
  **  (sllseg resv node l1_2 )
  **  ((&(((RE_const (node) (FET_struct "list"))) ->ₛ "data")) # Int  |-> a)
  **  ((&(((RE_const (node) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> 0))
  ||
  (EX (resv_2: Z)  (l1_3: (@list Z))  (x_2: Z)  (l0_2: (@list Z))  (u_2: Z)  (unext_2: Z) ,
  “ (node <> 0) ”
  &&  “ (u_2 <> 0) ”
  &&  “ (x_2 >= a) ”
  &&  “ (l = ((@app Z) (l1_3) (((@cons Z) (x_2) (l0_2))))) ”
  &&  “ (strict_upperbound a l1_3 ) ”
  &&  ((( &( "res" ) )) # Ptr  |-> resv_2)
  **  (sllseg resv_2 node l1_3 )
  **  ((&(((RE_const (node) (FET_struct "list"))) ->ₛ "data")) # Int  |-> a)
  **  ((&(((RE_const (node) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> u_2)
  **  ((&(((RE_const (u_2) (FET_struct "list"))) ->ₛ "data")) # Int  |-> x_2)
  **  ((&(((RE_const (u_2) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> unext_2)
  **  (sll unext_2 l0_2 ))
.

Definition insertion_return_wit_1 :=
(
forall (l: (@list Z)) (a: Z) (node: Z) (resv: Z) (l1: (@list Z))  (PreH1 : (node <> 0)) (PreH2 : (l = ((@app Z) (l1) ((@nil Z))))) (PreH3 : (strict_upperbound a l1 )),
  (sllseg resv node l1 )
  **  ((&(((RE_const (node) (FET_struct "list"))) ->ₛ "data")) # Int  |-> a)
  **  ((&(((RE_const (node) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> 0)
|--
  EX (l0: (@list Z)) ,
  “ (l0 = (insert (a) (l))) ”
  &&  (sll resv l0 )
) \/
(
forall (l: (@list Z)) (a: Z) (node: Z) (resv: Z) (l1: (@list Z))  (PreH1 : (a <= INT_MAX)) (PreH2 : (a >= INT_MIN)) (PreH3 : (node <> 0)) (PreH4 : (l = ((@app Z) (l1) ((@nil Z))))) (PreH5 : (strict_upperbound a l1 )),
  (sllseg resv node l1 )
  **  ((&(((RE_const (node) (FET_struct "list"))) ->ₛ "data")) # Int  |-> a)
  **  ((&(((RE_const (node) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> 0)
|--
  (sll resv (insert (a) (l)) )
).

Definition insertion_return_wit_1_split_goal_spatial :=
forall (l: (@list Z)) (a: Z) (node: Z) (resv: Z) (l1: (@list Z))  (PreH1 : (a <= INT_MAX)) (PreH2 : (a >= INT_MIN)) (PreH3 : (node <> 0)) (PreH4 : (l = ((@app Z) (l1) ((@nil Z))))) (PreH5 : (strict_upperbound a l1 )),
  (sllseg resv node l1 )
  **  ((&(((RE_const (node) (FET_struct "list"))) ->ₛ "data")) # Int  |-> a)
  **  ((&(((RE_const (node) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> 0)
|--
  (sll resv (insert (a) (l)) )
.

Definition insertion_return_wit_2 :=
(
forall (l: (@list Z)) (a: Z) (node: Z) (resv: Z) (l1: (@list Z)) (x: Z) (l0: (@list Z)) (u: Z) (unext: Z)  (PreH1 : (node <> 0)) (PreH2 : (u <> 0)) (PreH3 : (x >= a)) (PreH4 : (l = ((@app Z) (l1) (((@cons Z) (x) (l0)))))) (PreH5 : (strict_upperbound a l1 )),
  (sllseg resv node l1 )
  **  ((&(((RE_const (node) (FET_struct "list"))) ->ₛ "data")) # Int  |-> a)
  **  ((&(((RE_const (node) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> u)
  **  ((&(((RE_const (u) (FET_struct "list"))) ->ₛ "data")) # Int  |-> x)
  **  ((&(((RE_const (u) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> unext)
  **  (sll unext l0 )
|--
  EX (l0_2: (@list Z)) ,
  “ (l0_2 = (insert (a) (l))) ”
  &&  (sll resv l0_2 )
) \/
(
forall (l: (@list Z)) (a: Z) (node: Z) (resv: Z) (l1: (@list Z)) (x: Z) (l0: (@list Z)) (u: Z) (unext: Z)  (PreH1 : (x <= INT_MAX)) (PreH2 : (a <= INT_MAX)) (PreH3 : (x >= INT_MIN)) (PreH4 : (a >= INT_MIN)) (PreH5 : (node <> 0)) (PreH6 : (u <> 0)) (PreH7 : (x >= a)) (PreH8 : (l = ((@app Z) (l1) (((@cons Z) (x) (l0)))))) (PreH9 : (strict_upperbound a l1 )),
  (sllseg resv node l1 )
  **  ((&(((RE_const (node) (FET_struct "list"))) ->ₛ "data")) # Int  |-> a)
  **  ((&(((RE_const (node) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> u)
  **  ((&(((RE_const (u) (FET_struct "list"))) ->ₛ "data")) # Int  |-> x)
  **  ((&(((RE_const (u) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> unext)
  **  (sll unext l0 )
|--
  (sll resv (insert (a) (l)) )
).

Definition insertion_return_wit_2_split_goal_spatial :=
forall (l: (@list Z)) (a: Z) (node: Z) (resv: Z) (l1: (@list Z)) (x: Z) (l0: (@list Z)) (u: Z) (unext: Z)  (PreH1 : (x <= INT_MAX)) (PreH2 : (a <= INT_MAX)) (PreH3 : (x >= INT_MIN)) (PreH4 : (a >= INT_MIN)) (PreH5 : (node <> 0)) (PreH6 : (u <> 0)) (PreH7 : (x >= a)) (PreH8 : (l = ((@app Z) (l1) (((@cons Z) (x) (l0)))))) (PreH9 : (strict_upperbound a l1 )),
  (sllseg resv node l1 )
  **  ((&(((RE_const (node) (FET_struct "list"))) ->ₛ "data")) # Int  |-> a)
  **  ((&(((RE_const (node) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> u)
  **  ((&(((RE_const (u) (FET_struct "list"))) ->ₛ "data")) # Int  |-> x)
  **  ((&(((RE_const (u) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> unext)
  **  (sll unext l0 )
|--
  (sll resv (insert (a) (l)) )
.

Definition insertion_partial_solve_wit_1 :=
forall (l: (@list Z)) (a: Z) (node: Z) (l1: (@list Z)) (l2: (@list Z)) (p2: Z) (p2_v: Z)  (PreH1 : (p2_v <> 0)) (PreH2 : (node <> 0)) (PreH3 : (l = ((@app Z) (l1) (l2)))) (PreH4 : (strict_upperbound a l1 )),
  ((&(((RE_const (node) (FET_struct "list"))) ->ₛ "data")) # Int  |-> a)
  **  (sllbseg ( &( "res" ) ) p2 l1 )
  **  ((p2) # Ptr  |-> p2_v)
  **  (sll p2_v l2 )
  **  ((&(((RE_const (node) (FET_struct "list"))) ->ₛ "next")) # Ptr  |->_)
|--
  EX (x: Z)  (l0: (@list Z))  (y: Z) ,
  “ (l2 = ((@cons Z) (x) (l0))) ”
  &&  “ (p2_v <> 0) ”
  &&  “ (node <> 0) ”
  &&  “ (l = ((@app Z) (l1) (l2))) ”
  &&  “ (strict_upperbound a l1 ) ”
  &&  ((&(((RE_const (p2_v) (FET_struct "list"))) ->ₛ "data")) # Int  |-> x)
  **  (sll y l0 )
  **  ((&(((RE_const (p2_v) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> y)
  **  ((&(((RE_const (node) (FET_struct "list"))) ->ₛ "data")) # Int  |-> a)
  **  (sllbseg ( &( "res" ) ) p2 l1 )
  **  ((p2) # Ptr  |-> p2_v)
  **  ((&(((RE_const (node) (FET_struct "list"))) ->ₛ "next")) # Ptr  |->_)
.

(*----- Function insertion_sort -----*)

Definition insertion_sort_safety_wit_1 :=
forall (l: (@list Z)) (x: Z) ,
  ((( &( "res" ) )) # Ptr  |->_)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  (sll x l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition insertion_sort_safety_wit_2 :=
forall (l: (@list Z)) (x: Z) (l0: (@list Z)) (l1: (@list Z)) (l2: (@list Z)) (res: Z) (p: Z)  (PreH1 : (l = ((@app Z) (l1) (l2)))) (PreH2 : (Permutation l1 l0 )) (PreH3 : (increasing l0 )),
  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "q" ) )) # Ptr  |->_)
  **  ((( &( "res" ) )) # Ptr  |-> res)
  **  (sll res l0 )
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  (sll p l2 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition insertion_sort_entail_wit_1 :=
(
forall (l: (@list Z)) (x: Z) ,
  (sll x l )
|--
  EX (l0: (@list Z))  (l1: (@list Z))  (l2: (@list Z)) ,
  “ (l = ((@app Z) (l1) (l2))) ”
  &&  “ (Permutation l1 l0 ) ”
  &&  “ (increasing l0 ) ”
  &&  (sll 0 l0 )
  **  (sll x l2 )
) \/
(
forall (l: (@list Z)) ,
  TT && emp 
|--
  EX (l1: (@list Z)) ,
  “ (l = ((@app Z) (l1) (l))) ”
  &&  “ (Permutation l1 (@nil Z) ) ”
  &&  “ (increasing (@nil Z) ) ”
  &&  emp
).

Definition insertion_sort_entail_wit_2 :=
(
forall (l: (@list Z)) (l0: (@list Z)) (l1: (@list Z)) (l2: (@list Z)) (p: Z) (x: Z) (l0_2: (@list Z)) (y: Z) (retval: Z) (l0_3: (@list Z))  (PreH1 : (l0_3 = (insert (x) (l0)))) (PreH2 : (l2 = ((@cons Z) (x) (l0_2)))) (PreH3 : (p <> 0)) (PreH4 : (l = ((@app Z) (l1) (l2)))) (PreH5 : (Permutation l1 l0 )) (PreH6 : (increasing l0 )),
  (sll retval l0_3 )
  **  (sll y l0_2 )
  **  ((( &( "q" ) )) # Ptr  |-> y)
|--
  EX (l0_4: (@list Z))  (l1_2: (@list Z))  (l2_2: (@list Z)) ,
  “ (l = ((@app Z) (l1_2) (l2_2))) ”
  &&  “ (Permutation l1_2 l0_4 ) ”
  &&  “ (increasing l0_4 ) ”
  &&  ((( &( "q" ) )) # Ptr  |->_)
  **  (sll retval l0_4 )
  **  (sll y l2_2 )
) \/
(
forall (l: (@list Z)) (l0: (@list Z)) (l1: (@list Z)) (l2: (@list Z)) (p: Z) (x: Z) (l0_2: (@list Z)) (l0_3: (@list Z))  (PreH1 : (l0_3 = (insert (x) (l0)))) (PreH2 : (l2 = ((@cons Z) (x) (l0_2)))) (PreH3 : (p <> 0)) (PreH4 : (l = ((@app Z) (l1) (l2)))) (PreH5 : (Permutation l1 l0 )) (PreH6 : (increasing l0 )),
  TT && emp 
|--
  EX (l1_2: (@list Z)) ,
  “ (((@app Z) (l1) (l2)) = ((@app Z) (l1_2) (l0_2))) ”
  &&  “ (Permutation l1_2 (insert (x) (l0)) ) ”
  &&  “ (increasing (insert (x) (l0)) ) ”
  &&  emp
).

Definition insertion_sort_return_wit_1 :=
(
forall (l: (@list Z)) (l0: (@list Z)) (l1: (@list Z)) (l2: (@list Z)) (res: Z) (p: Z)  (PreH1 : (p = 0)) (PreH2 : (l = ((@app Z) (l1) (l2)))) (PreH3 : (Permutation l1 l0 )) (PreH4 : (increasing l0 )),
  (sll res l0 )
  **  (sll p l2 )
|--
  EX (l0_2: (@list Z)) ,
  “ (Permutation l l0_2 ) ”
  &&  “ (increasing l0_2 ) ”
  &&  (sll res l0_2 )
) \/
(
forall (l: (@list Z)) (l0: (@list Z)) (l1: (@list Z)) (l2: (@list Z)) (p: Z)  (PreH1 : (p = 0)) (PreH2 : (l = ((@app Z) (l1) (l2)))) (PreH3 : (Permutation l1 l0 )) (PreH4 : (increasing l0 )),
  (sll p l2 )
|--
  “ (Permutation l l0 ) ”
  &&  emp
).

Definition insertion_sort_return_wit_1_split_goal_1 :=
forall (l: (@list Z)) (l0: (@list Z)) (l1: (@list Z)) (l2: (@list Z)) (p: Z)  (PreH1 : (p = 0)) (PreH2 : (l = ((@app Z) (l1) (l2)))) (PreH3 : (Permutation l1 l0 )) (PreH4 : (increasing l0 )),
  (sll p l2 )
|--
  “ (Permutation l l0 ) ”
.

Definition insertion_sort_return_wit_1_split_goal_spatial :=
forall (l: (@list Z)) (l0: (@list Z)) (l1: (@list Z)) (l2: (@list Z)) (p: Z)  (PreH1 : (p = 0)) (PreH2 : (l = ((@app Z) (l1) (l2)))) (PreH3 : (Permutation l1 l0 )) (PreH4 : (increasing l0 )),
  (sll p l2 )
|--
  TT && emp 
.

Definition insertion_sort_partial_solve_wit_1 :=
forall (l: (@list Z)) (l0: (@list Z)) (l1: (@list Z)) (l2: (@list Z)) (res: Z) (p: Z)  (PreH1 : (p <> 0)) (PreH2 : (l = ((@app Z) (l1) (l2)))) (PreH3 : (Permutation l1 l0 )) (PreH4 : (increasing l0 )),
  (sll res l0 )
  **  (sll p l2 )
|--
  EX (x: Z)  (l0_2: (@list Z))  (y: Z) ,
  “ (l2 = ((@cons Z) (x) (l0_2))) ”
  &&  “ (p <> 0) ”
  &&  “ (l = ((@app Z) (l1) (l2))) ”
  &&  “ (Permutation l1 l0 ) ”
  &&  “ (increasing l0 ) ”
  &&  ((&(((RE_const (p) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> y)
  **  (sll y l0_2 )
  **  ((&(((RE_const (p) (FET_struct "list"))) ->ₛ "data")) # Int  |-> x)
  **  (sll res l0 )
.

Definition insertion_sort_partial_solve_wit_2 :=
forall (l: (@list Z)) (l0: (@list Z)) (l1: (@list Z)) (l2: (@list Z)) (res: Z) (p: Z) (x: Z) (l0_2: (@list Z)) (y: Z)  (PreH1 : (l2 = ((@cons Z) (x) (l0_2)))) (PreH2 : (p <> 0)) (PreH3 : (l = ((@app Z) (l1) (l2)))) (PreH4 : (Permutation l1 l0 )) (PreH5 : (increasing l0 )),
  ((&(((RE_const (p) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> y)
  **  (sll y l0_2 )
  **  ((&(((RE_const (p) (FET_struct "list"))) ->ₛ "data")) # Int  |-> x)
  **  (sll res l0 )
|--
  “ (p <> 0) ”
  &&  “ (l2 = ((@cons Z) (x) (l0_2))) ”
  &&  “ (p <> 0) ”
  &&  “ (l = ((@app Z) (l1) (l2))) ”
  &&  “ (Permutation l1 l0 ) ”
  &&  “ (increasing l0 ) ”
  &&  ((&(((RE_const (p) (FET_struct "list"))) ->ₛ "data")) # Int  |-> x)
  **  (sll res l0 )
  **  ((&(((RE_const (p) (FET_struct "list"))) ->ₛ "next")) # Ptr  |->_)
  **  (sll y l0_2 )
.

Module Type VC_Correct.

Include sll_Strategy_Correct.

Axiom proof_of_insertion_safety_wit_1 : insertion_safety_wit_1.
Axiom proof_of_insertion_entail_wit_1 : insertion_entail_wit_1.
Axiom proof_of_insertion_entail_wit_2 : insertion_entail_wit_2.
Axiom proof_of_insertion_entail_wit_3_1 : insertion_entail_wit_3_1.
Axiom proof_of_insertion_entail_wit_3_2 : insertion_entail_wit_3_2.
Axiom proof_of_insertion_entail_wit_4_1 : insertion_entail_wit_4_1.
Axiom proof_of_insertion_entail_wit_4_2 : insertion_entail_wit_4_2.
Axiom proof_of_insertion_return_wit_1 : insertion_return_wit_1.
Axiom proof_of_insertion_return_wit_2 : insertion_return_wit_2.
Axiom proof_of_insertion_partial_solve_wit_1 : insertion_partial_solve_wit_1.
Axiom proof_of_insertion_sort_safety_wit_1 : insertion_sort_safety_wit_1.
Axiom proof_of_insertion_sort_safety_wit_2 : insertion_sort_safety_wit_2.
Axiom proof_of_insertion_sort_entail_wit_1 : insertion_sort_entail_wit_1.
Axiom proof_of_insertion_sort_entail_wit_2 : insertion_sort_entail_wit_2.
Axiom proof_of_insertion_sort_return_wit_1 : insertion_sort_return_wit_1.
Axiom proof_of_insertion_sort_partial_solve_wit_1 : insertion_sort_partial_solve_wit_1.
Axiom proof_of_insertion_sort_partial_solve_wit_2 : insertion_sort_partial_solve_wit_2.

End VC_Correct.
