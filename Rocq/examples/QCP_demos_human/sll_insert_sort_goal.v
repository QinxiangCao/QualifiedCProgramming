From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.QCP_demos_human Require Import sll_insert_sort_c_program.
From SimpleC.EE.QCP_demos_human Require Import sll_strategy_goal.
From SimpleC.EE.QCP_demos_human Require Import sll_strategy_proof.
From SimpleC.EE.QCP_demos_human Require Import sll_insert_sort_c_program_spec.
Import sll_insert_sort_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_human.sll_lib.
Require Import SimpleC.EE.QCP_demos_human.sll_insert_sort_lib.
Local Open Scope sac_scope.

(*----- Function insertion -----*)

Definition insertion_safety_wit_1 :=
forall (l: (@list Z)) (a: Z) (p: Z) (node: Z) (l1: (@list Z)) (l2: (@list Z)) (p2: Z) (p2_v: Z)  (PreH1 : (l = ((@app Z) (l1) (l2)))) (PreH2 : (strict_upperbound a l1 )) (PreH3 : (node <> 0)),
  ((( &( "node" ) )) # Ptr  |-> node)
  **  ((&(((RE_const (node) (FET_struct "list"))) ->ₛ "data")) # Int  |-> a)
  **  ((( &( "p2" ) )) # Ptr  |-> p2)
  **  (sllbseg ( &( "res" ) ) p2 l1 )
  **  ((p2) # Ptr  |-> p2_v)
  **  (sll p2_v l2 )
  **  ((&(((RE_const (node) (FET_struct "list"))) ->ₛ "next")) # Ptr  |->_)
  **  ((( &( "p" ) )) # Ptr  |-> p)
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
  “ (l = ((@app Z) (l1) (l2))) ”
  &&  “ (strict_upperbound a l1 ) ”
  &&  “ (node <> 0) ”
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
  “ (l = ((@app Z) (l1) (l))) ”
  &&  “ (strict_upperbound a l1 ) ”
  &&  “ (node <> 0) ”
  &&  (sllbseg ( &( "res" ) ) ( &( "res" ) ) l1 )
).

Definition insertion_entail_wit_2 :=
(
forall (l: (@list Z)) (a: Z) (node: Z) (l1: (@list Z)) (l2: (@list Z)) (p2: Z) (p2_v: Z) (x: Z) (l0: (@list Z)) (l3: (@list Z)) (p2_v_data: Z) (p2_v_next: Z)  (PreH1 : (((@cons Z) (x) (l0)) = ((@cons Z) (p2_v_data) (l3)))) (PreH2 : (x < a)) (PreH3 : (l2 = ((@cons Z) (x) (l0)))) (PreH4 : (p2_v <> 0)) (PreH5 : (l = ((@app Z) (l1) (l2)))) (PreH6 : (strict_upperbound a l1 )) (PreH7 : (node <> 0)),
  ((p2) # Ptr  |-> p2_v)
  **  ((&(((RE_const (p2_v) (FET_struct "list"))) ->ₛ "data")) # Int  |-> p2_v_data)
  **  ((&(((RE_const (p2_v) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> p2_v_next)
  **  (sll p2_v_next l3 )
  **  ((&(((RE_const (node) (FET_struct "list"))) ->ₛ "data")) # Int  |-> a)
  **  (sllbseg ( &( "res" ) ) p2 l1 )
  **  ((&(((RE_const (node) (FET_struct "list"))) ->ₛ "next")) # Ptr  |->_)
|--
  EX (l1_2: (@list Z))  (l2_2: (@list Z))  (p2_v_2: Z) ,
  “ (l = ((@app Z) (l1_2) (l2_2))) ”
  &&  “ (strict_upperbound a l1_2 ) ”
  &&  “ (node <> 0) ”
  &&  ((&(((RE_const (node) (FET_struct "list"))) ->ₛ "data")) # Int  |-> a)
  **  (sllbseg ( &( "res" ) ) &(((RE_const (p2_v) (FET_struct "list"))) ->ₛ "next") l1_2 )
  **  ((&(((RE_const (p2_v) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> p2_v_2)
  **  (sll p2_v_2 l2_2 )
  **  ((&(((RE_const (node) (FET_struct "list"))) ->ₛ "next")) # Ptr  |->_)
) \/
(
forall (l: (@list Z)) (a: Z) (node: Z) (l1: (@list Z)) (l2: (@list Z)) (p2: Z) (p2_v: Z) (x: Z) (l0: (@list Z)) (l3: (@list Z)) (p2_v_data: Z)  (PreH1 : (p2_v_data <= INT_MAX)) (PreH2 : (p2_v_data >= INT_MIN)) (PreH3 : (((@cons Z) (x) (l0)) = ((@cons Z) (p2_v_data) (l3)))) (PreH4 : (x < a)) (PreH5 : (l2 = ((@cons Z) (x) (l0)))) (PreH6 : (p2_v <> 0)) (PreH7 : (l = ((@app Z) (l1) (l2)))) (PreH8 : (strict_upperbound a l1 )) (PreH9 : (node <> 0)),
  ((p2) # Ptr  |-> p2_v)
  **  ((&(((RE_const (p2_v) (FET_struct "list"))) ->ₛ "data")) # Int  |-> p2_v_data)
  **  (sllbseg ( &( "res" ) ) p2 l1 )
|--
  EX (l1_2: (@list Z)) ,
  “ (l = ((@app Z) (l1_2) (l3))) ”
  &&  “ (strict_upperbound a l1_2 ) ”
  &&  “ (node <> 0) ”
  &&  (sllbseg ( &( "res" ) ) &(((RE_const (p2_v) (FET_struct "list"))) ->ₛ "next") l1_2 )
).

Definition insertion_return_wit_1 :=
(
forall (l: (@list Z)) (a: Z) (node: Z) (l1: (@list Z)) (l2: (@list Z)) (p2_v: Z) (res: Z)  (PreH1 : (p2_v = 0)) (PreH2 : (l = ((@app Z) (l1) (l2)))) (PreH3 : (strict_upperbound a l1 )) (PreH4 : (node <> 0)),
  (sllseg res node l1 )
  **  ((&(((RE_const (node) (FET_struct "list"))) ->ₛ "data")) # Int  |-> a)
  **  (sll p2_v l2 )
  **  ((&(((RE_const (node) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> p2_v)
|--
  EX (l0: (@list Z)) ,
  “ (l0 = (insert (a) (l))) ”
  &&  (sll res l0 )
) \/
(
forall (l: (@list Z)) (a: Z) (node: Z) (l1: (@list Z)) (l2: (@list Z)) (p2_v: Z) (res: Z)  (PreH1 : (a <= INT_MAX)) (PreH2 : (a >= INT_MIN)) (PreH3 : (p2_v = 0)) (PreH4 : (l = ((@app Z) (l1) (l2)))) (PreH5 : (strict_upperbound a l1 )) (PreH6 : (node <> 0)),
  (sllseg res node l1 )
  **  ((&(((RE_const (node) (FET_struct "list"))) ->ₛ "data")) # Int  |-> a)
  **  (sll p2_v l2 )
  **  ((&(((RE_const (node) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> p2_v)
|--
  (sll res (insert (a) (l)) )
).

Definition insertion_return_wit_1_split_goal_spatial :=
forall (l: (@list Z)) (a: Z) (node: Z) (l1: (@list Z)) (l2: (@list Z)) (p2_v: Z) (res: Z)  (PreH1 : (a <= INT_MAX)) (PreH2 : (a >= INT_MIN)) (PreH3 : (p2_v = 0)) (PreH4 : (l = ((@app Z) (l1) (l2)))) (PreH5 : (strict_upperbound a l1 )) (PreH6 : (node <> 0)),
  (sllseg res node l1 )
  **  ((&(((RE_const (node) (FET_struct "list"))) ->ₛ "data")) # Int  |-> a)
  **  (sll p2_v l2 )
  **  ((&(((RE_const (node) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> p2_v)
|--
  (sll res (insert (a) (l)) )
.

Definition insertion_return_wit_2 :=
(
forall (l: (@list Z)) (a: Z) (node: Z) (l1: (@list Z)) (l2: (@list Z)) (p2_v: Z) (x: Z) (l0: (@list Z)) (y: Z) (res: Z)  (PreH1 : (x >= a)) (PreH2 : (l2 = ((@cons Z) (x) (l0)))) (PreH3 : (p2_v <> 0)) (PreH4 : (l = ((@app Z) (l1) (l2)))) (PreH5 : (strict_upperbound a l1 )) (PreH6 : (node <> 0)),
  (sllseg res node l1 )
  **  ((&(((RE_const (p2_v) (FET_struct "list"))) ->ₛ "data")) # Int  |-> x)
  **  (sll y l0 )
  **  ((&(((RE_const (p2_v) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> y)
  **  ((&(((RE_const (node) (FET_struct "list"))) ->ₛ "data")) # Int  |-> a)
  **  ((&(((RE_const (node) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> p2_v)
|--
  EX (l0_2: (@list Z)) ,
  “ (l0_2 = (insert (a) (l))) ”
  &&  (sll res l0_2 )
) \/
(
forall (l: (@list Z)) (a: Z) (node: Z) (l1: (@list Z)) (l2: (@list Z)) (p2_v: Z) (x: Z) (l0: (@list Z)) (y: Z) (res: Z)  (PreH1 : (a <= INT_MAX)) (PreH2 : (x <= INT_MAX)) (PreH3 : (a >= INT_MIN)) (PreH4 : (x >= INT_MIN)) (PreH5 : (x >= a)) (PreH6 : (l2 = ((@cons Z) (x) (l0)))) (PreH7 : (p2_v <> 0)) (PreH8 : (l = ((@app Z) (l1) (l2)))) (PreH9 : (strict_upperbound a l1 )) (PreH10 : (node <> 0)),
  (sllseg res node l1 )
  **  ((&(((RE_const (p2_v) (FET_struct "list"))) ->ₛ "data")) # Int  |-> x)
  **  (sll y l0 )
  **  ((&(((RE_const (p2_v) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> y)
  **  ((&(((RE_const (node) (FET_struct "list"))) ->ₛ "data")) # Int  |-> a)
  **  ((&(((RE_const (node) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> p2_v)
|--
  (sll res (insert (a) (l)) )
).

Definition insertion_return_wit_2_split_goal_spatial :=
forall (l: (@list Z)) (a: Z) (node: Z) (l1: (@list Z)) (l2: (@list Z)) (p2_v: Z) (x: Z) (l0: (@list Z)) (y: Z) (res: Z)  (PreH1 : (a <= INT_MAX)) (PreH2 : (x <= INT_MAX)) (PreH3 : (a >= INT_MIN)) (PreH4 : (x >= INT_MIN)) (PreH5 : (x >= a)) (PreH6 : (l2 = ((@cons Z) (x) (l0)))) (PreH7 : (p2_v <> 0)) (PreH8 : (l = ((@app Z) (l1) (l2)))) (PreH9 : (strict_upperbound a l1 )) (PreH10 : (node <> 0)),
  (sllseg res node l1 )
  **  ((&(((RE_const (p2_v) (FET_struct "list"))) ->ₛ "data")) # Int  |-> x)
  **  (sll y l0 )
  **  ((&(((RE_const (p2_v) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> y)
  **  ((&(((RE_const (node) (FET_struct "list"))) ->ₛ "data")) # Int  |-> a)
  **  ((&(((RE_const (node) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> p2_v)
|--
  (sll res (insert (a) (l)) )
.

Definition insertion_partial_solve_wit_1 :=
forall (l: (@list Z)) (a: Z) (node: Z) (l1: (@list Z)) (l2: (@list Z)) (p2: Z) (p2_v: Z)  (PreH1 : (p2_v <> 0)) (PreH2 : (l = ((@app Z) (l1) (l2)))) (PreH3 : (strict_upperbound a l1 )) (PreH4 : (node <> 0)),
  ((&(((RE_const (node) (FET_struct "list"))) ->ₛ "data")) # Int  |-> a)
  **  (sllbseg ( &( "res" ) ) p2 l1 )
  **  ((p2) # Ptr  |-> p2_v)
  **  (sll p2_v l2 )
  **  ((&(((RE_const (node) (FET_struct "list"))) ->ₛ "next")) # Ptr  |->_)
|--
  EX (x: Z)  (l0: (@list Z))  (y: Z) ,
  “ (l2 = ((@cons Z) (x) (l0))) ”
  &&  “ (p2_v <> 0) ”
  &&  “ (l = ((@app Z) (l1) (l2))) ”
  &&  “ (strict_upperbound a l1 ) ”
  &&  “ (node <> 0) ”
  &&  ((&(((RE_const (p2_v) (FET_struct "list"))) ->ₛ "data")) # Int  |-> x)
  **  (sll y l0 )
  **  ((&(((RE_const (p2_v) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> y)
  **  ((&(((RE_const (node) (FET_struct "list"))) ->ₛ "data")) # Int  |-> a)
  **  (sllbseg ( &( "res" ) ) p2 l1 )
  **  ((p2) # Ptr  |-> p2_v)
  **  ((&(((RE_const (node) (FET_struct "list"))) ->ₛ "next")) # Ptr  |->_)
.

Definition insertion_partial_solve_wit_2 :=
forall (l: (@list Z)) (a: Z) (node: Z) (l1: (@list Z)) (l2: (@list Z)) (p2: Z) (p2_v: Z) (x: Z) (l0: (@list Z)) (y: Z)  (PreH1 : (x < a)) (PreH2 : (l2 = ((@cons Z) (x) (l0)))) (PreH3 : (p2_v <> 0)) (PreH4 : (l = ((@app Z) (l1) (l2)))) (PreH5 : (strict_upperbound a l1 )) (PreH6 : (node <> 0)),
  ((&(((RE_const (p2_v) (FET_struct "list"))) ->ₛ "data")) # Int  |-> x)
  **  (sll y l0 )
  **  ((&(((RE_const (p2_v) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> y)
  **  ((&(((RE_const (node) (FET_struct "list"))) ->ₛ "data")) # Int  |-> a)
  **  (sllbseg ( &( "res" ) ) p2 l1 )
  **  ((p2) # Ptr  |-> p2_v)
  **  ((&(((RE_const (node) (FET_struct "list"))) ->ₛ "next")) # Ptr  |->_)
|--
  “ (p2_v <> 0) ”
  &&  “ (x < a) ”
  &&  “ (l2 = ((@cons Z) (x) (l0))) ”
  &&  “ (p2_v <> 0) ”
  &&  “ (l = ((@app Z) (l1) (l2))) ”
  &&  “ (strict_upperbound a l1 ) ”
  &&  “ (node <> 0) ”
  &&  ((p2) # Ptr  |-> p2_v)
  **  (sll p2_v ((@cons Z) (x) (l0)) )
  **  ((&(((RE_const (node) (FET_struct "list"))) ->ₛ "data")) # Int  |-> a)
  **  (sllbseg ( &( "res" ) ) p2 l1 )
  **  ((&(((RE_const (node) (FET_struct "list"))) ->ₛ "next")) # Ptr  |->_)
.

Definition insertion_partial_solve_wit_3 :=
forall (l: (@list Z)) (a: Z) (node: Z) (l1: (@list Z)) (l2: (@list Z)) (p2: Z) (p2_v: Z) (x: Z) (l0: (@list Z)) (y: Z)  (PreH1 : (x >= a)) (PreH2 : (l2 = ((@cons Z) (x) (l0)))) (PreH3 : (p2_v <> 0)) (PreH4 : (l = ((@app Z) (l1) (l2)))) (PreH5 : (strict_upperbound a l1 )) (PreH6 : (node <> 0)),
  ((&(((RE_const (p2_v) (FET_struct "list"))) ->ₛ "data")) # Int  |-> x)
  **  (sll y l0 )
  **  ((&(((RE_const (p2_v) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> y)
  **  ((&(((RE_const (node) (FET_struct "list"))) ->ₛ "data")) # Int  |-> a)
  **  (sllbseg ( &( "res" ) ) p2 l1 )
  **  ((p2) # Ptr  |-> node)
  **  ((&(((RE_const (node) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> p2_v)
|--
  “ (node = node) ”
  &&  “ (x >= a) ”
  &&  “ (l2 = ((@cons Z) (x) (l0))) ”
  &&  “ (p2_v <> 0) ”
  &&  “ (l = ((@app Z) (l1) (l2))) ”
  &&  “ (strict_upperbound a l1 ) ”
  &&  “ (node <> 0) ”
  &&  ((p2) # Ptr  |-> node)
  **  (sllbseg ( &( "res" ) ) p2 l1 )
  **  ((&(((RE_const (p2_v) (FET_struct "list"))) ->ₛ "data")) # Int  |-> x)
  **  (sll y l0 )
  **  ((&(((RE_const (p2_v) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> y)
  **  ((&(((RE_const (node) (FET_struct "list"))) ->ₛ "data")) # Int  |-> a)
  **  ((&(((RE_const (node) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> p2_v)
.

Definition insertion_partial_solve_wit_4 :=
forall (l: (@list Z)) (a: Z) (node: Z) (l1: (@list Z)) (l2: (@list Z)) (p2: Z) (p2_v: Z)  (PreH1 : (p2_v = 0)) (PreH2 : (l = ((@app Z) (l1) (l2)))) (PreH3 : (strict_upperbound a l1 )) (PreH4 : (node <> 0)),
  ((&(((RE_const (node) (FET_struct "list"))) ->ₛ "data")) # Int  |-> a)
  **  (sllbseg ( &( "res" ) ) p2 l1 )
  **  ((p2) # Ptr  |-> node)
  **  (sll p2_v l2 )
  **  ((&(((RE_const (node) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> p2_v)
|--
  “ (node = node) ”
  &&  “ (p2_v = 0) ”
  &&  “ (l = ((@app Z) (l1) (l2))) ”
  &&  “ (strict_upperbound a l1 ) ”
  &&  “ (node <> 0) ”
  &&  ((p2) # Ptr  |-> node)
  **  (sllbseg ( &( "res" ) ) p2 l1 )
  **  ((&(((RE_const (node) (FET_struct "list"))) ->ₛ "data")) # Int  |-> a)
  **  (sll p2_v l2 )
  **  ((&(((RE_const (node) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> p2_v)
.

Definition insertion_which_implies_wit_1 :=
forall (l2: (@list Z)) (p2: Z) (p2_v: Z)  (PreH1 : (p2_v <> 0)),
  ((p2) # Ptr  |-> p2_v)
  **  (sll p2_v l2 )
|--
  EX (l3: (@list Z))  (p2_v_data: Z)  (p2_v_next: Z) ,
  “ (l2 = ((@cons Z) (p2_v_data) (l3))) ”
  &&  ((p2) # Ptr  |-> p2_v)
  **  ((&(((RE_const (p2_v) (FET_struct "list"))) ->ₛ "data")) # Int  |-> p2_v_data)
  **  ((&(((RE_const (p2_v) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> p2_v_next)
  **  (sll p2_v_next l3 )
.

Definition insertion_which_implies_wit_2 :=
(
forall (l1: (@list Z)) (p2: Z) (node: Z) (p2_v: Z)  (PreH1 : (p2_v = node)),
  ((p2) # Ptr  |-> p2_v)
  **  (sllbseg ( &( "res" ) ) p2 l1 )
|--
  EX (res: Z) ,
  ((( &( "res" ) )) # Ptr  |-> res)
  **  (sllseg res node l1 )
) \/
(
forall (l1: (@list Z)) (p2: Z) (node: Z) (p2_v: Z)  (PreH1 : (p2_v = node)),
  ((p2) # Ptr  |-> p2_v)
  **  (sllbseg ( &( "res" ) ) p2 l1 )
|--
  EX (res: Z) ,
  ((( &( "res" ) )) # Ptr  |-> res)
  **  (sllseg res node l1 )
).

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
  ((( &( "res" ) )) # Ptr  |-> res)
  **  (sll res l0 )
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  (sll p l2 )
  **  ((( &( "q" ) )) # Ptr  |->_)
  **  ((( &( "x" ) )) # Ptr  |-> x)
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
forall (l: (@list Z)) (l0: (@list Z)) (l1: (@list Z)) (l2: (@list Z)) (p: Z) (l3: (@list Z)) (p_data: Z) (p_next: Z) (retval: Z) (l0_2: (@list Z))  (PreH1 : (l0_2 = (insert (p_data) (l0)))) (PreH2 : (l2 = ((@cons Z) (p_data) (l3)))) (PreH3 : (p <> 0)) (PreH4 : (l = ((@app Z) (l1) (l2)))) (PreH5 : (Permutation l1 l0 )) (PreH6 : (increasing l0 )),
  (sll retval l0_2 )
  **  (sll p_next l3 )
  **  ((( &( "q" ) )) # Ptr  |-> p_next)
|--
  EX (l0_3: (@list Z))  (l1_2: (@list Z))  (l2_2: (@list Z)) ,
  “ (l = ((@app Z) (l1_2) (l2_2))) ”
  &&  “ (Permutation l1_2 l0_3 ) ”
  &&  “ (increasing l0_3 ) ”
  &&  (sll retval l0_3 )
  **  (sll p_next l2_2 )
  **  ((( &( "q" ) )) # Ptr  |->_)
) \/
(
forall (l: (@list Z)) (l0: (@list Z)) (l1: (@list Z)) (l2: (@list Z)) (p: Z) (l3: (@list Z)) (p_data: Z) (l0_2: (@list Z))  (PreH1 : (l0_2 = (insert (p_data) (l0)))) (PreH2 : (l2 = ((@cons Z) (p_data) (l3)))) (PreH3 : (p <> 0)) (PreH4 : (l = ((@app Z) (l1) (l2)))) (PreH5 : (Permutation l1 l0 )) (PreH6 : (increasing l0 )),
  TT && emp 
|--
  EX (l1_2: (@list Z)) ,
  “ (((@app Z) (l1) (l2)) = ((@app Z) (l1_2) (l3))) ”
  &&  “ (Permutation l1_2 (insert (p_data) (l0)) ) ”
  &&  “ (increasing (insert (p_data) (l0)) ) ”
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
  “ (p <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (l = ((@app Z) (l1) (l2))) ”
  &&  “ (Permutation l1 l0 ) ”
  &&  “ (increasing l0 ) ”
  &&  (sll p l2 )
  **  (sll res l0 )
.

Definition insertion_sort_partial_solve_wit_2 :=
forall (l: (@list Z)) (l0: (@list Z)) (l1: (@list Z)) (l2: (@list Z)) (res: Z) (p: Z) (l3: (@list Z)) (p_data: Z) (p_next: Z)  (PreH1 : (l2 = ((@cons Z) (p_data) (l3)))) (PreH2 : (p <> 0)) (PreH3 : (l = ((@app Z) (l1) (l2)))) (PreH4 : (Permutation l1 l0 )) (PreH5 : (increasing l0 )),
  ((&(((RE_const (p) (FET_struct "list"))) ->ₛ "data")) # Int  |-> p_data)
  **  ((&(((RE_const (p) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> p_next)
  **  (sll p_next l3 )
  **  (sll res l0 )
|--
  “ (p <> 0) ”
  &&  “ (l2 = ((@cons Z) (p_data) (l3))) ”
  &&  “ (p <> 0) ”
  &&  “ (l = ((@app Z) (l1) (l2))) ”
  &&  “ (Permutation l1 l0 ) ”
  &&  “ (increasing l0 ) ”
  &&  ((&(((RE_const (p) (FET_struct "list"))) ->ₛ "data")) # Int  |-> p_data)
  **  (sll res l0 )
  **  ((&(((RE_const (p) (FET_struct "list"))) ->ₛ "next")) # Ptr  |->_)
  **  (sll p_next l3 )
.

Definition insertion_sort_which_implies_wit_1 :=
forall (l2: (@list Z)) (p: Z)  (PreH1 : (p <> 0)),
  (sll p l2 )
|--
  EX (l3: (@list Z))  (p_data: Z)  (p_next: Z) ,
  “ (l2 = ((@cons Z) (p_data) (l3))) ”
  &&  ((&(((RE_const (p) (FET_struct "list"))) ->ₛ "data")) # Int  |-> p_data)
  **  ((&(((RE_const (p) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> p_next)
  **  (sll p_next l3 )
.

Module Type VC_Correct.

Include sll_Strategy_Correct.

Axiom proof_of_insertion_safety_wit_1 : insertion_safety_wit_1.
Axiom proof_of_insertion_entail_wit_1 : insertion_entail_wit_1.
Axiom proof_of_insertion_entail_wit_2 : insertion_entail_wit_2.
Axiom proof_of_insertion_return_wit_1 : insertion_return_wit_1.
Axiom proof_of_insertion_return_wit_2 : insertion_return_wit_2.
Axiom proof_of_insertion_partial_solve_wit_1 : insertion_partial_solve_wit_1.
Axiom proof_of_insertion_partial_solve_wit_2 : insertion_partial_solve_wit_2.
Axiom proof_of_insertion_partial_solve_wit_3 : insertion_partial_solve_wit_3.
Axiom proof_of_insertion_partial_solve_wit_4 : insertion_partial_solve_wit_4.
Axiom proof_of_insertion_which_implies_wit_1 : insertion_which_implies_wit_1.
Axiom proof_of_insertion_which_implies_wit_2 : insertion_which_implies_wit_2.
Axiom proof_of_insertion_sort_safety_wit_1 : insertion_sort_safety_wit_1.
Axiom proof_of_insertion_sort_safety_wit_2 : insertion_sort_safety_wit_2.
Axiom proof_of_insertion_sort_entail_wit_1 : insertion_sort_entail_wit_1.
Axiom proof_of_insertion_sort_entail_wit_2 : insertion_sort_entail_wit_2.
Axiom proof_of_insertion_sort_return_wit_1 : insertion_sort_return_wit_1.
Axiom proof_of_insertion_sort_partial_solve_wit_1 : insertion_sort_partial_solve_wit_1.
Axiom proof_of_insertion_sort_partial_solve_wit_2 : insertion_sort_partial_solve_wit_2.
Axiom proof_of_insertion_sort_which_implies_wit_1 : insertion_sort_which_implies_wit_1.

End VC_Correct.
