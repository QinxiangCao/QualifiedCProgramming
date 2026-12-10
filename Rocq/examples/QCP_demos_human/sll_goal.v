From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_human.sll_lib.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_human Require Import sll_strategy_goal.
From SimpleC.EE.QCP_demos_human Require Import sll_strategy_proof.

Module Specs.
Module append_2p.
Definition default : naive_C_Rules.Spec ([ * struct "list";  * struct "list"],  * struct "list")%ctype :=
  fun F =>
ALL (l1: (@list Z)),
ALL (l2: (@list Z)),
HoareFun ([ * struct "list";  * struct "list"],  * struct "list")%ctype
  (fun '((_ as x), (_ as y)) =>
  ((sll x l1 )
  **  (sll y l2 )))
  (fun '((_ as x), (_ as y)) retval =>
  ((sll retval ((@app Z) (l1) (l2)) )))
  F.
End append_2p.
Module append_long.
Definition default : naive_C_Rules.Spec ([ * struct "list";  * struct "list"],  * struct "list")%ctype :=
  fun F =>
ALL (l1: (@list Z)),
ALL (l2: (@list Z)),
HoareFun ([ * struct "list";  * struct "list"],  * struct "list")%ctype
  (fun '((_ as x), (_ as y)) =>
  ((sll x l1 )
  **  (sll y l2 )))
  (fun '((_ as x), (_ as y)) retval =>
  ((sll retval ((@app Z) (l1) (l2)) )))
  F.
End append_long.
Module append.
Definition default : naive_C_Rules.Spec ([ * struct "list";  * struct "list"],  * struct "list")%ctype :=
  fun F =>
ALL (l1: (@list Z)),
ALL (l2: (@list Z)),
HoareFun ([ * struct "list";  * struct "list"],  * struct "list")%ctype
  (fun '((_ as x), (_ as y)) =>
  ((sll x l1 )
  **  (sll y l2 )))
  (fun '((_ as x), (_ as y)) retval =>
  ((sll retval ((@app Z) (l1) (l2)) )))
  F.
End append.
Module reverse_alter_style3.
Definition default : naive_C_Rules.Spec ([ * struct "list"],  * struct "list")%ctype :=
  fun F =>
ALL (l: (@list Z)),
HoareFun ([ * struct "list"],  * struct "list")%ctype
  (fun p =>
  ((sll p l )))
  (fun p retval =>
  ((sll retval ((@rev Z) (l)) )))
  F.
End reverse_alter_style3.
Module reverse_alter_style2.
Definition default : naive_C_Rules.Spec ([ * struct "list"],  * struct "list")%ctype :=
  fun F =>
ALL (l: (@list Z)),
HoareFun ([ * struct "list"],  * struct "list")%ctype
  (fun p =>
  ((sll p l )))
  (fun p retval =>
  ((sll retval ((@rev Z) (l)) )))
  F.
End reverse_alter_style2.
Module reverse_alter_style1.
Definition default : naive_C_Rules.Spec ([ * struct "list"],  * struct "list")%ctype :=
  fun F =>
ALL (l: (@list Z)),
HoareFun ([ * struct "list"],  * struct "list")%ctype
  (fun p =>
  ((sll p l )))
  (fun p retval =>
  ((sll retval ((@rev Z) (l)) )))
  F.
End reverse_alter_style1.
Module reverse.
Definition default : naive_C_Rules.Spec ([ * struct "list"],  * struct "list")%ctype :=
  fun F =>
ALL (l: (@list Z)),
HoareFun ([ * struct "list"],  * struct "list")%ctype
  (fun p =>
  ((sll p l )))
  (fun p retval =>
  ((sll retval ((@rev Z) (l)) )))
  F.
End reverse.
Module length.
Definition default : naive_C_Rules.Spec ([ * struct "list"], i32)%ctype :=
  fun F =>
ALL (l: (@list Z)),
HoareFun ([ * struct "list"], i32)%ctype
  (fun p =>
  (“ (((@Zlength Z) (l)) <= INT_MAX) ”
  &&  (sll p l )))
  (fun p retval =>
  (“ (retval = ((@Zlength Z) (l))) ”
  &&  (sll p l )))
  F.
End length.
End Specs.

Module FnPtrSpec.
Module append_2p.
Definition default : Assertion :=
  func_ptr_spec ( &( "append_2p" ) ) Specs.append_2p.default.
End append_2p.
Module append_long.
Definition default : Assertion :=
  func_ptr_spec ( &( "append_long" ) ) Specs.append_long.default.
End append_long.
Module append.
Definition default : Assertion :=
  func_ptr_spec ( &( "append" ) ) Specs.append.default.
End append.
Module reverse_alter_style3.
Definition default : Assertion :=
  func_ptr_spec ( &( "reverse_alter_style3" ) ) Specs.reverse_alter_style3.default.
End reverse_alter_style3.
Module reverse_alter_style2.
Definition default : Assertion :=
  func_ptr_spec ( &( "reverse_alter_style2" ) ) Specs.reverse_alter_style2.default.
End reverse_alter_style2.
Module reverse_alter_style1.
Definition default : Assertion :=
  func_ptr_spec ( &( "reverse_alter_style1" ) ) Specs.reverse_alter_style1.default.
End reverse_alter_style1.
Module reverse.
Definition default : Assertion :=
  func_ptr_spec ( &( "reverse" ) ) Specs.reverse.default.
End reverse.
Module length.
Definition default : Assertion :=
  func_ptr_spec ( &( "length" ) ) Specs.length.default.
End length.
End FnPtrSpec.

(*----- Function length -----*)

Definition length_safety_wit_1 :=
forall (l: (@list Z)) (p: Z)  (PreH1 : (((@Zlength Z) (l)) <= INT_MAX)),
  ((( &( "n" ) )) # Int  |->_)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  (sll p l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition length_safety_wit_2 :=
(
forall (l: (@list Z)) (p: Z) (l1: (@list Z)) (l2: (@list Z)) (n: Z) (p_2: Z) (l3: (@list Z)) (p_data: Z) (p_next: Z)  (PreH1 : (l2 = ((@cons Z) (p_data) (l3)))) (PreH2 : (l = ((@app Z) (l1) (l2)))) (PreH3 : (n = ((@Zlength Z) (l1)))) (PreH4 : (((@Zlength Z) (l)) <= INT_MAX)) (PreH5 : (p_2 <> 0)),
  ((( &( "p" ) )) # Ptr  |-> p_2)
  **  ((&((p_2)  # "list" ->ₛ "data")) # Int  |-> p_data)
  **  ((&((p_2)  # "list" ->ₛ "next")) # Ptr  |-> p_next)
  **  (sll p_next l3 )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (sllseg p p_2 l1 )
|--
  “ ((n + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n + 1 )) ”
) \/
(
forall (l: (@list Z)) (p: Z) (l1: (@list Z)) (l2: (@list Z)) (n: Z) (p_2: Z) (l3: (@list Z)) (p_data: Z) (p_next: Z)  (PreH1 : (l2 = ((@cons Z) (p_data) (l3)))) (PreH2 : (l = ((@app Z) (l1) (l2)))) (PreH3 : (n = ((@Zlength Z) (l1)))) (PreH4 : (((@Zlength Z) (l)) <= INT_MAX)) (PreH5 : (p_2 <> 0)),
  ((( &( "p" ) )) # Ptr  |-> p_2)
  **  ((&((p_2)  # "list" ->ₛ "data")) # Int  |-> p_data)
  **  ((&((p_2)  # "list" ->ₛ "next")) # Ptr  |-> p_next)
  **  (sll p_next l3 )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (sllseg p p_2 l1 )
|--
  “ ((n + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n + 1 )) ”
).

Definition length_safety_wit_2_split_goal_1 :=
forall (l: (@list Z)) (p: Z) (l1: (@list Z)) (l2: (@list Z)) (n: Z) (p_2: Z) (l3: (@list Z)) (p_data: Z) (p_next: Z)  (PreH1 : (l2 = ((@cons Z) (p_data) (l3)))) (PreH2 : (l = ((@app Z) (l1) (l2)))) (PreH3 : (n = ((@Zlength Z) (l1)))) (PreH4 : (((@Zlength Z) (l)) <= INT_MAX)) (PreH5 : (p_2 <> 0)),
  ((( &( "p" ) )) # Ptr  |-> p_2)
  **  ((&((p_2)  # "list" ->ₛ "data")) # Int  |-> p_data)
  **  ((&((p_2)  # "list" ->ₛ "next")) # Ptr  |-> p_next)
  **  (sll p_next l3 )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (sllseg p p_2 l1 )
|--
  “ ((n + 1 ) <= INT_MAX) ”
.

Definition length_safety_wit_2_split_goal_2 :=
forall (l: (@list Z)) (p: Z) (l1: (@list Z)) (l2: (@list Z)) (n: Z) (p_2: Z) (l3: (@list Z)) (p_data: Z) (p_next: Z)  (PreH1 : (l2 = ((@cons Z) (p_data) (l3)))) (PreH2 : (l = ((@app Z) (l1) (l2)))) (PreH3 : (n = ((@Zlength Z) (l1)))) (PreH4 : (((@Zlength Z) (l)) <= INT_MAX)) (PreH5 : (p_2 <> 0)),
  ((( &( "p" ) )) # Ptr  |-> p_2)
  **  ((&((p_2)  # "list" ->ₛ "data")) # Int  |-> p_data)
  **  ((&((p_2)  # "list" ->ₛ "next")) # Ptr  |-> p_next)
  **  (sll p_next l3 )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (sllseg p p_2 l1 )
|--
  “ ((INT_MIN) <= (n + 1 )) ”
.

Definition length_safety_wit_3 :=
forall (l: (@list Z)) (p: Z) (l1: (@list Z)) (l2: (@list Z)) (n: Z) (p_2: Z) (l3: (@list Z)) (p_data: Z) (p_next: Z)  (PreH1 : (l2 = ((@cons Z) (p_data) (l3)))) (PreH2 : (l = ((@app Z) (l1) (l2)))) (PreH3 : (n = ((@Zlength Z) (l1)))) (PreH4 : (((@Zlength Z) (l)) <= INT_MAX)) (PreH5 : (p_2 <> 0)),
  ((( &( "p" ) )) # Ptr  |-> p_2)
  **  ((&((p_2)  # "list" ->ₛ "data")) # Int  |-> p_data)
  **  ((&((p_2)  # "list" ->ₛ "next")) # Ptr  |-> p_next)
  **  (sll p_next l3 )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (sllseg p p_2 l1 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition length_entail_wit_1 :=
(
forall (l: (@list Z)) (p: Z)  (PreH1 : (((@Zlength Z) (l)) <= INT_MAX)),
  (sll p l )
|--
  EX (l1: (@list Z))  (l2: (@list Z)) ,
  “ (l = ((@app Z) (l1) (l2))) ”
  &&  “ (0 = ((@Zlength Z) (l1))) ”
  &&  “ (((@Zlength Z) (l)) <= INT_MAX) ”
  &&  (sllseg p p l1 )
  **  (sll p l2 )
) \/
(
forall (l: (@list Z))  (PreH1 : (((@Zlength Z) (l)) <= INT_MAX)),
  TT && emp 
|--
  “ (0 = ((@Zlength Z) ((@nil Z)))) ”
  &&  “ (l = ((@app Z) ((@nil Z)) (l))) ”
  &&  emp
).

Definition length_entail_wit_1_split_goal_1 :=
forall (l: (@list Z))  (PreH1 : (((@Zlength Z) (l)) <= INT_MAX)),
  (0 = ((@Zlength Z) ((@nil Z))))
.

Definition length_entail_wit_1_split_goal_2 :=
forall (l: (@list Z))  (PreH1 : (((@Zlength Z) (l)) <= INT_MAX)),
  (l = ((@app Z) ((@nil Z)) (l)))
.

Definition length_entail_wit_2 :=
(
forall (l: (@list Z)) (p: Z) (l1: (@list Z)) (l2: (@list Z)) (n: Z) (p_2: Z) (l3: (@list Z)) (p_data: Z) (p_next: Z)  (PreH1 : (l2 = ((@cons Z) (p_data) (l3)))) (PreH2 : (l = ((@app Z) (l1) (l2)))) (PreH3 : (n = ((@Zlength Z) (l1)))) (PreH4 : (((@Zlength Z) (l)) <= INT_MAX)) (PreH5 : (p_2 <> 0)),
  ((&((p_2)  # "list" ->ₛ "data")) # Int  |-> p_data)
  **  ((&((p_2)  # "list" ->ₛ "next")) # Ptr  |-> p_next)
  **  (sll p_next l3 )
  **  (sllseg p p_2 l1 )
|--
  EX (l1_2: (@list Z))  (l2_2: (@list Z)) ,
  “ (l = ((@app Z) (l1_2) (l2_2))) ”
  &&  “ ((n + 1 ) = ((@Zlength Z) (l1_2))) ”
  &&  “ (((@Zlength Z) (l)) <= INT_MAX) ”
  &&  (sllseg p p_next l1_2 )
  **  (sll p_next l2_2 )
) \/
(
forall (l: (@list Z)) (p: Z) (l1: (@list Z)) (l2: (@list Z)) (n: Z) (p_2: Z) (l3: (@list Z)) (p_data: Z) (p_next: Z)  (PreH1 : (p_data <= INT_MAX)) (PreH2 : (p_data >= INT_MIN)) (PreH3 : (l2 = ((@cons Z) (p_data) (l3)))) (PreH4 : (l = ((@app Z) (l1) (l2)))) (PreH5 : (n = ((@Zlength Z) (l1)))) (PreH6 : (((@Zlength Z) (l)) <= INT_MAX)) (PreH7 : (p_2 <> 0)),
  ((&((p_2)  # "list" ->ₛ "data")) # Int  |-> p_data)
  **  ((&((p_2)  # "list" ->ₛ "next")) # Ptr  |-> p_next)
  **  (sllseg p p_2 l1 )
|--
  EX (l1_2: (@list Z)) ,
  “ (l = ((@app Z) (l1_2) (l3))) ”
  &&  “ ((n + 1 ) = ((@Zlength Z) (l1_2))) ”
  &&  “ (((@Zlength Z) (l)) <= INT_MAX) ”
  &&  (sllseg p p_next l1_2 )
).

Definition length_return_wit_1 :=
(
forall (l: (@list Z)) (p: Z) (l1: (@list Z)) (l2: (@list Z)) (n: Z) (p_2: Z)  (PreH1 : (l = ((@app Z) (l1) (l2)))) (PreH2 : (n = ((@Zlength Z) (l1)))) (PreH3 : (((@Zlength Z) (l)) <= INT_MAX)) (PreH4 : (p_2 = 0)),
  (sllseg p p_2 l1 )
  **  (sll p_2 l2 )
|--
  “ (n = ((@Zlength Z) (l))) ”
  &&  (sll p l )
) \/
(
forall (l: (@list Z)) (p: Z) (l1: (@list Z)) (l2: (@list Z)) (n: Z) (p_2: Z)  (PreH1 : (l = ((@app Z) (l1) (l2)))) (PreH2 : (n = ((@Zlength Z) (l1)))) (PreH3 : (((@Zlength Z) (l)) <= INT_MAX)) (PreH4 : (p_2 = 0)),
  (sllseg p p_2 l1 )
  **  (sll p_2 l2 )
|--
  “ (n = ((@Zlength Z) (l))) ”
  &&  (sll p l )
).

Definition length_return_wit_1_split_goal_1 :=
forall (l: (@list Z)) (p: Z) (l1: (@list Z)) (l2: (@list Z)) (n: Z) (p_2: Z)  (PreH1 : (l = ((@app Z) (l1) (l2)))) (PreH2 : (n = ((@Zlength Z) (l1)))) (PreH3 : (((@Zlength Z) (l)) <= INT_MAX)) (PreH4 : (p_2 = 0)),
  (sllseg p p_2 l1 )
  **  (sll p_2 l2 )
|--
  “ (n = ((@Zlength Z) (l))) ”
.

Definition length_return_wit_1_split_goal_spatial :=
forall (l: (@list Z)) (p: Z) (l1: (@list Z)) (l2: (@list Z)) (n: Z) (p_2: Z)  (PreH1 : (l = ((@app Z) (l1) (l2)))) (PreH2 : (n = ((@Zlength Z) (l1)))) (PreH3 : (((@Zlength Z) (l)) <= INT_MAX)) (PreH4 : (p_2 = 0)),
  (sllseg p p_2 l1 )
  **  (sll p_2 l2 )
|--
  (sll p l )
.

Definition length_partial_solve_wit_1 :=
forall (l: (@list Z)) (p: Z) (l1: (@list Z)) (l2: (@list Z)) (n: Z) (p_2: Z)  (PreH1 : (l = ((@app Z) (l1) (l2)))) (PreH2 : (n = ((@Zlength Z) (l1)))) (PreH3 : (((@Zlength Z) (l)) <= INT_MAX)) (PreH4 : (p_2 <> 0)),
  (sllseg p p_2 l1 )
  **  (sll p_2 l2 )
|--
  “ (p_2 <> 0) ”
  &&  “ (l = ((@app Z) (l1) (l2))) ”
  &&  “ (n = ((@Zlength Z) (l1))) ”
  &&  “ (((@Zlength Z) (l)) <= INT_MAX) ”
  &&  “ (p_2 <> 0) ”
  &&  (sll p_2 l2 )
  **  (sllseg p p_2 l1 )
.

Definition length_which_implies_wit_1 :=
forall (l2: (@list Z)) (p: Z)  (PreH1 : (p <> 0)),
  (sll p l2 )
|--
  EX (l3: (@list Z))  (p_data: Z)  (p_next: Z) ,
  “ (l2 = ((@cons Z) (p_data) (l3))) ”
  &&  ((&((p)  # "list" ->ₛ "data")) # Int  |-> p_data)
  **  ((&((p)  # "list" ->ₛ "next")) # Ptr  |-> p_next)
  **  (sll p_next l3 )
.

(*----- Function reverse -----*)

Definition reverse_safety_wit_1 :=
forall (l: (@list Z)) (p: Z) ,
  ((( &( "w" ) )) # Ptr  |->_)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  (sll p l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition reverse_entail_wit_1 :=
(
forall (l: (@list Z)) (p: Z) ,
  (sll p l )
|--
  EX (l1: (@list Z))  (l2: (@list Z)) ,
  “ (l = ((@app Z) (((@rev Z) (l1))) (l2))) ”
  &&  (sll 0 l1 )
  **  (sll p l2 )
) \/
(
forall (l: (@list Z)) ,
  TT && emp 
|--
  “ (l = ((@app Z) (((@rev Z) ((@nil Z)))) (l))) ”
  &&  emp
).

Definition reverse_entail_wit_1_split_goal_1 :=
forall (l: (@list Z)) ,
  (l = ((@app Z) (((@rev Z) ((@nil Z)))) (l)))
.

Definition reverse_entail_wit_2 :=
(
forall (l: (@list Z)) (l1: (@list Z)) (l2: (@list Z)) (w: Z) (v: Z) (l2_new: (@list Z)) (v_data: Z) (v_next: Z)  (PreH1 : (l2 = ((@cons Z) (v_data) (l2_new)))) (PreH2 : (l = ((@app Z) (((@rev Z) (l1))) (l2)))) (PreH3 : (v <> 0)),
  ((&((v)  # "list" ->ₛ "data")) # Int  |-> v_data)
  **  ((&((v)  # "list" ->ₛ "next")) # Ptr  |-> w)
  **  (sll v_next l2_new )
  **  (sll w l1 )
|--
  EX (l1_2: (@list Z))  (l2_2: (@list Z)) ,
  “ (l = ((@app Z) (((@rev Z) (l1_2))) (l2_2))) ”
  &&  (sll v l1_2 )
  **  (sll v_next l2_2 )
) \/
(
forall (l: (@list Z)) (l1: (@list Z)) (l2: (@list Z)) (v: Z) (l2_new: (@list Z)) (v_data: Z)  (PreH1 : (l2 = ((@cons Z) (v_data) (l2_new)))) (PreH2 : (l = ((@app Z) (((@rev Z) (l1))) (l2)))) (PreH3 : (v <> 0)),
  TT && emp 
|--
  “ (l = ((@app Z) (((@rev Z) (((@cons Z) (v_data) (l1))))) (l2_new))) ”
  &&  emp
).

Definition reverse_entail_wit_2_split_goal_1 :=
forall (l: (@list Z)) (l1: (@list Z)) (l2: (@list Z)) (v: Z) (l2_new: (@list Z)) (v_data: Z)  (PreH1 : (l2 = ((@cons Z) (v_data) (l2_new)))) (PreH2 : (l = ((@app Z) (((@rev Z) (l1))) (l2)))) (PreH3 : (v <> 0)),
  (l = ((@app Z) (((@rev Z) (((@cons Z) (v_data) (l1))))) (l2_new)))
.

Definition reverse_return_wit_1 :=
(
forall (l: (@list Z)) (l1: (@list Z)) (l2: (@list Z)) (w: Z) (v: Z)  (PreH1 : (l = ((@app Z) (((@rev Z) (l1))) (l2)))) (PreH2 : (v = 0)),
  (sll w l1 )
  **  (sll v l2 )
|--
  (sll w ((@rev Z) (l)) )
) \/
(
forall (l: (@list Z)) (l1: (@list Z)) (l2: (@list Z)) (v: Z)  (PreH1 : (l = ((@app Z) (((@rev Z) (l1))) (l2)))) (PreH2 : (v = 0)),
  (sll v l2 )
|--
  “ (l1 = ((@rev Z) (l))) ”
  &&  emp
).

Definition reverse_return_wit_1_split_goal_1 :=
forall (l: (@list Z)) (l1: (@list Z)) (l2: (@list Z)) (v: Z)  (PreH1 : (l = ((@app Z) (((@rev Z) (l1))) (l2)))) (PreH2 : (v = 0)),
  (sll v l2 )
|--
  “ (l1 = ((@rev Z) (l))) ”
.

Definition reverse_return_wit_1_split_goal_spatial :=
forall (l: (@list Z)) (l1: (@list Z)) (l2: (@list Z)) (v: Z)  (PreH1 : (l = ((@app Z) (((@rev Z) (l1))) (l2)))) (PreH2 : (v = 0)),
  (sll v l2 )
|--
  TT && emp 
.

Definition reverse_partial_solve_wit_1 :=
forall (l: (@list Z)) (l1: (@list Z)) (l2: (@list Z)) (w: Z) (v: Z)  (PreH1 : (l = ((@app Z) (((@rev Z) (l1))) (l2)))) (PreH2 : (v <> 0)),
  (sll w l1 )
  **  (sll v l2 )
|--
  “ (v <> 0) ”
  &&  “ (l = ((@app Z) (((@rev Z) (l1))) (l2))) ”
  &&  “ (v <> 0) ”
  &&  (sll v l2 )
  **  (sll w l1 )
.

Definition reverse_which_implies_wit_1 :=
forall (l2: (@list Z)) (v: Z)  (PreH1 : (v <> 0)),
  (sll v l2 )
|--
  EX (l2_new: (@list Z))  (v_data: Z)  (v_next: Z) ,
  “ (l2 = ((@cons Z) (v_data) (l2_new))) ”
  &&  ((&((v)  # "list" ->ₛ "data")) # Int  |-> v_data)
  **  ((&((v)  # "list" ->ₛ "next")) # Ptr  |-> v_next)
  **  (sll v_next l2_new )
.

(*----- Function reverse_alter_style1 -----*)

Definition reverse_alter_style1_safety_wit_1 :=
forall (l: (@list Z)) (p: Z) ,
  ((( &( "w" ) )) # Ptr  |->_)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  (sll p l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition reverse_alter_style1_entail_wit_1 :=
(
forall (l: (@list Z)) (p: Z) ,
  (sll p l )
|--
  EX (l1: (@list Z))  (l2: (@list Z)) ,
  “ (l = ((@app Z) (((@rev Z) (l1))) (l2))) ”
  &&  (sll 0 l1 )
  **  (sll p l2 )
) \/
(
forall (l: (@list Z)) ,
  TT && emp 
|--
  “ (l = ((@app Z) (((@rev Z) ((@nil Z)))) (l))) ”
  &&  emp
).

Definition reverse_alter_style1_entail_wit_1_split_goal_1 :=
forall (l: (@list Z)) ,
  (l = ((@app Z) (((@rev Z) ((@nil Z)))) (l)))
.

Definition reverse_alter_style1_entail_wit_2 :=
(
forall (l: (@list Z)) (l1: (@list Z)) (l2: (@list Z)) (w: Z) (v: Z) (x: Z) (xs: (@list Z)) (vn: Z)  (PreH1 : (l2 = ((@cons Z) (x) (xs)))) (PreH2 : (l = ((@app Z) (((@rev Z) (l1))) (l2)))) (PreH3 : (v <> 0)),
  ((&((v)  # "list" ->ₛ "data")) # Int  |-> x)
  **  ((&((v)  # "list" ->ₛ "next")) # Ptr  |-> w)
  **  (sll vn xs )
  **  (sll w l1 )
|--
  EX (l1_2: (@list Z))  (l2_2: (@list Z)) ,
  “ (l = ((@app Z) (((@rev Z) (l1_2))) (l2_2))) ”
  &&  (sll v l1_2 )
  **  (sll vn l2_2 )
) \/
(
forall (l: (@list Z)) (l1: (@list Z)) (l2: (@list Z)) (v: Z) (x: Z) (xs: (@list Z))  (PreH1 : (l2 = ((@cons Z) (x) (xs)))) (PreH2 : (l = ((@app Z) (((@rev Z) (l1))) (l2)))) (PreH3 : (v <> 0)),
  TT && emp 
|--
  “ (l = ((@app Z) (((@rev Z) (((@cons Z) (x) (l1))))) (xs))) ”
  &&  emp
).

Definition reverse_alter_style1_entail_wit_2_split_goal_1 :=
forall (l: (@list Z)) (l1: (@list Z)) (l2: (@list Z)) (v: Z) (x: Z) (xs: (@list Z))  (PreH1 : (l2 = ((@cons Z) (x) (xs)))) (PreH2 : (l = ((@app Z) (((@rev Z) (l1))) (l2)))) (PreH3 : (v <> 0)),
  (l = ((@app Z) (((@rev Z) (((@cons Z) (x) (l1))))) (xs)))
.

Definition reverse_alter_style1_return_wit_1 :=
(
forall (l: (@list Z)) (l1: (@list Z)) (l2: (@list Z)) (w: Z) (v: Z)  (PreH1 : (l = ((@app Z) (((@rev Z) (l1))) (l2)))) (PreH2 : (v = 0)),
  (sll w l1 )
  **  (sll v l2 )
|--
  (sll w ((@rev Z) (l)) )
) \/
(
forall (l: (@list Z)) (l1: (@list Z)) (l2: (@list Z)) (v: Z)  (PreH1 : (l = ((@app Z) (((@rev Z) (l1))) (l2)))) (PreH2 : (v = 0)),
  (sll v l2 )
|--
  “ (l1 = ((@rev Z) (l))) ”
  &&  emp
).

Definition reverse_alter_style1_return_wit_1_split_goal_1 :=
forall (l: (@list Z)) (l1: (@list Z)) (l2: (@list Z)) (v: Z)  (PreH1 : (l = ((@app Z) (((@rev Z) (l1))) (l2)))) (PreH2 : (v = 0)),
  (sll v l2 )
|--
  “ (l1 = ((@rev Z) (l))) ”
.

Definition reverse_alter_style1_return_wit_1_split_goal_spatial :=
forall (l: (@list Z)) (l1: (@list Z)) (l2: (@list Z)) (v: Z)  (PreH1 : (l = ((@app Z) (((@rev Z) (l1))) (l2)))) (PreH2 : (v = 0)),
  (sll v l2 )
|--
  TT && emp 
.

Definition reverse_alter_style1_partial_solve_wit_1 :=
forall (l: (@list Z)) (l1: (@list Z)) (l2: (@list Z)) (w: Z) (v: Z)  (PreH1 : (l = ((@app Z) (((@rev Z) (l1))) (l2)))) (PreH2 : (v <> 0)),
  (sll w l1 )
  **  (sll v l2 )
|--
  “ (v <> 0) ”
  &&  “ (l = ((@app Z) (((@rev Z) (l1))) (l2))) ”
  &&  “ (v <> 0) ”
  &&  (sll v l2 )
  **  (sll w l1 )
.

Definition reverse_alter_style1_which_implies_wit_1 :=
forall (l2: (@list Z)) (v: Z)  (PreH1 : (v <> 0)),
  (sll v l2 )
|--
  EX (x: Z)  (xs: (@list Z))  (vn: Z) ,
  “ (l2 = ((@cons Z) (x) (xs))) ”
  &&  ((&((v)  # "list" ->ₛ "data")) # Int  |-> x)
  **  ((&((v)  # "list" ->ₛ "next")) # Ptr  |-> vn)
  **  (sll vn xs )
.

(*----- Function reverse_alter_style2 -----*)

Definition reverse_alter_style2_safety_wit_1 :=
forall (l: (@list Z)) (p: Z) ,
  ((( &( "w" ) )) # Ptr  |->_)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  (sll p l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition reverse_alter_style2_entail_wit_1 :=
(
forall (l: (@list Z)) (p: Z) ,
  (sll p l )
|--
  EX (l1: (@list Z))  (l2: (@list Z)) ,
  “ (l = ((@app Z) (((@rev Z) (l1))) (l2))) ”
  &&  (sll 0 l1 )
  **  (sll p l2 )
) \/
(
forall (l: (@list Z)) ,
  TT && emp 
|--
  “ (l = ((@app Z) (((@rev Z) ((@nil Z)))) (l))) ”
  &&  emp
).

Definition reverse_alter_style2_entail_wit_1_split_goal_1 :=
forall (l: (@list Z)) ,
  (l = ((@app Z) (((@rev Z) ((@nil Z)))) (l)))
.

Definition reverse_alter_style2_entail_wit_2 :=
(
forall (l: (@list Z)) (l1: (@list Z)) (l2: (@list Z)) (w_inv: Z) (v_inv: Z) (x: Z) (xs: (@list Z)) (v_inv_next: Z)  (PreH1 : (l2 = ((@cons Z) (x) (xs)))) (PreH2 : (l = ((@app Z) (((@rev Z) (l1))) (l2)))) (PreH3 : (v_inv <> 0)),
  ((&((v_inv)  # "list" ->ₛ "data")) # Int  |-> x)
  **  ((&((v_inv)  # "list" ->ₛ "next")) # Ptr  |-> w_inv)
  **  (sll v_inv_next xs )
  **  (sll w_inv l1 )
|--
  EX (l1_2: (@list Z))  (l2_2: (@list Z)) ,
  “ (l = ((@app Z) (((@rev Z) (l1_2))) (l2_2))) ”
  &&  (sll v_inv l1_2 )
  **  (sll v_inv_next l2_2 )
) \/
(
forall (l: (@list Z)) (l1: (@list Z)) (l2: (@list Z)) (v_inv: Z) (x: Z) (xs: (@list Z))  (PreH1 : (l2 = ((@cons Z) (x) (xs)))) (PreH2 : (l = ((@app Z) (((@rev Z) (l1))) (l2)))) (PreH3 : (v_inv <> 0)),
  TT && emp 
|--
  “ (l = ((@app Z) (((@rev Z) (((@cons Z) (x) (l1))))) (xs))) ”
  &&  emp
).

Definition reverse_alter_style2_entail_wit_2_split_goal_1 :=
forall (l: (@list Z)) (l1: (@list Z)) (l2: (@list Z)) (v_inv: Z) (x: Z) (xs: (@list Z))  (PreH1 : (l2 = ((@cons Z) (x) (xs)))) (PreH2 : (l = ((@app Z) (((@rev Z) (l1))) (l2)))) (PreH3 : (v_inv <> 0)),
  (l = ((@app Z) (((@rev Z) (((@cons Z) (x) (l1))))) (xs)))
.

Definition reverse_alter_style2_return_wit_1 :=
(
forall (l: (@list Z)) (l1: (@list Z)) (l2: (@list Z)) (w_inv: Z) (v_inv: Z)  (PreH1 : (l = ((@app Z) (((@rev Z) (l1))) (l2)))) (PreH2 : (v_inv = 0)),
  (sll w_inv l1 )
  **  (sll v_inv l2 )
|--
  (sll w_inv ((@rev Z) (l)) )
) \/
(
forall (l: (@list Z)) (l1: (@list Z)) (l2: (@list Z)) (v_inv: Z)  (PreH1 : (l = ((@app Z) (((@rev Z) (l1))) (l2)))) (PreH2 : (v_inv = 0)),
  (sll v_inv l2 )
|--
  “ (l1 = ((@rev Z) (l))) ”
  &&  emp
).

Definition reverse_alter_style2_return_wit_1_split_goal_1 :=
forall (l: (@list Z)) (l1: (@list Z)) (l2: (@list Z)) (v_inv: Z)  (PreH1 : (l = ((@app Z) (((@rev Z) (l1))) (l2)))) (PreH2 : (v_inv = 0)),
  (sll v_inv l2 )
|--
  “ (l1 = ((@rev Z) (l))) ”
.

Definition reverse_alter_style2_return_wit_1_split_goal_spatial :=
forall (l: (@list Z)) (l1: (@list Z)) (l2: (@list Z)) (v_inv: Z)  (PreH1 : (l = ((@app Z) (((@rev Z) (l1))) (l2)))) (PreH2 : (v_inv = 0)),
  (sll v_inv l2 )
|--
  TT && emp 
.

Definition reverse_alter_style2_partial_solve_wit_1 :=
forall (l: (@list Z)) (l1: (@list Z)) (l2: (@list Z)) (w_inv: Z) (v_inv: Z)  (PreH1 : (l = ((@app Z) (((@rev Z) (l1))) (l2)))) (PreH2 : (v_inv <> 0)),
  (sll w_inv l1 )
  **  (sll v_inv l2 )
|--
  “ (v_inv <> 0) ”
  &&  “ (l = ((@app Z) (((@rev Z) (l1))) (l2))) ”
  &&  “ (v_inv <> 0) ”
  &&  (sll v_inv l2 )
  **  (sll w_inv l1 )
.

Definition reverse_alter_style2_which_implies_wit_1 :=
forall (v_inv: Z) (l2: (@list Z))  (PreH1 : (v_inv <> 0)),
  (sll v_inv l2 )
|--
  EX (x: Z)  (xs: (@list Z))  (v_inv_next: Z) ,
  “ (l2 = ((@cons Z) (x) (xs))) ”
  &&  ((&((v_inv)  # "list" ->ₛ "data")) # Int  |-> x)
  **  ((&((v_inv)  # "list" ->ₛ "next")) # Ptr  |-> v_inv_next)
  **  (sll v_inv_next xs )
.

(*----- Function reverse_alter_style3 -----*)

Definition reverse_alter_style3_safety_wit_1 :=
forall (l: (@list Z)) (p: Z) ,
  ((( &( "v" ) )) # Ptr  |->_)
  **  ((( &( "w" ) )) # Ptr  |->_)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  (sll p l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition reverse_alter_style3_entail_wit_1 :=
forall (l: (@list Z)) (p: Z) ,
  (sll p l )
|--
  (sll 0 (@nil Z) )
  **  (sll p l )
.

Definition reverse_alter_style3_entail_wit_2 :=
forall (l: (@list Z)) (p: Z) ,
  (sll 0 (@nil Z) )
  **  (sll p l )
|--
  “ (0 = 0) ”
  &&  “ (p = p) ”
  &&  (sll 0 (@nil Z) )
  **  (sll p l )
.

Definition reverse_alter_style3_entail_wit_3 :=
(
forall (l: (@list Z)) (p: Z) (w: Z) (v: Z)  (PreH1 : (w = 0)) (PreH2 : (v = p)),
  (sll w (@nil Z) )
  **  (sll v l )
|--
  EX (l1: (@list Z))  (l2: (@list Z)) ,
  “ (l = ((@app Z) (((@rev Z) (l1))) (l2))) ”
  &&  (sll w l1 )
  **  (sll v l2 )
) \/
(
forall (l: (@list Z)) (p: Z) (w: Z) (v: Z)  (PreH1 : (w = 0)) (PreH2 : (w = 0)) (PreH3 : (v = p)),
  TT && emp 
|--
  “ (l = ((@app Z) (((@rev Z) ((@nil Z)))) (l))) ”
  &&  emp
).

Definition reverse_alter_style3_entail_wit_3_split_goal_1 :=
forall (l: (@list Z)) (p: Z) (w: Z) (v: Z)  (PreH1 : (w = 0)) (PreH2 : (w = 0)) (PreH3 : (v = p)),
  (l = ((@app Z) (((@rev Z) ((@nil Z)))) (l)))
.

Definition reverse_alter_style3_entail_wit_4 :=
(
forall (l: (@list Z)) (l1: (@list Z)) (l2: (@list Z)) (w: Z) (v: Z) (l2_new: (@list Z)) (v_data: Z) (v_next: Z)  (PreH1 : (l2 = ((@cons Z) (v_data) (l2_new)))) (PreH2 : (l = ((@app Z) (((@rev Z) (l1))) (l2)))) (PreH3 : (v <> 0)),
  ((&((v)  # "list" ->ₛ "data")) # Int  |-> v_data)
  **  ((&((v)  # "list" ->ₛ "next")) # Ptr  |-> w)
  **  (sll v_next l2_new )
  **  (sll w l1 )
|--
  EX (l1_2: (@list Z))  (l2_2: (@list Z)) ,
  “ (l = ((@app Z) (((@rev Z) (l1_2))) (l2_2))) ”
  &&  (sll v l1_2 )
  **  (sll v_next l2_2 )
) \/
(
forall (l: (@list Z)) (l1: (@list Z)) (l2: (@list Z)) (v: Z) (l2_new: (@list Z)) (v_data: Z)  (PreH1 : (l2 = ((@cons Z) (v_data) (l2_new)))) (PreH2 : (l = ((@app Z) (((@rev Z) (l1))) (l2)))) (PreH3 : (v <> 0)),
  TT && emp 
|--
  “ (l = ((@app Z) (((@rev Z) (((@cons Z) (v_data) (l1))))) (l2_new))) ”
  &&  emp
).

Definition reverse_alter_style3_entail_wit_4_split_goal_1 :=
forall (l: (@list Z)) (l1: (@list Z)) (l2: (@list Z)) (v: Z) (l2_new: (@list Z)) (v_data: Z)  (PreH1 : (l2 = ((@cons Z) (v_data) (l2_new)))) (PreH2 : (l = ((@app Z) (((@rev Z) (l1))) (l2)))) (PreH3 : (v <> 0)),
  (l = ((@app Z) (((@rev Z) (((@cons Z) (v_data) (l1))))) (l2_new)))
.

Definition reverse_alter_style3_return_wit_1 :=
(
forall (l: (@list Z)) (l1: (@list Z)) (l2: (@list Z)) (w: Z) (v: Z)  (PreH1 : (l = ((@app Z) (((@rev Z) (l1))) (l2)))) (PreH2 : (v = 0)),
  (sll w l1 )
  **  (sll v l2 )
|--
  (sll w ((@rev Z) (l)) )
) \/
(
forall (l: (@list Z)) (l1: (@list Z)) (l2: (@list Z)) (v: Z)  (PreH1 : (l = ((@app Z) (((@rev Z) (l1))) (l2)))) (PreH2 : (v = 0)),
  (sll v l2 )
|--
  “ (l1 = ((@rev Z) (l))) ”
  &&  emp
).

Definition reverse_alter_style3_return_wit_1_split_goal_1 :=
forall (l: (@list Z)) (l1: (@list Z)) (l2: (@list Z)) (v: Z)  (PreH1 : (l = ((@app Z) (((@rev Z) (l1))) (l2)))) (PreH2 : (v = 0)),
  (sll v l2 )
|--
  “ (l1 = ((@rev Z) (l))) ”
.

Definition reverse_alter_style3_return_wit_1_split_goal_spatial :=
forall (l: (@list Z)) (l1: (@list Z)) (l2: (@list Z)) (v: Z)  (PreH1 : (l = ((@app Z) (((@rev Z) (l1))) (l2)))) (PreH2 : (v = 0)),
  (sll v l2 )
|--
  TT && emp 
.

Definition reverse_alter_style3_partial_solve_wit_1 :=
forall (l: (@list Z)) (l1: (@list Z)) (l2: (@list Z)) (w: Z) (v: Z)  (PreH1 : (l = ((@app Z) (((@rev Z) (l1))) (l2)))) (PreH2 : (v <> 0)),
  (sll w l1 )
  **  (sll v l2 )
|--
  “ (v <> 0) ”
  &&  “ (l = ((@app Z) (((@rev Z) (l1))) (l2))) ”
  &&  “ (v <> 0) ”
  &&  (sll v l2 )
  **  (sll w l1 )
.

Definition reverse_alter_style3_which_implies_wit_1 :=
forall (l2: (@list Z)) (v: Z)  (PreH1 : (v <> 0)),
  (sll v l2 )
|--
  EX (l2_new: (@list Z))  (v_data: Z)  (v_next: Z) ,
  “ (l2 = ((@cons Z) (v_data) (l2_new))) ”
  &&  ((&((v)  # "list" ->ₛ "data")) # Int  |-> v_data)
  **  ((&((v)  # "list" ->ₛ "next")) # Ptr  |-> v_next)
  **  (sll v_next l2_new )
.

(*----- Function append -----*)

Definition append_safety_wit_1 :=
forall (l1: (@list Z)) (l2: (@list Z)) (x: Z) (y: Z) ,
  ((( &( "u" ) )) # Ptr  |->_)
  **  ((( &( "t" ) )) # Ptr  |->_)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  (sll x l1 )
  **  (sll y l2 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition append_safety_wit_2 :=
forall (l1: (@list Z)) (l2: (@list Z)) (x: Z) (l1n: (@list Z)) (x_data: Z) (l1a: (@list Z)) (l1b: (@list Z)) (t: Z) (t_data: Z) (t_next: Z) (u: Z) (x_2: Z) (y: Z)  (PreH1 : (((@app Z) (l1a) (((@cons Z) (t_data) (l1b)))) = l1)) (PreH2 : (t <> 0)) (PreH3 : (t_next = u)) (PreH4 : (l1 = ((@cons Z) (x_data) (l1n)))) (PreH5 : (x <> 0)),
  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((&((t)  # "list" ->ₛ "data")) # Int  |-> t_data)
  **  ((&((t)  # "list" ->ₛ "next")) # Ptr  |-> t_next)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "x" ) )) # Ptr  |-> x_2)
  **  (sllseg x_2 t l1a )
  **  (sll u l1b )
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  (sll y l2 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition append_entail_wit_1 :=
(
forall (l1: (@list Z)) (l2: (@list Z)) (x: Z) (y: Z) (l1n: (@list Z)) (x_data: Z) (x_next: Z)  (PreH1 : (l1 = ((@cons Z) (x_data) (l1n)))) (PreH2 : (x <> 0)),
  ((&((x)  # "list" ->ₛ "data")) # Int  |-> x_data)
  **  ((&((x)  # "list" ->ₛ "next")) # Ptr  |-> x_next)
  **  (sll x_next l1n )
  **  (sll y l2 )
|--
  EX (l1a: (@list Z))  (l1b: (@list Z))  (t_data: Z)  (t_next: Z) ,
  “ (((@app Z) (l1a) (((@cons Z) (t_data) (l1b)))) = l1) ”
  &&  “ (x <> 0) ”
  &&  “ (t_next = x_next) ”
  &&  “ (l1 = ((@cons Z) (x_data) (l1n))) ”
  &&  “ (x <> 0) ”
  &&  ((&((x)  # "list" ->ₛ "data")) # Int  |-> t_data)
  **  ((&((x)  # "list" ->ₛ "next")) # Ptr  |-> t_next)
  **  (sllseg x x l1a )
  **  (sll x_next l1b )
  **  (sll y l2 )
) \/
(
forall (l1: (@list Z)) (x: Z) (l1n: (@list Z)) (x_data: Z)  (PreH1 : (l1 = ((@cons Z) (x_data) (l1n)))) (PreH2 : (x <> 0)),
  TT && emp 
|--
  “ (((@app Z) ((@nil Z)) (l1)) = l1) ”
  &&  emp
).

Definition append_entail_wit_1_split_goal_1 :=
forall (l1: (@list Z)) (x: Z) (l1n: (@list Z)) (x_data: Z)  (PreH1 : (l1 = ((@cons Z) (x_data) (l1n)))) (PreH2 : (x <> 0)),
  (((@app Z) ((@nil Z)) (l1)) = l1)
.

Definition append_entail_wit_2 :=
(
forall (l1: (@list Z)) (l2: (@list Z)) (x: Z) (l1n: (@list Z)) (x_data: Z) (l1a: (@list Z)) (l1b: (@list Z)) (t: Z) (t_data: Z) (t_next: Z) (u: Z) (x_2: Z) (y: Z) (l1b_new: (@list Z)) (u_data: Z) (u_next: Z)  (PreH1 : (l1b = ((@cons Z) (u_data) (l1b_new)))) (PreH2 : (u <> 0)) (PreH3 : (((@app Z) (l1a) (((@cons Z) (t_data) (l1b)))) = l1)) (PreH4 : (t <> 0)) (PreH5 : (t_next = u)) (PreH6 : (l1 = ((@cons Z) (x_data) (l1n)))) (PreH7 : (x <> 0)),
  ((&((u)  # "list" ->ₛ "data")) # Int  |-> u_data)
  **  ((&((u)  # "list" ->ₛ "next")) # Ptr  |-> u_next)
  **  (sll u_next l1b_new )
  **  ((&((t)  # "list" ->ₛ "data")) # Int  |-> t_data)
  **  ((&((t)  # "list" ->ₛ "next")) # Ptr  |-> t_next)
  **  (sllseg x_2 t l1a )
  **  (sll y l2 )
|--
  EX (l1a_2: (@list Z))  (l1b_2: (@list Z))  (t_data_2: Z)  (t_next_2: Z) ,
  “ (((@app Z) (l1a_2) (((@cons Z) (t_data_2) (l1b_2)))) = l1) ”
  &&  “ (u <> 0) ”
  &&  “ (t_next_2 = u_next) ”
  &&  “ (l1 = ((@cons Z) (x_data) (l1n))) ”
  &&  “ (x <> 0) ”
  &&  ((&((u)  # "list" ->ₛ "data")) # Int  |-> t_data_2)
  **  ((&((u)  # "list" ->ₛ "next")) # Ptr  |-> t_next_2)
  **  (sllseg x_2 u l1a_2 )
  **  (sll u_next l1b_2 )
  **  (sll y l2 )
) \/
(
forall (l1: (@list Z)) (x: Z) (l1n: (@list Z)) (x_data: Z) (l1a: (@list Z)) (l1b: (@list Z)) (t: Z) (t_data: Z) (t_next: Z) (u: Z) (x_2: Z) (l1b_new: (@list Z)) (u_data: Z)  (PreH1 : (t_data <= INT_MAX)) (PreH2 : (t_data >= INT_MIN)) (PreH3 : (l1b = ((@cons Z) (u_data) (l1b_new)))) (PreH4 : (u <> 0)) (PreH5 : (((@app Z) (l1a) (((@cons Z) (t_data) (l1b)))) = l1)) (PreH6 : (t <> 0)) (PreH7 : (t_next = u)) (PreH8 : (l1 = ((@cons Z) (x_data) (l1n)))) (PreH9 : (x <> 0)),
  ((&((t)  # "list" ->ₛ "data")) # Int  |-> t_data)
  **  ((&((t)  # "list" ->ₛ "next")) # Ptr  |-> t_next)
  **  (sllseg x_2 t l1a )
|--
  EX (l1a_2: (@list Z)) ,
  “ (((@app Z) (l1a_2) (((@cons Z) (u_data) (l1b_new)))) = l1) ”
  &&  “ (u <> 0) ”
  &&  “ (l1 = ((@cons Z) (x_data) (l1n))) ”
  &&  “ (x <> 0) ”
  &&  (sllseg x_2 u l1a_2 )
).

Definition append_return_wit_1 :=
(
forall (l1: (@list Z)) (l2: (@list Z)) (x: Z) (l1n: (@list Z)) (x_data: Z) (l1a: (@list Z)) (l1b: (@list Z)) (t: Z) (t_data: Z) (t_next: Z) (u: Z) (x_2: Z) (y: Z)  (PreH1 : (u = 0)) (PreH2 : (((@app Z) (l1a) (((@cons Z) (t_data) (l1b)))) = l1)) (PreH3 : (t <> 0)) (PreH4 : (t_next = u)) (PreH5 : (l1 = ((@cons Z) (x_data) (l1n)))) (PreH6 : (x <> 0)),
  ((&((t)  # "list" ->ₛ "data")) # Int  |-> t_data)
  **  ((&((t)  # "list" ->ₛ "next")) # Ptr  |-> y)
  **  (sllseg x_2 t l1a )
  **  (sll u l1b )
  **  (sll y l2 )
|--
  (sll x_2 ((@app Z) (l1) (l2)) )
) \/
(
forall (l1: (@list Z)) (l2: (@list Z)) (x: Z) (l1n: (@list Z)) (x_data: Z) (l1a: (@list Z)) (l1b: (@list Z)) (t: Z) (t_data: Z) (t_next: Z) (u: Z) (x_2: Z) (y: Z)  (PreH1 : (t_data <= INT_MAX)) (PreH2 : (t_data >= INT_MIN)) (PreH3 : (u = 0)) (PreH4 : (((@app Z) (l1a) (((@cons Z) (t_data) (l1b)))) = l1)) (PreH5 : (t <> 0)) (PreH6 : (t_next = u)) (PreH7 : (l1 = ((@cons Z) (x_data) (l1n)))) (PreH8 : (x <> 0)),
  ((&((t)  # "list" ->ₛ "data")) # Int  |-> t_data)
  **  ((&((t)  # "list" ->ₛ "next")) # Ptr  |-> y)
  **  (sllseg x_2 t l1a )
  **  (sll u l1b )
  **  (sll y l2 )
|--
  (sll x_2 ((@app Z) (l1) (l2)) )
).

Definition append_return_wit_1_split_goal_spatial :=
forall (l1: (@list Z)) (l2: (@list Z)) (x: Z) (l1n: (@list Z)) (x_data: Z) (l1a: (@list Z)) (l1b: (@list Z)) (t: Z) (t_data: Z) (t_next: Z) (u: Z) (x_2: Z) (y: Z)  (PreH1 : (t_data <= INT_MAX)) (PreH2 : (t_data >= INT_MIN)) (PreH3 : (u = 0)) (PreH4 : (((@app Z) (l1a) (((@cons Z) (t_data) (l1b)))) = l1)) (PreH5 : (t <> 0)) (PreH6 : (t_next = u)) (PreH7 : (l1 = ((@cons Z) (x_data) (l1n)))) (PreH8 : (x <> 0)),
  ((&((t)  # "list" ->ₛ "data")) # Int  |-> t_data)
  **  ((&((t)  # "list" ->ₛ "next")) # Ptr  |-> y)
  **  (sllseg x_2 t l1a )
  **  (sll u l1b )
  **  (sll y l2 )
|--
  (sll x_2 ((@app Z) (l1) (l2)) )
.

Definition append_return_wit_2 :=
(
forall (l1: (@list Z)) (l2: (@list Z)) (x: Z) (y: Z)  (PreH1 : (x = 0)),
  (sll x l1 )
  **  (sll y l2 )
|--
  (sll y ((@app Z) (l1) (l2)) )
) \/
(
forall (l1: (@list Z)) (l2: (@list Z)) (x: Z)  (PreH1 : (x = 0)),
  (sll x l1 )
|--
  “ (l2 = ((@app Z) (l1) (l2))) ”
  &&  emp
).

Definition append_return_wit_2_split_goal_1 :=
forall (l1: (@list Z)) (l2: (@list Z)) (x: Z)  (PreH1 : (x = 0)),
  (sll x l1 )
|--
  “ (l2 = ((@app Z) (l1) (l2))) ”
.

Definition append_return_wit_2_split_goal_spatial :=
forall (l1: (@list Z)) (x: Z)  (PreH1 : (x = 0)),
  (sll x l1 )
|--
  TT && emp 
.

Definition append_partial_solve_wit_1 :=
forall (l1: (@list Z)) (l2: (@list Z)) (x: Z) (y: Z)  (PreH1 : (x <> 0)),
  (sll x l1 )
  **  (sll y l2 )
|--
  “ (x <> 0) ”
  &&  “ (x <> 0) ”
  &&  (sll x l1 )
  **  (sll y l2 )
.

Definition append_partial_solve_wit_2 :=
forall (l1: (@list Z)) (l2: (@list Z)) (x: Z) (l1n: (@list Z)) (x_data: Z) (l1a: (@list Z)) (l1b: (@list Z)) (t: Z) (t_data: Z) (t_next: Z) (u: Z) (x_2: Z) (y: Z)  (PreH1 : (u <> 0)) (PreH2 : (((@app Z) (l1a) (((@cons Z) (t_data) (l1b)))) = l1)) (PreH3 : (t <> 0)) (PreH4 : (t_next = u)) (PreH5 : (l1 = ((@cons Z) (x_data) (l1n)))) (PreH6 : (x <> 0)),
  ((&((t)  # "list" ->ₛ "data")) # Int  |-> t_data)
  **  ((&((t)  # "list" ->ₛ "next")) # Ptr  |-> t_next)
  **  (sllseg x_2 t l1a )
  **  (sll u l1b )
  **  (sll y l2 )
|--
  “ (u <> 0) ”
  &&  “ (u <> 0) ”
  &&  “ (((@app Z) (l1a) (((@cons Z) (t_data) (l1b)))) = l1) ”
  &&  “ (t <> 0) ”
  &&  “ (t_next = u) ”
  &&  “ (l1 = ((@cons Z) (x_data) (l1n))) ”
  &&  “ (x <> 0) ”
  &&  (sll u l1b )
  **  ((&((t)  # "list" ->ₛ "data")) # Int  |-> t_data)
  **  ((&((t)  # "list" ->ₛ "next")) # Ptr  |-> t_next)
  **  (sllseg x_2 t l1a )
  **  (sll y l2 )
.

Definition append_which_implies_wit_1 :=
forall (l1: (@list Z)) (x: Z)  (PreH1 : (x <> 0)),
  (sll x l1 )
|--
  EX (l1n: (@list Z))  (x_data: Z)  (x_next: Z) ,
  “ (l1 = ((@cons Z) (x_data) (l1n))) ”
  &&  ((&((x)  # "list" ->ₛ "data")) # Int  |-> x_data)
  **  ((&((x)  # "list" ->ₛ "next")) # Ptr  |-> x_next)
  **  (sll x_next l1n )
.

Definition append_which_implies_wit_2 :=
forall (l1b: (@list Z)) (u: Z)  (PreH1 : (u <> 0)),
  (sll u l1b )
|--
  EX (l1b_new: (@list Z))  (u_data: Z)  (u_next: Z) ,
  “ (l1b = ((@cons Z) (u_data) (l1b_new))) ”
  &&  ((&((u)  # "list" ->ₛ "data")) # Int  |-> u_data)
  **  ((&((u)  # "list" ->ₛ "next")) # Ptr  |-> u_next)
  **  (sll u_next l1b_new )
.

(*----- Function append_long -----*)

Definition append_long_safety_wit_1 :=
forall (l1: (@list Z)) (l2: (@list Z)) (x: Z) (y: Z) ,
  ((( &( "u" ) )) # Ptr  |->_)
  **  ((( &( "t" ) )) # Ptr  |->_)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  (sll x l1 )
  **  (sll y l2 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition append_long_safety_wit_2 :=
forall (l1: (@list Z)) (l2: (@list Z)) (x: Z) (y: Z) (a: Z) (l1b: (@list Z)) (xn: Z)  (PreH1 : (l1 = ((@cons Z) (a) (l1b)))) (PreH2 : (x <> 0)),
  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((&((x)  # "list" ->ₛ "data")) # Int  |-> a)
  **  ((&((x)  # "list" ->ₛ "next")) # Ptr  |-> xn)
  **  (sll xn l1b )
  **  ((( &( "u" ) )) # Ptr  |-> xn)
  **  ((( &( "t" ) )) # Ptr  |->_)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  (sll y l2 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition append_long_safety_wit_3 :=
forall (l1: (@list Z)) (l2: (@list Z)) (x: Z) (a: Z) (l1b: (@list Z)) (xn: Z) (l1a: (@list Z)) (b: Z) (l1c: (@list Z)) (t: Z) (t_next: Z) (u: Z) (x_2: Z) (y: Z)  (PreH1 : (((@app Z) (l1a) (((@cons Z) (b) (l1c)))) = l1)) (PreH2 : (t_next = u)) (PreH3 : (t <> 0)) (PreH4 : (xn <> 0)) (PreH5 : (l1 = ((@cons Z) (a) (l1b)))) (PreH6 : (x <> 0)),
  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((&((t)  # "list" ->ₛ "data")) # Int  |-> b)
  **  ((&((t)  # "list" ->ₛ "next")) # Ptr  |-> t_next)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "x" ) )) # Ptr  |-> x_2)
  **  (sllseg x_2 t l1a )
  **  (sll u l1c )
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  (sll y l2 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition append_long_entail_wit_1 :=
(
forall (l1: (@list Z)) (l2: (@list Z)) (x: Z) (y: Z) (a: Z) (l1b: (@list Z)) (xn: Z)  (PreH1 : (xn <> 0)) (PreH2 : (l1 = ((@cons Z) (a) (l1b)))) (PreH3 : (x <> 0)),
  ((&((x)  # "list" ->ₛ "data")) # Int  |-> a)
  **  ((&((x)  # "list" ->ₛ "next")) # Ptr  |-> xn)
  **  (sll xn l1b )
  **  (sll y l2 )
|--
  EX (l1a: (@list Z))  (b: Z)  (l1c: (@list Z))  (t_next: Z) ,
  “ (((@app Z) (l1a) (((@cons Z) (b) (l1c)))) = l1) ”
  &&  “ (t_next = xn) ”
  &&  “ (x <> 0) ”
  &&  “ (xn <> 0) ”
  &&  “ (l1 = ((@cons Z) (a) (l1b))) ”
  &&  “ (x <> 0) ”
  &&  ((&((x)  # "list" ->ₛ "data")) # Int  |-> b)
  **  ((&((x)  # "list" ->ₛ "next")) # Ptr  |-> t_next)
  **  (sllseg x x l1a )
  **  (sll xn l1c )
  **  (sll y l2 )
) \/
(
forall (l1: (@list Z)) (x: Z) (a: Z) (l1b: (@list Z)) (xn: Z)  (PreH1 : (xn <> 0)) (PreH2 : (l1 = ((@cons Z) (a) (l1b)))) (PreH3 : (x <> 0)),
  TT && emp 
|--
  “ (((@app Z) ((@nil Z)) (l1)) = l1) ”
  &&  emp
).

Definition append_long_entail_wit_1_split_goal_1 :=
forall (l1: (@list Z)) (x: Z) (a: Z) (l1b: (@list Z)) (xn: Z)  (PreH1 : (xn <> 0)) (PreH2 : (l1 = ((@cons Z) (a) (l1b)))) (PreH3 : (x <> 0)),
  (((@app Z) ((@nil Z)) (l1)) = l1)
.

Definition append_long_entail_wit_2 :=
(
forall (l1: (@list Z)) (l2: (@list Z)) (x: Z) (a: Z) (l1b: (@list Z)) (xn: Z) (l1a: (@list Z)) (b: Z) (l1c: (@list Z)) (t: Z) (t_next: Z) (u: Z) (x_2: Z) (y: Z) (c: Z) (l1d: (@list Z)) (un: Z)  (PreH1 : (l1c = ((@cons Z) (c) (l1d)))) (PreH2 : (u <> 0)) (PreH3 : (((@app Z) (l1a) (((@cons Z) (b) (l1c)))) = l1)) (PreH4 : (t_next = u)) (PreH5 : (t <> 0)) (PreH6 : (xn <> 0)) (PreH7 : (l1 = ((@cons Z) (a) (l1b)))) (PreH8 : (x <> 0)),
  ((&((u)  # "list" ->ₛ "data")) # Int  |-> c)
  **  ((&((u)  # "list" ->ₛ "next")) # Ptr  |-> un)
  **  (sll un l1d )
  **  ((&((t)  # "list" ->ₛ "data")) # Int  |-> b)
  **  ((&((t)  # "list" ->ₛ "next")) # Ptr  |-> t_next)
  **  (sllseg x_2 t l1a )
  **  (sll y l2 )
|--
  EX (l1a_2: (@list Z))  (b_2: Z)  (l1c_2: (@list Z))  (t_next_2: Z) ,
  “ (((@app Z) (l1a_2) (((@cons Z) (b_2) (l1c_2)))) = l1) ”
  &&  “ (t_next_2 = un) ”
  &&  “ (u <> 0) ”
  &&  “ (xn <> 0) ”
  &&  “ (l1 = ((@cons Z) (a) (l1b))) ”
  &&  “ (x <> 0) ”
  &&  ((&((u)  # "list" ->ₛ "data")) # Int  |-> b_2)
  **  ((&((u)  # "list" ->ₛ "next")) # Ptr  |-> t_next_2)
  **  (sllseg x_2 u l1a_2 )
  **  (sll un l1c_2 )
  **  (sll y l2 )
) \/
(
forall (l1: (@list Z)) (x: Z) (a: Z) (l1b: (@list Z)) (xn: Z) (l1a: (@list Z)) (b: Z) (l1c: (@list Z)) (t: Z) (t_next: Z) (u: Z) (x_2: Z) (c: Z) (l1d: (@list Z))  (PreH1 : (b <= INT_MAX)) (PreH2 : (b >= INT_MIN)) (PreH3 : (l1c = ((@cons Z) (c) (l1d)))) (PreH4 : (u <> 0)) (PreH5 : (((@app Z) (l1a) (((@cons Z) (b) (l1c)))) = l1)) (PreH6 : (t_next = u)) (PreH7 : (t <> 0)) (PreH8 : (xn <> 0)) (PreH9 : (l1 = ((@cons Z) (a) (l1b)))) (PreH10 : (x <> 0)),
  ((&((t)  # "list" ->ₛ "data")) # Int  |-> b)
  **  ((&((t)  # "list" ->ₛ "next")) # Ptr  |-> t_next)
  **  (sllseg x_2 t l1a )
|--
  EX (l1a_2: (@list Z)) ,
  “ (((@app Z) (l1a_2) (((@cons Z) (c) (l1d)))) = l1) ”
  &&  “ (u <> 0) ”
  &&  “ (xn <> 0) ”
  &&  “ (l1 = ((@cons Z) (a) (l1b))) ”
  &&  “ (x <> 0) ”
  &&  (sllseg x_2 u l1a_2 )
).

Definition append_long_return_wit_1 :=
(
forall (l1: (@list Z)) (l2: (@list Z)) (x: Z) (a: Z) (l1b: (@list Z)) (xn: Z) (l1a: (@list Z)) (b: Z) (l1c: (@list Z)) (t: Z) (t_next: Z) (u: Z) (x_2: Z) (y: Z)  (PreH1 : (u = 0)) (PreH2 : (((@app Z) (l1a) (((@cons Z) (b) (l1c)))) = l1)) (PreH3 : (t_next = u)) (PreH4 : (t <> 0)) (PreH5 : (xn <> 0)) (PreH6 : (l1 = ((@cons Z) (a) (l1b)))) (PreH7 : (x <> 0)),
  ((&((t)  # "list" ->ₛ "data")) # Int  |-> b)
  **  ((&((t)  # "list" ->ₛ "next")) # Ptr  |-> y)
  **  (sllseg x_2 t l1a )
  **  (sll u l1c )
  **  (sll y l2 )
|--
  (sll x_2 ((@app Z) (l1) (l2)) )
) \/
(
forall (l1: (@list Z)) (l2: (@list Z)) (x: Z) (a: Z) (l1b: (@list Z)) (xn: Z) (l1a: (@list Z)) (b: Z) (l1c: (@list Z)) (t: Z) (t_next: Z) (u: Z) (x_2: Z) (y: Z)  (PreH1 : (b <= INT_MAX)) (PreH2 : (b >= INT_MIN)) (PreH3 : (u = 0)) (PreH4 : (((@app Z) (l1a) (((@cons Z) (b) (l1c)))) = l1)) (PreH5 : (t_next = u)) (PreH6 : (t <> 0)) (PreH7 : (xn <> 0)) (PreH8 : (l1 = ((@cons Z) (a) (l1b)))) (PreH9 : (x <> 0)),
  ((&((t)  # "list" ->ₛ "data")) # Int  |-> b)
  **  ((&((t)  # "list" ->ₛ "next")) # Ptr  |-> y)
  **  (sllseg x_2 t l1a )
  **  (sll u l1c )
  **  (sll y l2 )
|--
  (sll x_2 ((@app Z) (l1) (l2)) )
).

Definition append_long_return_wit_1_split_goal_spatial :=
forall (l1: (@list Z)) (l2: (@list Z)) (x: Z) (a: Z) (l1b: (@list Z)) (xn: Z) (l1a: (@list Z)) (b: Z) (l1c: (@list Z)) (t: Z) (t_next: Z) (u: Z) (x_2: Z) (y: Z)  (PreH1 : (b <= INT_MAX)) (PreH2 : (b >= INT_MIN)) (PreH3 : (u = 0)) (PreH4 : (((@app Z) (l1a) (((@cons Z) (b) (l1c)))) = l1)) (PreH5 : (t_next = u)) (PreH6 : (t <> 0)) (PreH7 : (xn <> 0)) (PreH8 : (l1 = ((@cons Z) (a) (l1b)))) (PreH9 : (x <> 0)),
  ((&((t)  # "list" ->ₛ "data")) # Int  |-> b)
  **  ((&((t)  # "list" ->ₛ "next")) # Ptr  |-> y)
  **  (sllseg x_2 t l1a )
  **  (sll u l1c )
  **  (sll y l2 )
|--
  (sll x_2 ((@app Z) (l1) (l2)) )
.

Definition append_long_return_wit_2 :=
(
forall (l1: (@list Z)) (l2: (@list Z)) (x: Z) (y: Z) (a: Z) (l1b: (@list Z)) (xn: Z)  (PreH1 : (xn = 0)) (PreH2 : (l1 = ((@cons Z) (a) (l1b)))) (PreH3 : (x <> 0)),
  ((&((x)  # "list" ->ₛ "data")) # Int  |-> a)
  **  ((&((x)  # "list" ->ₛ "next")) # Ptr  |-> y)
  **  (sll xn l1b )
  **  (sll y l2 )
|--
  (sll x ((@app Z) (l1) (l2)) )
) \/
(
forall (l1: (@list Z)) (l2: (@list Z)) (x: Z) (a: Z) (l1b: (@list Z)) (xn: Z)  (PreH1 : (xn = 0)) (PreH2 : (l1 = ((@cons Z) (a) (l1b)))) (PreH3 : (x <> 0)),
  (sll xn l1b )
|--
  “ (((@app Z) (l1) (l2)) = ((@cons Z) (a) (l2))) ”
  &&  emp
).

Definition append_long_return_wit_2_split_goal_1 :=
forall (l1: (@list Z)) (l2: (@list Z)) (x: Z) (a: Z) (l1b: (@list Z)) (xn: Z)  (PreH1 : (xn = 0)) (PreH2 : (l1 = ((@cons Z) (a) (l1b)))) (PreH3 : (x <> 0)),
  (sll xn l1b )
|--
  “ (((@app Z) (l1) (l2)) = ((@cons Z) (a) (l2))) ”
.

Definition append_long_return_wit_2_split_goal_spatial :=
forall (l1: (@list Z)) (x: Z) (a: Z) (l1b: (@list Z)) (xn: Z)  (PreH1 : (xn = 0)) (PreH2 : (l1 = ((@cons Z) (a) (l1b)))) (PreH3 : (x <> 0)),
  (sll xn l1b )
|--
  TT && emp 
.

Definition append_long_return_wit_3 :=
(
forall (l1: (@list Z)) (l2: (@list Z)) (x: Z) (y: Z)  (PreH1 : (x = 0)),
  (sll x l1 )
  **  (sll y l2 )
|--
  (sll y ((@app Z) (l1) (l2)) )
) \/
(
forall (l1: (@list Z)) (l2: (@list Z)) (x: Z)  (PreH1 : (x = 0)),
  (sll x l1 )
|--
  “ (l2 = ((@app Z) (l1) (l2))) ”
  &&  emp
).

Definition append_long_return_wit_3_split_goal_1 :=
forall (l1: (@list Z)) (l2: (@list Z)) (x: Z)  (PreH1 : (x = 0)),
  (sll x l1 )
|--
  “ (l2 = ((@app Z) (l1) (l2))) ”
.

Definition append_long_return_wit_3_split_goal_spatial :=
forall (l1: (@list Z)) (x: Z)  (PreH1 : (x = 0)),
  (sll x l1 )
|--
  TT && emp 
.

Definition append_long_partial_solve_wit_1 :=
forall (l1: (@list Z)) (l2: (@list Z)) (x: Z) (y: Z)  (PreH1 : (x <> 0)),
  (sll x l1 )
  **  (sll y l2 )
|--
  “ (x <> 0) ”
  &&  “ (x <> 0) ”
  &&  (sll x l1 )
  **  (sll y l2 )
.

Definition append_long_partial_solve_wit_2 :=
forall (l1: (@list Z)) (l2: (@list Z)) (x: Z) (a: Z) (l1b: (@list Z)) (xn: Z) (l1a: (@list Z)) (b: Z) (l1c: (@list Z)) (t: Z) (t_next: Z) (u: Z) (x_2: Z) (y: Z)  (PreH1 : (u <> 0)) (PreH2 : (((@app Z) (l1a) (((@cons Z) (b) (l1c)))) = l1)) (PreH3 : (t_next = u)) (PreH4 : (t <> 0)) (PreH5 : (xn <> 0)) (PreH6 : (l1 = ((@cons Z) (a) (l1b)))) (PreH7 : (x <> 0)),
  ((&((t)  # "list" ->ₛ "data")) # Int  |-> b)
  **  ((&((t)  # "list" ->ₛ "next")) # Ptr  |-> t_next)
  **  (sllseg x_2 t l1a )
  **  (sll u l1c )
  **  (sll y l2 )
|--
  “ (u <> 0) ”
  &&  “ (u <> 0) ”
  &&  “ (((@app Z) (l1a) (((@cons Z) (b) (l1c)))) = l1) ”
  &&  “ (t_next = u) ”
  &&  “ (t <> 0) ”
  &&  “ (xn <> 0) ”
  &&  “ (l1 = ((@cons Z) (a) (l1b))) ”
  &&  “ (x <> 0) ”
  &&  (sll u l1c )
  **  ((&((t)  # "list" ->ₛ "data")) # Int  |-> b)
  **  ((&((t)  # "list" ->ₛ "next")) # Ptr  |-> t_next)
  **  (sllseg x_2 t l1a )
  **  (sll y l2 )
.

Definition append_long_which_implies_wit_1 :=
forall (l1: (@list Z)) (x: Z)  (PreH1 : (x <> 0)),
  (sll x l1 )
|--
  EX (a: Z)  (l1b: (@list Z))  (xn: Z) ,
  “ (l1 = ((@cons Z) (a) (l1b))) ”
  &&  ((&((x)  # "list" ->ₛ "data")) # Int  |-> a)
  **  ((&((x)  # "list" ->ₛ "next")) # Ptr  |-> xn)
  **  (sll xn l1b )
.

Definition append_long_which_implies_wit_2 :=
forall (l1cd: (@list Z)) (u: Z)  (PreH1 : (u <> 0)),
  (sll u l1cd )
|--
  EX (c: Z)  (l1d: (@list Z))  (un: Z) ,
  “ (l1cd = ((@cons Z) (c) (l1d))) ”
  &&  ((&((u)  # "list" ->ₛ "data")) # Int  |-> c)
  **  ((&((u)  # "list" ->ₛ "next")) # Ptr  |-> un)
  **  (sll un l1d )
.

(*----- Function append_2p -----*)

Definition append_2p_entail_wit_1 :=
(
forall (l1: (@list Z)) (l2: (@list Z)) (x: Z) (y: Z) ,
  (sll x l1 )
  **  (sll y l2 )
|--
  EX (l1a: (@list Z))  (l1b: (@list Z)) ,
  “ (((@app Z) (l1a) (l1b)) = l1) ”
  &&  (sllbseg ( &( "x" ) ) ( &( "x" ) ) l1a )
  **  (sll x l1b )
  **  (sll y l2 )
) \/
(
forall (l1: (@list Z)) ,
  TT && emp 
|--
  EX (l1a: (@list Z)) ,
  “ (((@app Z) (l1a) (l1)) = l1) ”
  &&  (sllbseg ( &( "x" ) ) ( &( "x" ) ) l1a )
).

Definition append_2p_entail_wit_2 :=
(
forall (l1: (@list Z)) (l2: (@list Z)) (l1a: (@list Z)) (l1b: (@list Z)) (pt: Z) (pt_v: Z) (y: Z)  (PreH1 : (((@app Z) (l1a) (l1b)) = l1)) (PreH2 : (pt_v <> 0)),
  (sllbseg ( &( "x" ) ) pt l1a )
  **  ((pt) # Ptr  |-> pt_v)
  **  (sll pt_v l1b )
  **  (sll y l2 )
|--
  EX (l1a_2: (@list Z))  (l1b_2: (@list Z))  (pt_v_2: Z) ,
  “ (((@app Z) (l1a_2) (l1b_2)) = l1) ”
  &&  (sllbseg ( &( "x" ) ) &((pt_v)  # "list" ->ₛ "next") l1a_2 )
  **  ((&((pt_v)  # "list" ->ₛ "next")) # Ptr  |-> pt_v_2)
  **  (sll pt_v_2 l1b_2 )
  **  (sll y l2 )
) \/
(
forall (l1: (@list Z)) (l1a: (@list Z)) (l1b: (@list Z)) (pt: Z) (pt_v: Z) (x: Z) (l0: (@list Z))  (PreH1 : (x <= INT_MAX)) (PreH2 : (x >= INT_MIN)) (PreH3 : (l1b = ((@cons Z) (x) (l0)))) (PreH4 : (((@app Z) (l1a) (l1b)) = l1)) (PreH5 : (pt_v <> 0)),
  ((&((pt_v)  # "list" ->ₛ "data")) # Int  |-> x)
  **  (sllbseg ( &( "x" ) ) pt l1a )
  **  ((pt) # Ptr  |-> pt_v)
|--
  EX (l1a_2: (@list Z)) ,
  “ (((@app Z) (l1a_2) (l0)) = l1) ”
  &&  (sllbseg ( &( "x" ) ) &((pt_v)  # "list" ->ₛ "next") l1a_2 )
).

Definition append_2p_return_wit_1 :=
(
forall (l1: (@list Z)) (l2: (@list Z)) (l1a: (@list Z)) (l1b: (@list Z)) (pt_v: Z) (y: Z) (pres_v: Z)  (PreH1 : (((@app Z) (l1a) (l1b)) = l1)) (PreH2 : (pt_v = 0)),
  (sllseg pres_v y l1a )
  **  (sll pt_v l1b )
  **  (sll y l2 )
|--
  (sll pres_v ((@app Z) (l1) (l2)) )
) \/
(
forall (l1: (@list Z)) (l2: (@list Z)) (l1a: (@list Z)) (l1b: (@list Z)) (pt_v: Z) (y: Z) (pres_v: Z)  (PreH1 : (((@app Z) (l1a) (l1b)) = l1)) (PreH2 : (pt_v = 0)),
  (sllseg pres_v y l1a )
  **  (sll pt_v l1b )
  **  (sll y l2 )
|--
  (sll pres_v ((@app Z) (l1) (l2)) )
).

Definition append_2p_return_wit_1_split_goal_spatial :=
forall (l1: (@list Z)) (l2: (@list Z)) (l1a: (@list Z)) (l1b: (@list Z)) (pt_v: Z) (y: Z) (pres_v: Z)  (PreH1 : (((@app Z) (l1a) (l1b)) = l1)) (PreH2 : (pt_v = 0)),
  (sllseg pres_v y l1a )
  **  (sll pt_v l1b )
  **  (sll y l2 )
|--
  (sll pres_v ((@app Z) (l1) (l2)) )
.

Definition append_2p_partial_solve_wit_1 :=
forall (l1: (@list Z)) (l2: (@list Z)) (l1a: (@list Z)) (l1b: (@list Z)) (pt: Z) (pt_v: Z) (y: Z)  (PreH1 : (((@app Z) (l1a) (l1b)) = l1)) (PreH2 : (pt_v = 0)),
  (sllbseg ( &( "x" ) ) pt l1a )
  **  ((pt) # Ptr  |-> y)
  **  (sll pt_v l1b )
  **  (sll y l2 )
|--
  “ (y = y) ”
  &&  “ (((@app Z) (l1a) (l1b)) = l1) ”
  &&  “ (pt_v = 0) ”
  &&  ((pt) # Ptr  |-> y)
  **  (sllbseg ( &( "x" ) ) pt l1a )
  **  (sll pt_v l1b )
  **  (sll y l2 )
.

Definition append_2p_which_implies_wit_1 :=
(
forall (l1a: (@list Z)) (pt: Z) (y: Z) (pres: Z) (pt_v: Z)  (PreH1 : (pt_v = y)),
  ((pt) # Ptr  |-> pt_v)
  **  (sllbseg pres pt l1a )
|--
  EX (pres_v: Z) ,
  ((pres) # Ptr  |-> pres_v)
  **  (sllseg pres_v y l1a )
) \/
(
forall (l1a: (@list Z)) (pt: Z) (y: Z) (pres: Z) (pt_v: Z)  (PreH1 : (pt_v = y)),
  ((pt) # Ptr  |-> pt_v)
  **  (sllbseg pres pt l1a )
|--
  EX (pres_v: Z) ,
  ((pres) # Ptr  |-> pres_v)
  **  (sllseg pres_v y l1a )
).

Module Type VC_Correct.

Include sll_Strategy_Correct.

Axiom proof_of_length_safety_wit_1 : length_safety_wit_1.
Axiom proof_of_length_safety_wit_2 : length_safety_wit_2.
Axiom proof_of_length_safety_wit_3 : length_safety_wit_3.
Axiom proof_of_length_entail_wit_1 : length_entail_wit_1.
Axiom proof_of_length_entail_wit_2 : length_entail_wit_2.
Axiom proof_of_length_return_wit_1 : length_return_wit_1.
Axiom proof_of_length_partial_solve_wit_1 : length_partial_solve_wit_1.
Axiom proof_of_length_which_implies_wit_1 : length_which_implies_wit_1.
Axiom proof_of_reverse_safety_wit_1 : reverse_safety_wit_1.
Axiom proof_of_reverse_entail_wit_1 : reverse_entail_wit_1.
Axiom proof_of_reverse_entail_wit_2 : reverse_entail_wit_2.
Axiom proof_of_reverse_return_wit_1 : reverse_return_wit_1.
Axiom proof_of_reverse_partial_solve_wit_1 : reverse_partial_solve_wit_1.
Axiom proof_of_reverse_which_implies_wit_1 : reverse_which_implies_wit_1.
Axiom proof_of_reverse_alter_style1_safety_wit_1 : reverse_alter_style1_safety_wit_1.
Axiom proof_of_reverse_alter_style1_entail_wit_1 : reverse_alter_style1_entail_wit_1.
Axiom proof_of_reverse_alter_style1_entail_wit_2 : reverse_alter_style1_entail_wit_2.
Axiom proof_of_reverse_alter_style1_return_wit_1 : reverse_alter_style1_return_wit_1.
Axiom proof_of_reverse_alter_style1_partial_solve_wit_1 : reverse_alter_style1_partial_solve_wit_1.
Axiom proof_of_reverse_alter_style1_which_implies_wit_1 : reverse_alter_style1_which_implies_wit_1.
Axiom proof_of_reverse_alter_style2_safety_wit_1 : reverse_alter_style2_safety_wit_1.
Axiom proof_of_reverse_alter_style2_entail_wit_1 : reverse_alter_style2_entail_wit_1.
Axiom proof_of_reverse_alter_style2_entail_wit_2 : reverse_alter_style2_entail_wit_2.
Axiom proof_of_reverse_alter_style2_return_wit_1 : reverse_alter_style2_return_wit_1.
Axiom proof_of_reverse_alter_style2_partial_solve_wit_1 : reverse_alter_style2_partial_solve_wit_1.
Axiom proof_of_reverse_alter_style2_which_implies_wit_1 : reverse_alter_style2_which_implies_wit_1.
Axiom proof_of_reverse_alter_style3_safety_wit_1 : reverse_alter_style3_safety_wit_1.
Axiom proof_of_reverse_alter_style3_entail_wit_1 : reverse_alter_style3_entail_wit_1.
Axiom proof_of_reverse_alter_style3_entail_wit_2 : reverse_alter_style3_entail_wit_2.
Axiom proof_of_reverse_alter_style3_entail_wit_3 : reverse_alter_style3_entail_wit_3.
Axiom proof_of_reverse_alter_style3_entail_wit_4 : reverse_alter_style3_entail_wit_4.
Axiom proof_of_reverse_alter_style3_return_wit_1 : reverse_alter_style3_return_wit_1.
Axiom proof_of_reverse_alter_style3_partial_solve_wit_1 : reverse_alter_style3_partial_solve_wit_1.
Axiom proof_of_reverse_alter_style3_which_implies_wit_1 : reverse_alter_style3_which_implies_wit_1.
Axiom proof_of_append_safety_wit_1 : append_safety_wit_1.
Axiom proof_of_append_safety_wit_2 : append_safety_wit_2.
Axiom proof_of_append_entail_wit_1 : append_entail_wit_1.
Axiom proof_of_append_entail_wit_2 : append_entail_wit_2.
Axiom proof_of_append_return_wit_1 : append_return_wit_1.
Axiom proof_of_append_return_wit_2 : append_return_wit_2.
Axiom proof_of_append_partial_solve_wit_1 : append_partial_solve_wit_1.
Axiom proof_of_append_partial_solve_wit_2 : append_partial_solve_wit_2.
Axiom proof_of_append_which_implies_wit_1 : append_which_implies_wit_1.
Axiom proof_of_append_which_implies_wit_2 : append_which_implies_wit_2.
Axiom proof_of_append_long_safety_wit_1 : append_long_safety_wit_1.
Axiom proof_of_append_long_safety_wit_2 : append_long_safety_wit_2.
Axiom proof_of_append_long_safety_wit_3 : append_long_safety_wit_3.
Axiom proof_of_append_long_entail_wit_1 : append_long_entail_wit_1.
Axiom proof_of_append_long_entail_wit_2 : append_long_entail_wit_2.
Axiom proof_of_append_long_return_wit_1 : append_long_return_wit_1.
Axiom proof_of_append_long_return_wit_2 : append_long_return_wit_2.
Axiom proof_of_append_long_return_wit_3 : append_long_return_wit_3.
Axiom proof_of_append_long_partial_solve_wit_1 : append_long_partial_solve_wit_1.
Axiom proof_of_append_long_partial_solve_wit_2 : append_long_partial_solve_wit_2.
Axiom proof_of_append_long_which_implies_wit_1 : append_long_which_implies_wit_1.
Axiom proof_of_append_long_which_implies_wit_2 : append_long_which_implies_wit_2.
Axiom proof_of_append_2p_entail_wit_1 : append_2p_entail_wit_1.
Axiom proof_of_append_2p_entail_wit_2 : append_2p_entail_wit_2.
Axiom proof_of_append_2p_return_wit_1 : append_2p_return_wit_1.
Axiom proof_of_append_2p_partial_solve_wit_1 : append_2p_partial_solve_wit_1.
Axiom proof_of_append_2p_which_implies_wit_1 : append_2p_which_implies_wit_1.

End VC_Correct.
