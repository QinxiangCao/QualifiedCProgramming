From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_LLM.sll_lib.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import sll_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import sll_strategy_proof.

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
forall (l: (@list Z)) (p: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (pnext: Z) (pdata: Z) (n: Z) (p_2: Z)  (PreH1 : (l = ((@app Z) (l1) (l2)))) (PreH2 : (n = ((@Zlength Z) (l1)))) (PreH3 : (p_2 <> 0)) (PreH4 : (l2 = ((@cons Z) (pdata) (l3)))) (PreH5 : (((@Zlength Z) (l)) <= INT_MAX)),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Ptr  |-> p_2)
  **  ((&((p_2)  # "list" ->ₛ "data")) # Int  |-> pdata)
  **  ((&((p_2)  # "list" ->ₛ "next")) # Ptr  |-> pnext)
  **  (sllseg p p_2 l1 )
  **  (sll pnext l3 )
|--
  “ ((n + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n + 1 )) ”
) \/
(
forall (l: (@list Z)) (p: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (pnext: Z) (pdata: Z) (n: Z) (p_2: Z)  (PreH1 : (l = ((@app Z) (l1) (l2)))) (PreH2 : (n = ((@Zlength Z) (l1)))) (PreH3 : (p_2 <> 0)) (PreH4 : (l2 = ((@cons Z) (pdata) (l3)))) (PreH5 : (((@Zlength Z) (l)) <= INT_MAX)),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Ptr  |-> p_2)
  **  ((&((p_2)  # "list" ->ₛ "data")) # Int  |-> pdata)
  **  ((&((p_2)  # "list" ->ₛ "next")) # Ptr  |-> pnext)
  **  (sllseg p p_2 l1 )
  **  (sll pnext l3 )
|--
  “ ((n + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n + 1 )) ”
).

Definition length_safety_wit_2_split_goal_1 :=
forall (l: (@list Z)) (p: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (pnext: Z) (pdata: Z) (n: Z) (p_2: Z)  (PreH1 : (l = ((@app Z) (l1) (l2)))) (PreH2 : (n = ((@Zlength Z) (l1)))) (PreH3 : (p_2 <> 0)) (PreH4 : (l2 = ((@cons Z) (pdata) (l3)))) (PreH5 : (((@Zlength Z) (l)) <= INT_MAX)),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Ptr  |-> p_2)
  **  ((&((p_2)  # "list" ->ₛ "data")) # Int  |-> pdata)
  **  ((&((p_2)  # "list" ->ₛ "next")) # Ptr  |-> pnext)
  **  (sllseg p p_2 l1 )
  **  (sll pnext l3 )
|--
  “ ((n + 1 ) <= INT_MAX) ”
.

Definition length_safety_wit_2_split_goal_2 :=
forall (l: (@list Z)) (p: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (pnext: Z) (pdata: Z) (n: Z) (p_2: Z)  (PreH1 : (l = ((@app Z) (l1) (l2)))) (PreH2 : (n = ((@Zlength Z) (l1)))) (PreH3 : (p_2 <> 0)) (PreH4 : (l2 = ((@cons Z) (pdata) (l3)))) (PreH5 : (((@Zlength Z) (l)) <= INT_MAX)),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Ptr  |-> p_2)
  **  ((&((p_2)  # "list" ->ₛ "data")) # Int  |-> pdata)
  **  ((&((p_2)  # "list" ->ₛ "next")) # Ptr  |-> pnext)
  **  (sllseg p p_2 l1 )
  **  (sll pnext l3 )
|--
  “ ((INT_MIN) <= (n + 1 )) ”
.

Definition length_safety_wit_3 :=
forall (l: (@list Z)) (p: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (pnext: Z) (pdata: Z) (n: Z) (p_2: Z)  (PreH1 : (l = ((@app Z) (l1) (l2)))) (PreH2 : (n = ((@Zlength Z) (l1)))) (PreH3 : (p_2 <> 0)) (PreH4 : (l2 = ((@cons Z) (pdata) (l3)))) (PreH5 : (((@Zlength Z) (l)) <= INT_MAX)),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Ptr  |-> p_2)
  **  ((&((p_2)  # "list" ->ₛ "data")) # Int  |-> pdata)
  **  ((&((p_2)  # "list" ->ₛ "next")) # Ptr  |-> pnext)
  **  (sllseg p p_2 l1 )
  **  (sll pnext l3 )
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
  &&  “ (((@Zlength Z) (l)) <= INT_MAX) ”
  &&  “ (0 = ((@Zlength Z) (l1))) ”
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
forall (l: (@list Z)) (p: Z) (l1: (@list Z)) (l2: (@list Z)) (n: Z) (p_2: Z)  (PreH1 : (l = ((@app Z) (l1) (l2)))) (PreH2 : (((@Zlength Z) (l)) <= INT_MAX)) (PreH3 : (n = ((@Zlength Z) (l1)))) (PreH4 : (p_2 <> 0)),
  (sllseg p p_2 l1 )
  **  (sll p_2 l2 )
|--
  EX (l1_2: (@list Z))  (l2_2: (@list Z))  (l3: (@list Z))  (pnext: Z)  (pdata: Z) ,
  “ (l = ((@app Z) (l1_2) (l2_2))) ”
  &&  “ (n = ((@Zlength Z) (l1_2))) ”
  &&  “ (p_2 <> 0) ”
  &&  “ (l2_2 = ((@cons Z) (pdata) (l3))) ”
  &&  “ (((@Zlength Z) (l)) <= INT_MAX) ”
  &&  ((&((p_2)  # "list" ->ₛ "data")) # Int  |-> pdata)
  **  ((&((p_2)  # "list" ->ₛ "next")) # Ptr  |-> pnext)
  **  (sllseg p p_2 l1_2 )
  **  (sll pnext l3 )
.

Definition length_entail_wit_3 :=
(
forall (l: (@list Z)) (p: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (pnext: Z) (pdata: Z) (n: Z) (p_2: Z)  (PreH1 : (l = ((@app Z) (l1) (l2)))) (PreH2 : (n = ((@Zlength Z) (l1)))) (PreH3 : (p_2 <> 0)) (PreH4 : (l2 = ((@cons Z) (pdata) (l3)))) (PreH5 : (((@Zlength Z) (l)) <= INT_MAX)),
  ((&((p_2)  # "list" ->ₛ "data")) # Int  |-> pdata)
  **  ((&((p_2)  # "list" ->ₛ "next")) # Ptr  |-> pnext)
  **  (sllseg p p_2 l1 )
  **  (sll pnext l3 )
|--
  EX (l1_2: (@list Z))  (l2_2: (@list Z)) ,
  “ (l = ((@app Z) (l1_2) (l2_2))) ”
  &&  “ (((@Zlength Z) (l)) <= INT_MAX) ”
  &&  “ ((n + 1 ) = ((@Zlength Z) (l1_2))) ”
  &&  (sllseg p pnext l1_2 )
  **  (sll pnext l2_2 )
) \/
(
forall (l: (@list Z)) (p: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (pnext: Z) (pdata: Z) (n: Z) (p_2: Z)  (PreH1 : (pdata <= INT_MAX)) (PreH2 : (pdata >= INT_MIN)) (PreH3 : (l = ((@app Z) (l1) (l2)))) (PreH4 : (n = ((@Zlength Z) (l1)))) (PreH5 : (p_2 <> 0)) (PreH6 : (l2 = ((@cons Z) (pdata) (l3)))) (PreH7 : (((@Zlength Z) (l)) <= INT_MAX)),
  ((&((p_2)  # "list" ->ₛ "data")) # Int  |-> pdata)
  **  ((&((p_2)  # "list" ->ₛ "next")) # Ptr  |-> pnext)
  **  (sllseg p p_2 l1 )
|--
  EX (l1_2: (@list Z)) ,
  “ (l = ((@app Z) (l1_2) (l3))) ”
  &&  “ (((@Zlength Z) (l)) <= INT_MAX) ”
  &&  “ ((n + 1 ) = ((@Zlength Z) (l1_2))) ”
  &&  (sllseg p pnext l1_2 )
).

Definition length_return_wit_1 :=
(
forall (l: (@list Z)) (p: Z) (l1: (@list Z)) (l2: (@list Z)) (n: Z) (p_2: Z)  (PreH1 : (l = ((@app Z) (l1) (l2)))) (PreH2 : (((@Zlength Z) (l)) <= INT_MAX)) (PreH3 : (n = ((@Zlength Z) (l1)))) (PreH4 : (p_2 = 0)),
  (sllseg p p_2 l1 )
  **  (sll p_2 l2 )
|--
  “ (n = ((@Zlength Z) (l))) ”
  &&  (sll p l )
) \/
(
forall (l: (@list Z)) (p: Z) (l1: (@list Z)) (l2: (@list Z)) (n: Z) (p_2: Z)  (PreH1 : (l = ((@app Z) (l1) (l2)))) (PreH2 : (((@Zlength Z) (l)) <= INT_MAX)) (PreH3 : (n = ((@Zlength Z) (l1)))) (PreH4 : (p_2 = 0)),
  (sllseg p p_2 l1 )
  **  (sll p_2 l2 )
|--
  “ (n = ((@Zlength Z) (l))) ”
  &&  (sll p l )
).

Definition length_return_wit_1_split_goal_1 :=
forall (l: (@list Z)) (p: Z) (l1: (@list Z)) (l2: (@list Z)) (n: Z) (p_2: Z)  (PreH1 : (l = ((@app Z) (l1) (l2)))) (PreH2 : (((@Zlength Z) (l)) <= INT_MAX)) (PreH3 : (n = ((@Zlength Z) (l1)))) (PreH4 : (p_2 = 0)),
  (sllseg p p_2 l1 )
  **  (sll p_2 l2 )
|--
  “ (n = ((@Zlength Z) (l))) ”
.

Definition length_return_wit_1_split_goal_spatial :=
forall (l: (@list Z)) (p: Z) (l1: (@list Z)) (l2: (@list Z)) (n: Z) (p_2: Z)  (PreH1 : (l = ((@app Z) (l1) (l2)))) (PreH2 : (((@Zlength Z) (l)) <= INT_MAX)) (PreH3 : (n = ((@Zlength Z) (l1)))) (PreH4 : (p_2 = 0)),
  (sllseg p p_2 l1 )
  **  (sll p_2 l2 )
|--
  (sll p l )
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
forall (l: (@list Z)) (l1: (@list Z)) (l2: (@list Z)) (w: Z) (v: Z)  (PreH1 : (l = ((@app Z) (((@rev Z) (l1))) (l2)))) (PreH2 : (v <> 0)),
  (sll w l1 )
  **  (sll v l2 )
|--
  EX (l1_2: (@list Z))  (l2_2: (@list Z))  (l2_new: (@list Z))  (vnext: Z)  (vdata: Z) ,
  “ (l = ((@app Z) (((@rev Z) (l1_2))) (l2_2))) ”
  &&  “ (v <> 0) ”
  &&  “ (l2_2 = ((@cons Z) (vdata) (l2_new))) ”
  &&  (sll w l1_2 )
  **  ((&((v)  # "list" ->ₛ "data")) # Int  |-> vdata)
  **  ((&((v)  # "list" ->ₛ "next")) # Ptr  |-> vnext)
  **  (sll vnext l2_new )
.

Definition reverse_entail_wit_3 :=
(
forall (l: (@list Z)) (l1: (@list Z)) (l2: (@list Z)) (l2_new: (@list Z)) (vnext: Z) (vdata: Z) (v: Z) (w: Z)  (PreH1 : (l = ((@app Z) (((@rev Z) (l1))) (l2)))) (PreH2 : (v <> 0)) (PreH3 : (l2 = ((@cons Z) (vdata) (l2_new)))),
  (sll w l1 )
  **  ((&((v)  # "list" ->ₛ "data")) # Int  |-> vdata)
  **  ((&((v)  # "list" ->ₛ "next")) # Ptr  |-> w)
  **  (sll vnext l2_new )
|--
  EX (l1_2: (@list Z))  (l2_2: (@list Z)) ,
  “ (l = ((@app Z) (((@rev Z) (l1_2))) (l2_2))) ”
  &&  (sll v l1_2 )
  **  (sll vnext l2_2 )
) \/
(
forall (l: (@list Z)) (l1: (@list Z)) (l2: (@list Z)) (l2_new: (@list Z)) (vdata: Z) (v: Z)  (PreH1 : (l = ((@app Z) (((@rev Z) (l1))) (l2)))) (PreH2 : (v <> 0)) (PreH3 : (l2 = ((@cons Z) (vdata) (l2_new)))),
  TT && emp 
|--
  “ (l = ((@app Z) (((@rev Z) (((@cons Z) (vdata) (l1))))) (l2_new))) ”
  &&  emp
).

Definition reverse_entail_wit_3_split_goal_1 :=
forall (l: (@list Z)) (l1: (@list Z)) (l2: (@list Z)) (l2_new: (@list Z)) (vdata: Z) (v: Z)  (PreH1 : (l = ((@app Z) (((@rev Z) (l1))) (l2)))) (PreH2 : (v <> 0)) (PreH3 : (l2 = ((@cons Z) (vdata) (l2_new)))),
  (l = ((@app Z) (((@rev Z) (((@cons Z) (vdata) (l1))))) (l2_new)))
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
forall (l: (@list Z)) (l1: (@list Z)) (l2: (@list Z)) (w: Z) (v: Z)  (PreH1 : (l = ((@app Z) (((@rev Z) (l1))) (l2)))) (PreH2 : (v <> 0)),
  (sll w l1 )
  **  (sll v l2 )
|--
  EX (l1_2: (@list Z))  (l2_2: (@list Z))  (x: Z)  (xs: (@list Z))  (vn: Z) ,
  “ (l = ((@app Z) (((@rev Z) (l1_2))) (l2_2))) ”
  &&  “ (v <> 0) ”
  &&  “ (l2_2 = ((@cons Z) (x) (xs))) ”
  &&  (sll w l1_2 )
  **  ((&((v)  # "list" ->ₛ "data")) # Int  |-> x)
  **  ((&((v)  # "list" ->ₛ "next")) # Ptr  |-> vn)
  **  (sll vn xs )
.

Definition reverse_alter_style1_entail_wit_3 :=
(
forall (l: (@list Z)) (l1: (@list Z)) (l2: (@list Z)) (x: Z) (xs: (@list Z)) (vn: Z) (v: Z) (w: Z)  (PreH1 : (l = ((@app Z) (((@rev Z) (l1))) (l2)))) (PreH2 : (v <> 0)) (PreH3 : (l2 = ((@cons Z) (x) (xs)))),
  (sll w l1 )
  **  ((&((v)  # "list" ->ₛ "data")) # Int  |-> x)
  **  ((&((v)  # "list" ->ₛ "next")) # Ptr  |-> w)
  **  (sll vn xs )
|--
  EX (l1_2: (@list Z))  (l2_2: (@list Z)) ,
  “ (l = ((@app Z) (((@rev Z) (l1_2))) (l2_2))) ”
  &&  (sll v l1_2 )
  **  (sll vn l2_2 )
) \/
(
forall (l: (@list Z)) (l1: (@list Z)) (l2: (@list Z)) (x: Z) (xs: (@list Z)) (v: Z)  (PreH1 : (l = ((@app Z) (((@rev Z) (l1))) (l2)))) (PreH2 : (v <> 0)) (PreH3 : (l2 = ((@cons Z) (x) (xs)))),
  TT && emp 
|--
  “ (l = ((@app Z) (((@rev Z) (((@cons Z) (x) (l1))))) (xs))) ”
  &&  emp
).

Definition reverse_alter_style1_entail_wit_3_split_goal_1 :=
forall (l: (@list Z)) (l1: (@list Z)) (l2: (@list Z)) (x: Z) (xs: (@list Z)) (v: Z)  (PreH1 : (l = ((@app Z) (((@rev Z) (l1))) (l2)))) (PreH2 : (v <> 0)) (PreH3 : (l2 = ((@cons Z) (x) (xs)))),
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
forall (l: (@list Z)) (l1: (@list Z)) (l2: (@list Z)) (w_inv: Z) (v_inv: Z)  (PreH1 : (l = ((@app Z) (((@rev Z) (l1))) (l2)))) (PreH2 : (v_inv <> 0)),
  (sll w_inv l1 )
  **  (sll v_inv l2 )
|--
  EX (l1_2: (@list Z))  (l2_2: (@list Z))  (x: Z)  (xs: (@list Z))  (v_inv_next: Z) ,
  “ (l = ((@app Z) (((@rev Z) (l1_2))) (l2_2))) ”
  &&  “ (v_inv <> 0) ”
  &&  “ (l2_2 = ((@cons Z) (x) (xs))) ”
  &&  (sll w_inv l1_2 )
  **  ((&((v_inv)  # "list" ->ₛ "data")) # Int  |-> x)
  **  ((&((v_inv)  # "list" ->ₛ "next")) # Ptr  |-> v_inv_next)
  **  (sll v_inv_next xs )
.

Definition reverse_alter_style2_entail_wit_3 :=
(
forall (l: (@list Z)) (l1: (@list Z)) (l2: (@list Z)) (w_inv: Z) (v_inv: Z) (x: Z) (xs: (@list Z)) (v_inv_next: Z)  (PreH1 : (l = ((@app Z) (((@rev Z) (l1))) (l2)))) (PreH2 : (v_inv <> 0)) (PreH3 : (l2 = ((@cons Z) (x) (xs)))),
  (sll w_inv l1 )
  **  ((&((v_inv)  # "list" ->ₛ "data")) # Int  |-> x)
  **  ((&((v_inv)  # "list" ->ₛ "next")) # Ptr  |-> w_inv)
  **  (sll v_inv_next xs )
|--
  EX (l1_2: (@list Z))  (l2_2: (@list Z)) ,
  “ (l = ((@app Z) (((@rev Z) (l1_2))) (l2_2))) ”
  &&  (sll v_inv l1_2 )
  **  (sll v_inv_next l2_2 )
) \/
(
forall (l: (@list Z)) (l1: (@list Z)) (l2: (@list Z)) (v_inv: Z) (x: Z) (xs: (@list Z))  (PreH1 : (l = ((@app Z) (((@rev Z) (l1))) (l2)))) (PreH2 : (v_inv <> 0)) (PreH3 : (l2 = ((@cons Z) (x) (xs)))),
  TT && emp 
|--
  “ (l = ((@app Z) (((@rev Z) (((@cons Z) (x) (l1))))) (xs))) ”
  &&  emp
).

Definition reverse_alter_style2_entail_wit_3_split_goal_1 :=
forall (l: (@list Z)) (l1: (@list Z)) (l2: (@list Z)) (v_inv: Z) (x: Z) (xs: (@list Z))  (PreH1 : (l = ((@app Z) (((@rev Z) (l1))) (l2)))) (PreH2 : (v_inv <> 0)) (PreH3 : (l2 = ((@cons Z) (x) (xs)))),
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
  “ (0 = 0) ”
  &&  “ (p = p) ”
  &&  (sll 0 (@nil Z) )
  **  (sll p l )
.

Definition reverse_alter_style3_entail_wit_2 :=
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

Definition reverse_alter_style3_entail_wit_2_split_goal_1 :=
forall (l: (@list Z)) (p: Z) (w: Z) (v: Z)  (PreH1 : (w = 0)) (PreH2 : (w = 0)) (PreH3 : (v = p)),
  (l = ((@app Z) (((@rev Z) ((@nil Z)))) (l)))
.

Definition reverse_alter_style3_entail_wit_3 :=
forall (l: (@list Z)) (l1: (@list Z)) (l2: (@list Z)) (w: Z) (v: Z)  (PreH1 : (l = ((@app Z) (((@rev Z) (l1))) (l2)))) (PreH2 : (v <> 0)),
  (sll w l1 )
  **  (sll v l2 )
|--
  EX (l1_2: (@list Z))  (l2_2: (@list Z))  (l2_new: (@list Z))  (vnext: Z)  (vdata: Z) ,
  “ (l = ((@app Z) (((@rev Z) (l1_2))) (l2_2))) ”
  &&  “ (v <> 0) ”
  &&  “ (l2_2 = ((@cons Z) (vdata) (l2_new))) ”
  &&  (sll w l1_2 )
  **  ((&((v)  # "list" ->ₛ "data")) # Int  |-> vdata)
  **  ((&((v)  # "list" ->ₛ "next")) # Ptr  |-> vnext)
  **  (sll vnext l2_new )
.

Definition reverse_alter_style3_entail_wit_4 :=
(
forall (l: (@list Z)) (l1: (@list Z)) (l2: (@list Z)) (l2_new: (@list Z)) (vnext: Z) (vdata: Z) (v: Z) (w: Z)  (PreH1 : (l = ((@app Z) (((@rev Z) (l1))) (l2)))) (PreH2 : (v <> 0)) (PreH3 : (l2 = ((@cons Z) (vdata) (l2_new)))),
  (sll w l1 )
  **  ((&((v)  # "list" ->ₛ "data")) # Int  |-> vdata)
  **  ((&((v)  # "list" ->ₛ "next")) # Ptr  |-> w)
  **  (sll vnext l2_new )
|--
  EX (l1_2: (@list Z))  (l2_2: (@list Z)) ,
  “ (l = ((@app Z) (((@rev Z) (l1_2))) (l2_2))) ”
  &&  (sll v l1_2 )
  **  (sll vnext l2_2 )
) \/
(
forall (l: (@list Z)) (l1: (@list Z)) (l2: (@list Z)) (l2_new: (@list Z)) (vdata: Z) (v: Z)  (PreH1 : (l = ((@app Z) (((@rev Z) (l1))) (l2)))) (PreH2 : (v <> 0)) (PreH3 : (l2 = ((@cons Z) (vdata) (l2_new)))),
  TT && emp 
|--
  “ (l = ((@app Z) (((@rev Z) (((@cons Z) (vdata) (l1))))) (l2_new))) ”
  &&  emp
).

Definition reverse_alter_style3_entail_wit_4_split_goal_1 :=
forall (l: (@list Z)) (l1: (@list Z)) (l2: (@list Z)) (l2_new: (@list Z)) (vdata: Z) (v: Z)  (PreH1 : (l = ((@app Z) (((@rev Z) (l1))) (l2)))) (PreH2 : (v <> 0)) (PreH3 : (l2 = ((@cons Z) (vdata) (l2_new)))),
  (l = ((@app Z) (((@rev Z) (((@cons Z) (vdata) (l1))))) (l2_new)))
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
forall (l1: (@list Z)) (l2: (@list Z)) (x: Z) (y: Z) (l1a: (@list Z)) (l1b: (@list Z)) (t: Z) (t_data: Z) (t_next: Z) (u: Z)  (PreH1 : (((@app Z) (l1a) (((@cons Z) (t_data) (l1b)))) = l1)) (PreH2 : (x <> 0)) (PreH3 : (t <> 0)) (PreH4 : (t_next = u)),
  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((&((t)  # "list" ->ₛ "data")) # Int  |-> t_data)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((&((t)  # "list" ->ₛ "next")) # Ptr  |-> t_next)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  (sllseg x t l1a )
  **  (sll u l1b )
  **  (sll y l2 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition append_entail_wit_1 :=
forall (l1: (@list Z)) (l2: (@list Z)) (x: Z) (y: Z)  (PreH1 : (x <> 0)),
  (sll x l1 )
  **  (sll y l2 )
|--
  EX (a: Z)  (l1n: (@list Z))  (xn: Z) ,
  “ (x <> 0) ”
  &&  “ (l1 = ((@cons Z) (a) (l1n))) ”
  &&  ((&((x)  # "list" ->ₛ "data")) # Int  |-> a)
  **  ((&((x)  # "list" ->ₛ "next")) # Ptr  |-> xn)
  **  (sll xn l1n )
  **  (sll y l2 )
.

Definition append_entail_wit_2 :=
(
forall (l1: (@list Z)) (l2: (@list Z)) (x: Z) (y: Z) (a: Z) (l1n: (@list Z)) (xn: Z)  (PreH1 : (x <> 0)) (PreH2 : (l1 = ((@cons Z) (a) (l1n)))),
  ((&((x)  # "list" ->ₛ "data")) # Int  |-> a)
  **  ((&((x)  # "list" ->ₛ "next")) # Ptr  |-> xn)
  **  (sll xn l1n )
  **  (sll y l2 )
|--
  EX (l1a: (@list Z))  (l1b: (@list Z))  (t_data: Z)  (t_next: Z) ,
  “ (((@app Z) (l1a) (((@cons Z) (t_data) (l1b)))) = l1) ”
  &&  “ (x <> 0) ”
  &&  “ (x <> 0) ”
  &&  “ (t_next = xn) ”
  &&  ((&((x)  # "list" ->ₛ "data")) # Int  |-> t_data)
  **  ((&((x)  # "list" ->ₛ "next")) # Ptr  |-> t_next)
  **  (sllseg x x l1a )
  **  (sll xn l1b )
  **  (sll y l2 )
) \/
(
forall (l1: (@list Z)) (x: Z) (a: Z) (l1n: (@list Z))  (PreH1 : (x <> 0)) (PreH2 : (l1 = ((@cons Z) (a) (l1n)))),
  TT && emp 
|--
  “ (((@app Z) ((@nil Z)) (l1)) = l1) ”
  &&  emp
).

Definition append_entail_wit_2_split_goal_1 :=
forall (l1: (@list Z)) (x: Z) (a: Z) (l1n: (@list Z))  (PreH1 : (x <> 0)) (PreH2 : (l1 = ((@cons Z) (a) (l1n)))),
  (((@app Z) ((@nil Z)) (l1)) = l1)
.

Definition append_entail_wit_3 :=
forall (l1: (@list Z)) (l2: (@list Z)) (x: Z) (y: Z) (l1a: (@list Z)) (l1b: (@list Z)) (t: Z) (t_data: Z) (t_next: Z) (u: Z)  (PreH1 : (u <> 0)) (PreH2 : (((@app Z) (l1a) (((@cons Z) (t_data) (l1b)))) = l1)) (PreH3 : (x <> 0)) (PreH4 : (t <> 0)) (PreH5 : (t_next = u)),
  ((&((t)  # "list" ->ₛ "data")) # Int  |-> t_data)
  **  ((&((t)  # "list" ->ₛ "next")) # Ptr  |-> t_next)
  **  (sllseg x t l1a )
  **  (sll u l1b )
  **  (sll y l2 )
|--
  EX (l1a_2: (@list Z))  (l1b_2: (@list Z))  (l1b_new: (@list Z))  (udata: Z)  (unext: Z)  (t_data_2: Z)  (t_next_2: Z) ,
  “ (((@app Z) (l1a_2) (((@cons Z) (t_data_2) (l1b_2)))) = l1) ”
  &&  “ (t <> 0) ”
  &&  “ (t_next_2 = u) ”
  &&  “ (u <> 0) ”
  &&  “ (x <> 0) ”
  &&  “ (l1b_2 = ((@cons Z) (udata) (l1b_new))) ”
  &&  ((&((t)  # "list" ->ₛ "data")) # Int  |-> t_data_2)
  **  ((&((t)  # "list" ->ₛ "next")) # Ptr  |-> t_next_2)
  **  (sllseg x t l1a_2 )
  **  ((&((u)  # "list" ->ₛ "data")) # Int  |-> udata)
  **  ((&((u)  # "list" ->ₛ "next")) # Ptr  |-> unext)
  **  (sll unext l1b_new )
  **  (sll y l2 )
.

Definition append_entail_wit_4 :=
(
forall (l1: (@list Z)) (l2: (@list Z)) (x: Z) (y: Z) (l1a: (@list Z)) (l1b: (@list Z)) (l1b_new: (@list Z)) (udata: Z) (unext: Z) (t: Z) (t_data: Z) (t_next: Z) (u: Z)  (PreH1 : (((@app Z) (l1a) (((@cons Z) (t_data) (l1b)))) = l1)) (PreH2 : (t <> 0)) (PreH3 : (t_next = u)) (PreH4 : (u <> 0)) (PreH5 : (x <> 0)) (PreH6 : (l1b = ((@cons Z) (udata) (l1b_new)))),
  ((&((t)  # "list" ->ₛ "data")) # Int  |-> t_data)
  **  ((&((t)  # "list" ->ₛ "next")) # Ptr  |-> t_next)
  **  (sllseg x t l1a )
  **  ((&((u)  # "list" ->ₛ "data")) # Int  |-> udata)
  **  ((&((u)  # "list" ->ₛ "next")) # Ptr  |-> unext)
  **  (sll unext l1b_new )
  **  (sll y l2 )
|--
  EX (l1a_2: (@list Z))  (l1b_2: (@list Z))  (t_data_2: Z)  (t_next_2: Z) ,
  “ (((@app Z) (l1a_2) (((@cons Z) (t_data_2) (l1b_2)))) = l1) ”
  &&  “ (x <> 0) ”
  &&  “ (u <> 0) ”
  &&  “ (t_next_2 = unext) ”
  &&  ((&((u)  # "list" ->ₛ "data")) # Int  |-> t_data_2)
  **  ((&((u)  # "list" ->ₛ "next")) # Ptr  |-> t_next_2)
  **  (sllseg x u l1a_2 )
  **  (sll unext l1b_2 )
  **  (sll y l2 )
) \/
(
forall (l1: (@list Z)) (x: Z) (l1a: (@list Z)) (l1b: (@list Z)) (l1b_new: (@list Z)) (udata: Z) (t: Z) (t_data: Z) (t_next: Z) (u: Z)  (PreH1 : (t_data <= INT_MAX)) (PreH2 : (t_data >= INT_MIN)) (PreH3 : (((@app Z) (l1a) (((@cons Z) (t_data) (l1b)))) = l1)) (PreH4 : (t <> 0)) (PreH5 : (t_next = u)) (PreH6 : (u <> 0)) (PreH7 : (x <> 0)) (PreH8 : (l1b = ((@cons Z) (udata) (l1b_new)))),
  ((&((t)  # "list" ->ₛ "data")) # Int  |-> t_data)
  **  ((&((t)  # "list" ->ₛ "next")) # Ptr  |-> t_next)
  **  (sllseg x t l1a )
|--
  EX (l1a_2: (@list Z)) ,
  “ (((@app Z) (l1a_2) (((@cons Z) (udata) (l1b_new)))) = l1) ”
  &&  “ (x <> 0) ”
  &&  “ (u <> 0) ”
  &&  (sllseg x u l1a_2 )
).

Definition append_return_wit_1 :=
(
forall (l1: (@list Z)) (l2: (@list Z)) (x: Z) (y: Z) (l1a: (@list Z)) (l1b: (@list Z)) (t: Z) (t_data: Z) (t_next: Z) (u: Z)  (PreH1 : (u = 0)) (PreH2 : (((@app Z) (l1a) (((@cons Z) (t_data) (l1b)))) = l1)) (PreH3 : (x <> 0)) (PreH4 : (t <> 0)) (PreH5 : (t_next = u)),
  ((&((t)  # "list" ->ₛ "data")) # Int  |-> t_data)
  **  ((&((t)  # "list" ->ₛ "next")) # Ptr  |-> y)
  **  (sllseg x t l1a )
  **  (sll u l1b )
  **  (sll y l2 )
|--
  (sll x ((@app Z) (l1) (l2)) )
) \/
(
forall (l1: (@list Z)) (l2: (@list Z)) (x: Z) (y: Z) (l1a: (@list Z)) (l1b: (@list Z)) (t: Z) (t_data: Z) (t_next: Z) (u: Z)  (PreH1 : (t_data <= INT_MAX)) (PreH2 : (t_data >= INT_MIN)) (PreH3 : (u = 0)) (PreH4 : (((@app Z) (l1a) (((@cons Z) (t_data) (l1b)))) = l1)) (PreH5 : (x <> 0)) (PreH6 : (t <> 0)) (PreH7 : (t_next = u)),
  ((&((t)  # "list" ->ₛ "data")) # Int  |-> t_data)
  **  ((&((t)  # "list" ->ₛ "next")) # Ptr  |-> y)
  **  (sllseg x t l1a )
  **  (sll u l1b )
  **  (sll y l2 )
|--
  EX (x_2: Z)  (l0: (@list Z))  (y_2: Z) ,
  “ (x <> 0) ”
  &&  “ (((@app Z) (l1) (l2)) = ((@cons Z) (x_2) (l0))) ”
  &&  (sll y_2 l0 )
  **  ((&((x)  # "list" ->ₛ "next")) # Ptr  |-> y_2)
  **  ((&((x)  # "list" ->ₛ "data")) # Int  |-> x_2)
).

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
forall (l1: (@list Z)) (l2: (@list Z)) (x: Z) (y: Z) (a: Z) (l1b: (@list Z)) (xn: Z)  (PreH1 : (x <> 0)) (PreH2 : (l1 = ((@cons Z) (a) (l1b)))),
  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "t" ) )) # Ptr  |->_)
  **  ((( &( "u" ) )) # Ptr  |-> xn)
  **  ((&((x)  # "list" ->ₛ "data")) # Int  |-> a)
  **  ((&((x)  # "list" ->ₛ "next")) # Ptr  |-> xn)
  **  (sll xn l1b )
  **  (sll y l2 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition append_long_safety_wit_3 :=
forall (l1: (@list Z)) (l2: (@list Z)) (x: Z) (y: Z) (l1a: (@list Z)) (b: Z) (l1c: (@list Z)) (t: Z) (t_next: Z) (u: Z)  (PreH1 : (((@app Z) (l1a) (((@cons Z) (b) (l1c)))) = l1)) (PreH2 : (t_next = u)) (PreH3 : (t <> 0)) (PreH4 : (x <> 0)),
  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((&((t)  # "list" ->ₛ "data")) # Int  |-> b)
  **  ((&((t)  # "list" ->ₛ "next")) # Ptr  |-> t_next)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  (sllseg x t l1a )
  **  (sll u l1c )
  **  (sll y l2 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition append_long_entail_wit_1 :=
forall (l1: (@list Z)) (l2: (@list Z)) (x: Z) (y: Z)  (PreH1 : (x <> 0)),
  (sll x l1 )
  **  (sll y l2 )
|--
  EX (a: Z)  (l1b: (@list Z))  (xn: Z) ,
  “ (x <> 0) ”
  &&  “ (l1 = ((@cons Z) (a) (l1b))) ”
  &&  ((&((x)  # "list" ->ₛ "data")) # Int  |-> a)
  **  ((&((x)  # "list" ->ₛ "next")) # Ptr  |-> xn)
  **  (sll xn l1b )
  **  (sll y l2 )
.

Definition append_long_entail_wit_2 :=
(
forall (l1: (@list Z)) (l2: (@list Z)) (x: Z) (y: Z) (a: Z) (l1b: (@list Z)) (xn: Z)  (PreH1 : (xn <> 0)) (PreH2 : (x <> 0)) (PreH3 : (l1 = ((@cons Z) (a) (l1b)))),
  ((&((x)  # "list" ->ₛ "data")) # Int  |-> a)
  **  ((&((x)  # "list" ->ₛ "next")) # Ptr  |-> xn)
  **  (sll xn l1b )
  **  (sll y l2 )
|--
  EX (l1a: (@list Z))  (b: Z)  (l1c: (@list Z))  (t_next: Z) ,
  “ (((@app Z) (l1a) (((@cons Z) (b) (l1c)))) = l1) ”
  &&  “ (t_next = xn) ”
  &&  “ (x <> 0) ”
  &&  “ (x <> 0) ”
  &&  ((&((x)  # "list" ->ₛ "data")) # Int  |-> b)
  **  ((&((x)  # "list" ->ₛ "next")) # Ptr  |-> t_next)
  **  (sllseg x x l1a )
  **  (sll xn l1c )
  **  (sll y l2 )
) \/
(
forall (l1: (@list Z)) (x: Z) (a: Z) (l1b: (@list Z)) (xn: Z)  (PreH1 : (xn <> 0)) (PreH2 : (x <> 0)) (PreH3 : (l1 = ((@cons Z) (a) (l1b)))),
  TT && emp 
|--
  “ (((@app Z) ((@nil Z)) (l1)) = l1) ”
  &&  emp
).

Definition append_long_entail_wit_2_split_goal_1 :=
forall (l1: (@list Z)) (x: Z) (a: Z) (l1b: (@list Z)) (xn: Z)  (PreH1 : (xn <> 0)) (PreH2 : (x <> 0)) (PreH3 : (l1 = ((@cons Z) (a) (l1b)))),
  (((@app Z) ((@nil Z)) (l1)) = l1)
.

Definition append_long_entail_wit_3 :=
forall (l1: (@list Z)) (l2: (@list Z)) (x: Z) (y: Z) (l1a: (@list Z)) (b: Z) (l1c: (@list Z)) (t: Z) (t_next: Z) (u: Z)  (PreH1 : (u <> 0)) (PreH2 : (((@app Z) (l1a) (((@cons Z) (b) (l1c)))) = l1)) (PreH3 : (t_next = u)) (PreH4 : (t <> 0)) (PreH5 : (x <> 0)),
  ((&((t)  # "list" ->ₛ "data")) # Int  |-> b)
  **  ((&((t)  # "list" ->ₛ "next")) # Ptr  |-> t_next)
  **  (sllseg x t l1a )
  **  (sll u l1c )
  **  (sll y l2 )
|--
  EX (l1a_2: (@list Z))  (b_2: Z)  (l1c_2: (@list Z))  (l1d: (@list Z))  (c: Z)  (un: Z)  (t_next_2: Z) ,
  “ (((@app Z) (l1a_2) (((@cons Z) (b_2) (l1c_2)))) = l1) ”
  &&  “ (t_next_2 = u) ”
  &&  “ (t <> 0) ”
  &&  “ (x <> 0) ”
  &&  “ (u <> 0) ”
  &&  “ (l1c_2 = ((@cons Z) (c) (l1d))) ”
  &&  ((&((t)  # "list" ->ₛ "data")) # Int  |-> b_2)
  **  ((&((t)  # "list" ->ₛ "next")) # Ptr  |-> t_next_2)
  **  ((&((u)  # "list" ->ₛ "data")) # Int  |-> c)
  **  ((&((u)  # "list" ->ₛ "next")) # Ptr  |-> un)
  **  (sllseg x t l1a_2 )
  **  (sll un l1d )
  **  (sll y l2 )
.

Definition append_long_entail_wit_4 :=
(
forall (l1: (@list Z)) (l2: (@list Z)) (x: Z) (y: Z) (l1a: (@list Z)) (b: Z) (l1c: (@list Z)) (l1d: (@list Z)) (c: Z) (un: Z) (t: Z) (t_next: Z) (u: Z)  (PreH1 : (((@app Z) (l1a) (((@cons Z) (b) (l1c)))) = l1)) (PreH2 : (t_next = u)) (PreH3 : (t <> 0)) (PreH4 : (x <> 0)) (PreH5 : (u <> 0)) (PreH6 : (l1c = ((@cons Z) (c) (l1d)))),
  ((&((t)  # "list" ->ₛ "data")) # Int  |-> b)
  **  ((&((t)  # "list" ->ₛ "next")) # Ptr  |-> t_next)
  **  ((&((u)  # "list" ->ₛ "data")) # Int  |-> c)
  **  ((&((u)  # "list" ->ₛ "next")) # Ptr  |-> un)
  **  (sllseg x t l1a )
  **  (sll un l1d )
  **  (sll y l2 )
|--
  EX (l1a_2: (@list Z))  (b_2: Z)  (l1c_2: (@list Z))  (t_next_2: Z) ,
  “ (((@app Z) (l1a_2) (((@cons Z) (b_2) (l1c_2)))) = l1) ”
  &&  “ (t_next_2 = un) ”
  &&  “ (u <> 0) ”
  &&  “ (x <> 0) ”
  &&  ((&((u)  # "list" ->ₛ "data")) # Int  |-> b_2)
  **  ((&((u)  # "list" ->ₛ "next")) # Ptr  |-> t_next_2)
  **  (sllseg x u l1a_2 )
  **  (sll un l1c_2 )
  **  (sll y l2 )
) \/
(
forall (l1: (@list Z)) (x: Z) (l1a: (@list Z)) (b: Z) (l1c: (@list Z)) (l1d: (@list Z)) (c: Z) (t: Z) (t_next: Z) (u: Z)  (PreH1 : (b <= INT_MAX)) (PreH2 : (b >= INT_MIN)) (PreH3 : (((@app Z) (l1a) (((@cons Z) (b) (l1c)))) = l1)) (PreH4 : (t_next = u)) (PreH5 : (t <> 0)) (PreH6 : (x <> 0)) (PreH7 : (u <> 0)) (PreH8 : (l1c = ((@cons Z) (c) (l1d)))),
  ((&((t)  # "list" ->ₛ "data")) # Int  |-> b)
  **  ((&((t)  # "list" ->ₛ "next")) # Ptr  |-> t_next)
  **  (sllseg x t l1a )
|--
  EX (l1a_2: (@list Z)) ,
  “ (((@app Z) (l1a_2) (((@cons Z) (c) (l1d)))) = l1) ”
  &&  “ (u <> 0) ”
  &&  “ (x <> 0) ”
  &&  (sllseg x u l1a_2 )
).

Definition append_long_return_wit_1 :=
(
forall (l1: (@list Z)) (l2: (@list Z)) (x: Z) (y: Z) (l1a: (@list Z)) (b: Z) (l1c: (@list Z)) (t: Z) (t_next: Z) (u: Z)  (PreH1 : (u = 0)) (PreH2 : (((@app Z) (l1a) (((@cons Z) (b) (l1c)))) = l1)) (PreH3 : (t_next = u)) (PreH4 : (t <> 0)) (PreH5 : (x <> 0)),
  ((&((t)  # "list" ->ₛ "data")) # Int  |-> b)
  **  ((&((t)  # "list" ->ₛ "next")) # Ptr  |-> y)
  **  (sllseg x t l1a )
  **  (sll u l1c )
  **  (sll y l2 )
|--
  (sll x ((@app Z) (l1) (l2)) )
) \/
(
forall (l1: (@list Z)) (l2: (@list Z)) (x: Z) (y: Z) (l1a: (@list Z)) (b: Z) (l1c: (@list Z)) (t: Z) (t_next: Z) (u: Z)  (PreH1 : (b <= INT_MAX)) (PreH2 : (b >= INT_MIN)) (PreH3 : (u = 0)) (PreH4 : (((@app Z) (l1a) (((@cons Z) (b) (l1c)))) = l1)) (PreH5 : (t_next = u)) (PreH6 : (t <> 0)) (PreH7 : (x <> 0)),
  ((&((t)  # "list" ->ₛ "data")) # Int  |-> b)
  **  ((&((t)  # "list" ->ₛ "next")) # Ptr  |-> y)
  **  (sllseg x t l1a )
  **  (sll u l1c )
  **  (sll y l2 )
|--
  EX (x_2: Z)  (l0: (@list Z))  (y_2: Z) ,
  “ (x <> 0) ”
  &&  “ (((@app Z) (l1) (l2)) = ((@cons Z) (x_2) (l0))) ”
  &&  (sll y_2 l0 )
  **  ((&((x)  # "list" ->ₛ "next")) # Ptr  |-> y_2)
  **  ((&((x)  # "list" ->ₛ "data")) # Int  |-> x_2)
).

Definition append_long_return_wit_2 :=
(
forall (l1: (@list Z)) (l2: (@list Z)) (x: Z) (y: Z) (a: Z) (l1b: (@list Z)) (xn: Z)  (PreH1 : (xn = 0)) (PreH2 : (x <> 0)) (PreH3 : (l1 = ((@cons Z) (a) (l1b)))),
  ((&((x)  # "list" ->ₛ "data")) # Int  |-> a)
  **  ((&((x)  # "list" ->ₛ "next")) # Ptr  |-> y)
  **  (sll xn l1b )
  **  (sll y l2 )
|--
  (sll x ((@app Z) (l1) (l2)) )
) \/
(
forall (l1: (@list Z)) (l2: (@list Z)) (x: Z) (a: Z) (l1b: (@list Z)) (xn: Z)  (PreH1 : (xn = 0)) (PreH2 : (x <> 0)) (PreH3 : (l1 = ((@cons Z) (a) (l1b)))),
  (sll xn l1b )
|--
  “ (((@app Z) (l1) (l2)) = ((@cons Z) (a) (l2))) ”
  &&  emp
).

Definition append_long_return_wit_2_split_goal_1 :=
forall (l1: (@list Z)) (l2: (@list Z)) (x: Z) (a: Z) (l1b: (@list Z)) (xn: Z)  (PreH1 : (xn = 0)) (PreH2 : (x <> 0)) (PreH3 : (l1 = ((@cons Z) (a) (l1b)))),
  (sll xn l1b )
|--
  “ (((@app Z) (l1) (l2)) = ((@cons Z) (a) (l2))) ”
.

Definition append_long_return_wit_2_split_goal_spatial :=
forall (l1: (@list Z)) (x: Z) (a: Z) (l1b: (@list Z)) (xn: Z)  (PreH1 : (xn = 0)) (PreH2 : (x <> 0)) (PreH3 : (l1 = ((@cons Z) (a) (l1b)))),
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
forall (l1: (@list Z)) (l2: (@list Z)) (y: Z) (l1a: (@list Z)) (l1b: (@list Z)) (ptv: Z) (ptvv: Z)  (PreH1 : (((@app Z) (l1a) (l1b)) = l1)) (PreH2 : (ptvv <> 0)),
  ((ptv) # Ptr  |-> ptvv)
  **  (sllbseg ( &( "x" ) ) ptv l1a )
  **  (sll ptvv l1b )
  **  (sll y l2 )
|--
  EX (l1a_2: (@list Z))  (l1b_2: (@list Z))  (ptvv_2: Z) ,
  “ (((@app Z) (l1a_2) (l1b_2)) = l1) ”
  &&  ((&((ptvv)  # "list" ->ₛ "next")) # Ptr  |-> ptvv_2)
  **  (sllbseg ( &( "x" ) ) &((ptvv)  # "list" ->ₛ "next") l1a_2 )
  **  (sll ptvv_2 l1b_2 )
  **  (sll y l2 )
) \/
(
forall (l1: (@list Z)) (l1a: (@list Z)) (l1b: (@list Z)) (ptv: Z) (ptvv: Z) (x: Z) (l0: (@list Z))  (PreH1 : (x <= INT_MAX)) (PreH2 : (x >= INT_MIN)) (PreH3 : (l1b = ((@cons Z) (x) (l0)))) (PreH4 : (((@app Z) (l1a) (l1b)) = l1)) (PreH5 : (ptvv <> 0)),
  ((&((ptvv)  # "list" ->ₛ "data")) # Int  |-> x)
  **  ((ptv) # Ptr  |-> ptvv)
  **  (sllbseg ( &( "x" ) ) ptv l1a )
|--
  EX (l1a_2: (@list Z)) ,
  “ (((@app Z) (l1a_2) (l0)) = l1) ”
  &&  (sllbseg ( &( "x" ) ) &((ptvv)  # "list" ->ₛ "next") l1a_2 )
).

Definition append_2p_entail_wit_3 :=
(
forall (l1: (@list Z)) (l2: (@list Z)) (y: Z) (l1a: (@list Z)) (l1b: (@list Z)) (ptv: Z) (ptvv: Z)  (PreH1 : (((@app Z) (l1a) (l1b)) = l1)) (PreH2 : (ptvv = 0)),
  ((ptv) # Ptr  |-> y)
  **  (sllbseg ( &( "x" ) ) ptv l1a )
  **  (sll ptvv l1b )
  **  (sll y l2 )
|--
  EX (presv: Z) ,
  ((( &( "x" ) )) # Ptr  |-> presv)
  **  (sllseg presv y l1 )
  **  (sll y l2 )
) \/
(
forall (l1: (@list Z)) (y: Z) (l1a: (@list Z)) (l1b: (@list Z)) (ptv: Z) (ptvv: Z)  (PreH1 : (((@app Z) (l1a) (l1b)) = l1)) (PreH2 : (ptvv = 0)),
  ((ptv) # Ptr  |-> y)
  **  (sllbseg ( &( "x" ) ) ptv l1a )
  **  (sll ptvv l1b )
|--
  EX (presv: Z) ,
  ((( &( "x" ) )) # Ptr  |-> presv)
  **  (sllseg presv y l1 )
).

Definition append_2p_return_wit_1 :=
(
forall (l1: (@list Z)) (l2: (@list Z)) (y: Z) (presv: Z) ,
  (sllseg presv y l1 )
  **  (sll y l2 )
|--
  (sll presv ((@app Z) (l1) (l2)) )
) \/
(
forall (l1: (@list Z)) (l2: (@list Z)) (y: Z) (presv: Z) ,
  (sllseg presv y l1 )
  **  (sll y l2 )
|--
  (sll presv ((@app Z) (l1) (l2)) )
).

Definition append_2p_return_wit_1_split_goal_spatial :=
forall (l1: (@list Z)) (l2: (@list Z)) (y: Z) (presv: Z) ,
  (sllseg presv y l1 )
  **  (sll y l2 )
|--
  (sll presv ((@app Z) (l1) (l2)) )
.

Module Type VC_Correct.

Include sll_Strategy_Correct.

Axiom proof_of_length_safety_wit_1 : length_safety_wit_1.
Axiom proof_of_length_safety_wit_2 : length_safety_wit_2.
Axiom proof_of_length_safety_wit_3 : length_safety_wit_3.
Axiom proof_of_length_entail_wit_1 : length_entail_wit_1.
Axiom proof_of_length_entail_wit_2 : length_entail_wit_2.
Axiom proof_of_length_entail_wit_3 : length_entail_wit_3.
Axiom proof_of_length_return_wit_1 : length_return_wit_1.
Axiom proof_of_reverse_safety_wit_1 : reverse_safety_wit_1.
Axiom proof_of_reverse_entail_wit_1 : reverse_entail_wit_1.
Axiom proof_of_reverse_entail_wit_2 : reverse_entail_wit_2.
Axiom proof_of_reverse_entail_wit_3 : reverse_entail_wit_3.
Axiom proof_of_reverse_return_wit_1 : reverse_return_wit_1.
Axiom proof_of_reverse_alter_style1_safety_wit_1 : reverse_alter_style1_safety_wit_1.
Axiom proof_of_reverse_alter_style1_entail_wit_1 : reverse_alter_style1_entail_wit_1.
Axiom proof_of_reverse_alter_style1_entail_wit_2 : reverse_alter_style1_entail_wit_2.
Axiom proof_of_reverse_alter_style1_entail_wit_3 : reverse_alter_style1_entail_wit_3.
Axiom proof_of_reverse_alter_style1_return_wit_1 : reverse_alter_style1_return_wit_1.
Axiom proof_of_reverse_alter_style2_safety_wit_1 : reverse_alter_style2_safety_wit_1.
Axiom proof_of_reverse_alter_style2_entail_wit_1 : reverse_alter_style2_entail_wit_1.
Axiom proof_of_reverse_alter_style2_entail_wit_2 : reverse_alter_style2_entail_wit_2.
Axiom proof_of_reverse_alter_style2_entail_wit_3 : reverse_alter_style2_entail_wit_3.
Axiom proof_of_reverse_alter_style2_return_wit_1 : reverse_alter_style2_return_wit_1.
Axiom proof_of_reverse_alter_style3_safety_wit_1 : reverse_alter_style3_safety_wit_1.
Axiom proof_of_reverse_alter_style3_entail_wit_1 : reverse_alter_style3_entail_wit_1.
Axiom proof_of_reverse_alter_style3_entail_wit_2 : reverse_alter_style3_entail_wit_2.
Axiom proof_of_reverse_alter_style3_entail_wit_3 : reverse_alter_style3_entail_wit_3.
Axiom proof_of_reverse_alter_style3_entail_wit_4 : reverse_alter_style3_entail_wit_4.
Axiom proof_of_reverse_alter_style3_return_wit_1 : reverse_alter_style3_return_wit_1.
Axiom proof_of_append_safety_wit_1 : append_safety_wit_1.
Axiom proof_of_append_safety_wit_2 : append_safety_wit_2.
Axiom proof_of_append_entail_wit_1 : append_entail_wit_1.
Axiom proof_of_append_entail_wit_2 : append_entail_wit_2.
Axiom proof_of_append_entail_wit_3 : append_entail_wit_3.
Axiom proof_of_append_entail_wit_4 : append_entail_wit_4.
Axiom proof_of_append_return_wit_1 : append_return_wit_1.
Axiom proof_of_append_return_wit_2 : append_return_wit_2.
Axiom proof_of_append_long_safety_wit_1 : append_long_safety_wit_1.
Axiom proof_of_append_long_safety_wit_2 : append_long_safety_wit_2.
Axiom proof_of_append_long_safety_wit_3 : append_long_safety_wit_3.
Axiom proof_of_append_long_entail_wit_1 : append_long_entail_wit_1.
Axiom proof_of_append_long_entail_wit_2 : append_long_entail_wit_2.
Axiom proof_of_append_long_entail_wit_3 : append_long_entail_wit_3.
Axiom proof_of_append_long_entail_wit_4 : append_long_entail_wit_4.
Axiom proof_of_append_long_return_wit_1 : append_long_return_wit_1.
Axiom proof_of_append_long_return_wit_2 : append_long_return_wit_2.
Axiom proof_of_append_long_return_wit_3 : append_long_return_wit_3.
Axiom proof_of_append_2p_entail_wit_1 : append_2p_entail_wit_1.
Axiom proof_of_append_2p_entail_wit_2 : append_2p_entail_wit_2.
Axiom proof_of_append_2p_entail_wit_3 : append_2p_entail_wit_3.
Axiom proof_of_append_2p_return_wit_1 : append_2p_return_wit_1.

End VC_Correct.
