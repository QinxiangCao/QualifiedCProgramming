From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.mergeablelist.sll_project_lib.
Local Open Scope sac.
From SimpleC.EE.Applications_human.mergeablelist Require Import sll_project_strategy_goal.
From SimpleC.EE.Applications_human.mergeablelist Require Import sll_project_strategy_proof.

Module Specs.
Module sllb2array.
Definition default : naive_C_Rules.Spec ([ * struct "sllb";  *  * u32], u32)%ctype :=
  fun F =>
ALL (l: (@list Z)),
HoareFun ([ * struct "sllb";  *  * u32], u32)%ctype
  (fun '((_ as box), (_ as out_array)) =>
  (“ (((@Zlength Z) (l)) <= INT_MAX) ”
  &&  (sllb_sll box l )
  **  ((out_array) # Ptr  |->_)))
  (fun '((_ as box), (_ as out_array)) retval =>
  (EX (arr_ret: Z) ,
  (sllb_sll box l )
  **  ((out_array) # Ptr  |-> arr_ret)
  **  (UIntArray.full_shape arr_ret ((@Zlength Z) (l)) )))
  F.
End sllb2array.
Module sll2array.
Definition default : naive_C_Rules.Spec ([ * struct "sll";  *  * u32], u32)%ctype :=
  fun F =>
ALL (l: (@list Z)),
HoareFun ([ * struct "sll";  *  * u32], u32)%ctype
  (fun '((_ as head), (_ as out_array)) =>
  (“ (((@Zlength Z) (l)) <= INT_MAX) ”
  &&  (sll head l )
  **  ((out_array) # Ptr  |->_)))
  (fun '((_ as head), (_ as out_array)) retval =>
  (EX (arr_ret: Z) ,
  (sll head l )
  **  ((out_array) # Ptr  |-> arr_ret)
  **  (UIntArray.full_shape arr_ret ((@Zlength Z) (l)) )))
  F.
End sll2array.
Module new_uint_array.
Definition default : naive_C_Rules.Spec ([u32],  * u32)%ctype :=
  fun F =>
ALL (n0: Z),
HoareFun ([u32],  * u32)%ctype
  (fun n =>
  (“ (n = n0) ”
  &&  emp))
  (fun n retval =>
  ((UIntArray.undef_seg retval 0 n0 )))
  F.
End new_uint_array.
Module sll_length.
Definition default : naive_C_Rules.Spec ([ * struct "sll"], u32)%ctype :=
  fun F =>
ALL (l: (@list Z)),
HoareFun ([ * struct "sll"], u32)%ctype
  (fun head =>
  (“ (((@Zlength Z) (l)) <= INT_MAX) ”
  &&  (sll head l )))
  (fun head retval =>
  (“ (retval = ((@Zlength Z) (l))) ”
  &&  (sll head l )))
  F.
End sll_length.
Module app_list_box.
Definition default : naive_C_Rules.Spec ([ * struct "sllb";  * struct "sllb"],  * struct "sllb")%ctype :=
  fun F =>
ALL (l1: (@list Z)),
ALL (l2: (@list Z)),
HoareFun ([ * struct "sllb";  * struct "sllb"],  * struct "sllb")%ctype
  (fun '((_ as b1), (_ as b2)) =>
  ((sllb b1 l1 )
  **  (sllb b2 l2 )))
  (fun '((_ as b1), (_ as b2)) retval =>
  ((sllb retval ((@app Z) (l1) (l2)) )))
  F.
End app_list_box.
Module free_list_box.
Definition default : naive_C_Rules.Spec ([ * struct "sllb"], void)%ctype :=
  fun F =>
ALL (l: (@list Z)),
HoareFun ([ * struct "sllb"], void)%ctype
  (fun box =>
  ((sllb box l )))
  (fun box (_ : unit) =>
  (TT && emp ))
  F.
End free_list_box.
Module free_sllb.
Definition default : naive_C_Rules.Spec ([ * struct "sllb"], void)%ctype :=
  fun F =>
HoareFun ([ * struct "sllb"], void)%ctype
  (fun p =>
  (EX (x: Z)  (y: Z) ,
  ((&((p)  # "sllb" ->ₛ "head")) # Ptr  |-> x)
  **  ((&((p)  # "sllb" ->ₛ "ptail")) # Ptr  |-> y)))
  (fun p (_ : unit) =>
  (TT && emp ))
  F.
End free_sllb.
Module map_list_box.
Definition default : naive_C_Rules.Spec ([ * struct "sllb"; u32],  * struct "sllb")%ctype :=
  fun F =>
ALL (l: (@list Z)),
HoareFun ([ * struct "sllb"; u32],  * struct "sllb")%ctype
  (fun '((_ as box), (_ as x)) =>
  ((sllb_sll box l )))
  (fun '((_ as box), (_ as x)) retval =>
  ((sllb_sll retval (map_mult (x) (l)) )))
  F.
End map_list_box.
Module cons_list_box.
Definition default : naive_C_Rules.Spec ([u32;  * struct "sllb"],  * struct "sllb")%ctype :=
  fun F =>
ALL (l: (@list Z)),
ALL (pt: Z),
HoareFun ([u32;  * struct "sllb"],  * struct "sllb")%ctype
  (fun '((_ as data), (_ as box)) =>
(orp
  (“ (box <> 0) ”
  &&  “ (pt = &((box)  # "sllb" ->ₛ "head")) ”
  &&  “ (l = (@nil Z)) ”
  &&  ((&((box)  # "sllb" ->ₛ "ptail")) # Ptr  |-> pt)
  **  (sllbseg &((box)  # "sllb" ->ₛ "head") pt l )
  **  ((pt) # Ptr  |-> 0))
  (“ (box <> 0) ”
  &&  “ (pt <> &((box)  # "sllb" ->ₛ "head")) ”
  &&  “ (l <> (@nil Z)) ”
  &&  ((&((box)  # "sllb" ->ₛ "ptail")) # Ptr  |-> pt)
  **  (sllbseg &((box)  # "sllb" ->ₛ "head") pt l )
  **  ((pt) # Ptr  |-> 0))))
  (fun '((_ as data), (_ as box)) retval =>
  (EX (pt_new: Z) ,
  “ (retval <> 0) ”
  &&  ((&((retval)  # "sllb" ->ₛ "ptail")) # Ptr  |-> pt_new)
  **  (sllbseg &((retval)  # "sllb" ->ₛ "head") pt_new ((@cons Z) (data) (l)) )
  **  ((pt_new) # Ptr  |-> 0)))
  F.
End cons_list_box.
Module nil_list_box.
Definition default : naive_C_Rules.Spec ([],  * struct "sllb")%ctype :=
  fun F =>
HoareFun ([],  * struct "sllb")%ctype
  (fun _ =>
  (TT && emp ))
  (fun _ retval =>
  (“ (retval <> 0) ”
  &&  ((&((retval)  # "sllb" ->ₛ "head")) # Ptr  |-> 0)
  **  ((&((retval)  # "sllb" ->ₛ "ptail")) # Ptr  |-> &((retval)  # "sllb" ->ₛ "head"))))
  F.
End nil_list_box.
Module new_sllb.
Definition default : naive_C_Rules.Spec ([],  * struct "sllb")%ctype :=
  fun F =>
HoareFun ([],  * struct "sllb")%ctype
  (fun _ =>
  (TT && emp ))
  (fun _ retval =>
  (“ (retval <> 0) ”
  &&  ((&((retval)  # "sllb" ->ₛ "head")) # Ptr  |-> 0)
  **  ((&((retval)  # "sllb" ->ₛ "ptail")) # Ptr  |-> 0)))
  F.
End new_sllb.
Module map_list.
Definition default : naive_C_Rules.Spec ([ * struct "sll"; u32], void)%ctype :=
  fun F =>
ALL (l: (@list Z)),
HoareFun ([ * struct "sll"; u32], void)%ctype
  (fun '((_ as head), (_ as x)) =>
  ((sll head l )))
  (fun '((_ as head), (_ as x)) (_ : unit) =>
  ((sll head (map_mult (x) (l)) )))
  F.
End map_list.
Module free_list.
Definition default : naive_C_Rules.Spec ([ * struct "sll"], void)%ctype :=
  fun F =>
ALL (l: (@list Z)),
HoareFun ([ * struct "sll"], void)%ctype
  (fun head =>
  ((sll head l )))
  (fun head (_ : unit) =>
  (TT && emp ))
  F.
End free_list.
Module free_list_node.
Definition default : naive_C_Rules.Spec ([ * struct "sll"], void)%ctype :=
  fun F =>
HoareFun ([ * struct "sll"], void)%ctype
  (fun p =>
  (EX (d: Z)  (n: Z) ,
  ((&((p)  # "sll" ->ₛ "data")) # UInt  |-> d)
  **  ((&((p)  # "sll" ->ₛ "next")) # Ptr  |-> n)))
  (fun p (_ : unit) =>
  (TT && emp ))
  F.
End free_list_node.
Module cons_list.
Definition default : naive_C_Rules.Spec ([u32;  * struct "sll"],  * struct "sll")%ctype :=
  fun F =>
ALL (l: (@list Z)),
ALL (pt: Z),
HoareFun ([u32;  * struct "sll"],  * struct "sll")%ctype
  (fun '((_ as data), (_ as next)) =>
  ((sll_pt next pt l )))
  (fun '((_ as data), (_ as next)) retval =>
(orp
  (EX (pt_new: Z) ,
  “ (l <> (@nil Z)) ”
  &&  “ (pt_new = pt) ”
  &&  (sll_pt retval pt_new ((@cons Z) (data) (l)) ))
  (EX (pt_new_2: Z) ,
  “ (l = (@nil Z)) ”
  &&  “ (pt_new_2 = &((retval)  # "sll" ->ₛ "next")) ”
  &&  (sll_pt retval pt_new_2 ((@cons Z) (data) (l)) ))))
  F.
End cons_list.
Module new_list_node.
Definition default : naive_C_Rules.Spec ([],  * struct "sll")%ctype :=
  fun F =>
HoareFun ([],  * struct "sll")%ctype
  (fun _ =>
  (TT && emp ))
  (fun _ retval =>
  (“ (retval <> 0) ”
  &&  ((&((retval)  # "sll" ->ₛ "data")) # UInt  |-> 0)
  **  ((&((retval)  # "sll" ->ₛ "next")) # Ptr  |-> 0)))
  F.
End new_list_node.
Module nil_list.
Definition default : naive_C_Rules.Spec ([],  * struct "sll")%ctype :=
  fun F =>
HoareFun ([],  * struct "sll")%ctype
  (fun _ =>
  (TT && emp ))
  (fun _ retval =>
  ((sll retval (@nil Z) )))
  F.
End nil_list.
End Specs.

Module FnPtrSpec.
Module sllb2array.
Definition default : Assertion :=
  func_ptr_spec ( &( "sllb2array" ) ) Specs.sllb2array.default.
End sllb2array.
Module sll2array.
Definition default : Assertion :=
  func_ptr_spec ( &( "sll2array" ) ) Specs.sll2array.default.
End sll2array.
Module new_uint_array.
Definition default : Assertion :=
  func_ptr_spec ( &( "new_uint_array" ) ) Specs.new_uint_array.default.
End new_uint_array.
Module sll_length.
Definition default : Assertion :=
  func_ptr_spec ( &( "sll_length" ) ) Specs.sll_length.default.
End sll_length.
Module app_list_box.
Definition default : Assertion :=
  func_ptr_spec ( &( "app_list_box" ) ) Specs.app_list_box.default.
End app_list_box.
Module free_list_box.
Definition default : Assertion :=
  func_ptr_spec ( &( "free_list_box" ) ) Specs.free_list_box.default.
End free_list_box.
Module free_sllb.
Definition default : Assertion :=
  func_ptr_spec ( &( "free_sllb" ) ) Specs.free_sllb.default.
End free_sllb.
Module map_list_box.
Definition default : Assertion :=
  func_ptr_spec ( &( "map_list_box" ) ) Specs.map_list_box.default.
End map_list_box.
Module cons_list_box.
Definition default : Assertion :=
  func_ptr_spec ( &( "cons_list_box" ) ) Specs.cons_list_box.default.
End cons_list_box.
Module nil_list_box.
Definition default : Assertion :=
  func_ptr_spec ( &( "nil_list_box" ) ) Specs.nil_list_box.default.
End nil_list_box.
Module new_sllb.
Definition default : Assertion :=
  func_ptr_spec ( &( "new_sllb" ) ) Specs.new_sllb.default.
End new_sllb.
Module map_list.
Definition default : Assertion :=
  func_ptr_spec ( &( "map_list" ) ) Specs.map_list.default.
End map_list.
Module free_list.
Definition default : Assertion :=
  func_ptr_spec ( &( "free_list" ) ) Specs.free_list.default.
End free_list.
Module free_list_node.
Definition default : Assertion :=
  func_ptr_spec ( &( "free_list_node" ) ) Specs.free_list_node.default.
End free_list_node.
Module cons_list.
Definition default : Assertion :=
  func_ptr_spec ( &( "cons_list" ) ) Specs.cons_list.default.
End cons_list.
Module new_list_node.
Definition default : Assertion :=
  func_ptr_spec ( &( "new_list_node" ) ) Specs.new_list_node.default.
End new_list_node.
Module nil_list.
Definition default : Assertion :=
  func_ptr_spec ( &( "nil_list" ) ) Specs.nil_list.default.
End nil_list.
End FnPtrSpec.

(*----- Function nil_list -----*)

Definition nil_list_safety_wit_1 :=
  TT && emp 
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition nil_list_return_wit_1 :=
  TT && emp 
|--
  (sll 0 (@nil Z) )
.

(*----- Function cons_list -----*)

Definition cons_list_return_wit_1 :=
forall (l: (@list Z)) (pt: Z) (data: Z) (next: Z) (retval: Z)  (PreH1 : (retval <> 0)),
  ((&((retval)  # "sll" ->ₛ "data")) # UInt  |-> data)
  **  ((&((retval)  # "sll" ->ₛ "next")) # Ptr  |-> next)
  **  (sll_pt next pt l )
|--
  (EX (pt_new: Z) ,
  “ (l <> (@nil Z)) ”
  &&  “ (pt_new = pt) ”
  &&  (sll_pt retval pt_new ((@cons Z) (data) (l)) ))
  ||
  (EX (pt_new_2: Z) ,
  “ (l = (@nil Z)) ”
  &&  “ (pt_new_2 = &((retval)  # "sll" ->ₛ "next")) ”
  &&  (sll_pt retval pt_new_2 ((@cons Z) (data) (l)) ))
.

Definition cons_list_partial_solve_wit_1 :=
forall (l: (@list Z)) (pt: Z) (next: Z) ,
  (sll_pt next pt l )
|--
  (sll_pt next pt l )
.

(*----- Function free_list -----*)

Definition free_list_entail_wit_1 :=
forall (l: (@list Z)) (head: Z) ,
  (sll head l )
|--
  EX (l_rest: (@list Z)) ,
  (sll head l_rest )
.

Definition free_list_entail_wit_2 :=
forall (l_rest: (@list Z)) (head: Z) (l_rest_new: (@list Z)) (head_data: Z) (head_next: Z)  (PreH1 : (l_rest = ((@cons Z) (head_data) (l_rest_new)))) (PreH2 : (head <> 0)),
  (sll head_next l_rest_new )
|--
  EX (l_rest_2: (@list Z)) ,
  (sll head_next l_rest_2 )
.

Definition free_list_return_wit_1 :=
(
forall (l_rest: (@list Z)) (head: Z)  (PreH1 : (head = 0)),
  (sll head l_rest )
|--
  TT && emp 
) \/
(
forall (l_rest: (@list Z)) (head: Z)  (PreH1 : (head = 0)),
  (sll head l_rest )
|--
  TT && emp 
).

Definition free_list_return_wit_1_split_goal_spatial :=
forall (l_rest: (@list Z)) (head: Z)  (PreH1 : (head = 0)),
  (sll head l_rest )
|--
  TT && emp 
.

Definition free_list_partial_solve_wit_1 :=
forall (l_rest: (@list Z)) (head: Z)  (PreH1 : (head <> 0)),
  (sll head l_rest )
|--
  “ (head <> 0) ”
  &&  “ (head <> 0) ”
  &&  (sll head l_rest )
.

Definition free_list_partial_solve_wit_2 :=
forall (l_rest: (@list Z)) (head: Z) (l_rest_new: (@list Z)) (head_data: Z) (head_next: Z)  (PreH1 : (l_rest = ((@cons Z) (head_data) (l_rest_new)))) (PreH2 : (head <> 0)),
  ((&((head)  # "sll" ->ₛ "data")) # UInt  |-> head_data)
  **  ((&((head)  # "sll" ->ₛ "next")) # Ptr  |-> head_next)
  **  (sll head_next l_rest_new )
|--
  “ (l_rest = ((@cons Z) (head_data) (l_rest_new))) ”
  &&  “ (head <> 0) ”
  &&  ((&((head)  # "sll" ->ₛ "data")) # UInt  |-> head_data)
  **  ((&((head)  # "sll" ->ₛ "next")) # Ptr  |-> head_next)
  **  (sll head_next l_rest_new )
.

Definition free_list_which_implies_wit_1 :=
(
forall (l_rest: (@list Z)) (head: Z)  (PreH1 : (head <> 0)),
  (sll head l_rest )
|--
  EX (l_rest_new: (@list Z))  (head_data: Z)  (head_next: Z) ,
  “ (l_rest = ((@cons Z) (head_data) (l_rest_new))) ”
  &&  ((&((head)  # "sll" ->ₛ "data")) # UInt  |-> head_data)
  **  ((&((head)  # "sll" ->ₛ "next")) # Ptr  |-> head_next)
  **  (sll head_next l_rest_new )
) \/
(
forall (l_rest: (@list Z)) (head: Z)  (PreH1 : (head <> 0)),
  (sll head l_rest )
|--
  EX (l_rest_new: (@list Z))  (head_data: Z)  (head_next: Z) ,
  “ (l_rest = ((@cons Z) (head_data) (l_rest_new))) ”
  &&  ((&((head)  # "sll" ->ₛ "data")) # UInt  |-> head_data)
  **  ((&((head)  # "sll" ->ₛ "next")) # Ptr  |-> head_next)
  **  (sll head_next l_rest_new )
).

(*----- Function map_list -----*)

Definition map_list_safety_wit_1 :=
forall (l: (@list Z)) (head: Z) (x: Z) (l1: (@list Z)) (l2: (@list Z)) (p: Z)  (PreH1 : (l = ((@app Z) (l1) (l2)))),
  ((( &( "p" ) )) # Ptr  |-> p)
  **  (sllseg head p (map_mult (x) (l1)) )
  **  (sll p l2 )
  **  ((( &( "head" ) )) # Ptr  |-> head)
  **  ((( &( "x" ) )) # UInt  |-> x)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition map_list_entail_wit_1 :=
(
forall (l: (@list Z)) (head: Z) (x: Z) ,
  (sll head l )
|--
  EX (l1: (@list Z))  (l2: (@list Z)) ,
  “ (l = ((@app Z) (l1) (l2))) ”
  &&  (sllseg head head (map_mult (x) (l1)) )
  **  (sll head l2 )
) \/
(
forall (l: (@list Z)) (x: Z) ,
  TT && emp 
|--
  EX (l1: (@list Z)) ,
  “ ((map_mult (x) (l1)) = (@nil Z)) ”
  &&  “ (l = ((@app Z) (l1) (l))) ”
  &&  emp
).

Definition map_list_entail_wit_2 :=
(
forall (l: (@list Z)) (head: Z) (x: Z) (l1: (@list Z)) (l2: (@list Z)) (p: Z) (l2_new: (@list Z)) (p_data: Z) (p_next: Z)  (PreH1 : (l2 = ((@cons Z) (p_data) (l2_new)))) (PreH2 : (p <> 0)) (PreH3 : (l = ((@app Z) (l1) (l2)))),
  ((&((p)  # "sll" ->ₛ "data")) # UInt  |-> (unsigned_last_nbits ((x * p_data )) (32)))
  **  (sllseg head p (map_mult (x) (l1)) )
  **  ((&((p)  # "sll" ->ₛ "next")) # Ptr  |-> p_next)
  **  (sll p_next l2_new )
|--
  EX (l1_2: (@list Z))  (l2_2: (@list Z)) ,
  “ (l = ((@app Z) (l1_2) (l2_2))) ”
  &&  (sllseg head p_next (map_mult (x) (l1_2)) )
  **  (sll p_next l2_2 )
) \/
(
forall (l: (@list Z)) (head: Z) (x: Z) (l1: (@list Z)) (l2: (@list Z)) (p: Z) (l2_new: (@list Z)) (p_data: Z) (p_next: Z)  (PreH1 : ((unsigned_last_nbits ((x * p_data )) (32)) <= UINT_MAX)) (PreH2 : ((unsigned_last_nbits ((x * p_data )) (32)) >= 0)) (PreH3 : (l2 = ((@cons Z) (p_data) (l2_new)))) (PreH4 : (p <> 0)) (PreH5 : (l = ((@app Z) (l1) (l2)))),
  ((&((p)  # "sll" ->ₛ "data")) # UInt  |-> (unsigned_last_nbits ((x * p_data )) (32)))
  **  (sllseg head p (map_mult (x) (l1)) )
  **  ((&((p)  # "sll" ->ₛ "next")) # Ptr  |-> p_next)
|--
  EX (l1_2: (@list Z)) ,
  “ (l = ((@app Z) (l1_2) (l2_new))) ”
  &&  (sllseg head p_next (map_mult (x) (l1_2)) )
).

Definition map_list_return_wit_1 :=
(
forall (l: (@list Z)) (head: Z) (x: Z) (l1: (@list Z)) (l2: (@list Z)) (p: Z)  (PreH1 : (p = 0)) (PreH2 : (l = ((@app Z) (l1) (l2)))),
  (sllseg head p (map_mult (x) (l1)) )
  **  (sll p l2 )
|--
  (sll head (map_mult (x) (l)) )
) \/
(
forall (l: (@list Z)) (head: Z) (x: Z) (l1: (@list Z)) (l2: (@list Z)) (p: Z)  (PreH1 : (p = 0)) (PreH2 : (l = ((@app Z) (l1) (l2)))),
  (sllseg head p (map_mult (x) (l1)) )
  **  (sll p l2 )
|--
  (sll head (map_mult (x) (l)) )
).

Definition map_list_return_wit_1_split_goal_spatial :=
forall (l: (@list Z)) (head: Z) (x: Z) (l1: (@list Z)) (l2: (@list Z)) (p: Z)  (PreH1 : (p = 0)) (PreH2 : (l = ((@app Z) (l1) (l2)))),
  (sllseg head p (map_mult (x) (l1)) )
  **  (sll p l2 )
|--
  (sll head (map_mult (x) (l)) )
.

Definition map_list_partial_solve_wit_1 :=
forall (l: (@list Z)) (head: Z) (x: Z) (l1: (@list Z)) (l2: (@list Z)) (p: Z)  (PreH1 : (p <> 0)) (PreH2 : (l = ((@app Z) (l1) (l2)))),
  (sllseg head p (map_mult (x) (l1)) )
  **  (sll p l2 )
|--
  “ (l = ((@app Z) (l1) (l2))) ”
  &&  “ (p <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (l = ((@app Z) (l1) (l2))) ”
  &&  (sllseg head p (map_mult (x) (l1)) )
  **  (sll p l2 )
.

Definition map_list_which_implies_wit_1 :=
(
forall (l: (@list Z)) (l1: (@list Z)) (l2: (@list Z)) (x: Z) (p: Z) (head: Z)  (PreH1 : (l = ((@app Z) (l1) (l2)))) (PreH2 : (p <> 0)),
  (sllseg head p (map_mult (x) (l1)) )
  **  (sll p l2 )
|--
  EX (l2_new: (@list Z))  (p_data: Z)  (p_next: Z) ,
  “ (l2 = ((@cons Z) (p_data) (l2_new))) ”
  &&  ((&((p)  # "sll" ->ₛ "data")) # UInt  |-> p_data)
  **  (sllseg head p (map_mult (x) (l1)) )
  **  ((&((p)  # "sll" ->ₛ "next")) # Ptr  |-> p_next)
  **  (sll p_next l2_new )
) \/
(
forall (l: (@list Z)) (l1: (@list Z)) (l2: (@list Z)) (p: Z)  (PreH1 : (l = ((@app Z) (l1) (l2)))) (PreH2 : (p <> 0)),
  (sll p l2 )
|--
  EX (l2_new: (@list Z))  (p_data: Z)  (p_next: Z) ,
  “ (l2 = ((@cons Z) (p_data) (l2_new))) ”
  &&  ((&((p)  # "sll" ->ₛ "data")) # UInt  |-> p_data)
  **  ((&((p)  # "sll" ->ₛ "next")) # Ptr  |-> p_next)
  **  (sll p_next l2_new )
).

(*----- Function nil_list_box -----*)

Definition nil_list_box_return_wit_1 :=
forall (retval: Z) (retval_2: Z)  (PreH1 : (retval <> 0)),
  (sll retval_2 (@nil Z) )
  **  ((&((retval)  # "sllb" ->ₛ "head")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "sllb" ->ₛ "ptail")) # Ptr  |-> &((retval)  # "sllb" ->ₛ "head"))
|--
  “ (retval <> 0) ”
  &&  ((&((retval)  # "sllb" ->ₛ "head")) # Ptr  |-> 0)
  **  ((&((retval)  # "sllb" ->ₛ "ptail")) # Ptr  |-> &((retval)  # "sllb" ->ₛ "head"))
.

Definition nil_list_box_partial_solve_wit_1 :=
  TT && emp 
|--
  TT && emp 
.

Definition nil_list_box_partial_solve_wit_2 :=
forall (retval: Z)  (PreH1 : (retval <> 0)),
  ((&((retval)  # "sllb" ->ₛ "head")) # Ptr  |-> 0)
  **  ((&((retval)  # "sllb" ->ₛ "ptail")) # Ptr  |-> 0)
|--
  “ (retval <> 0) ”
  &&  ((&((retval)  # "sllb" ->ₛ "head")) # Ptr  |-> 0)
  **  ((&((retval)  # "sllb" ->ₛ "ptail")) # Ptr  |-> 0)
.

(*----- Function cons_list_box -----*)

Definition cons_list_box_safety_wit_1 :=
forall (l: (@list Z)) (pt: Z) (data: Z) (box: Z) (h: Z) (retval: Z) (pt_new: Z)  (PreH1 : ((@nil Z) <> (@nil Z))) (PreH2 : (pt_new = &((box)  # "sllb" ->ₛ "head"))) (PreH3 : (box <> 0)) (PreH4 : (pt = &((box)  # "sllb" ->ₛ "head"))) (PreH5 : (l = (@nil Z))),
  (sll_pt retval pt_new ((@cons Z) (data) ((@nil Z))) )
  **  ((( &( "box" ) )) # Ptr  |-> box)
  **  ((&((box)  # "sllb" ->ₛ "head")) # Ptr  |-> h)
  **  ((( &( "data" ) )) # UInt  |-> data)
  **  ((&((box)  # "sllb" ->ₛ "ptail")) # Ptr  |-> pt)
|--
  “ False ”
.

Definition cons_list_box_safety_wit_2 :=
forall (l: (@list Z)) (pt: Z) (data: Z) (box: Z) (h: Z) (retval: Z) (pt_new: Z)  (PreH1 : (l = (@nil Z))) (PreH2 : (pt_new = &((retval)  # "sll" ->ₛ "next"))) (PreH3 : (box <> 0)) (PreH4 : (pt <> &((box)  # "sllb" ->ₛ "head"))) (PreH5 : (l <> (@nil Z))),
  (sll_pt retval pt_new ((@cons Z) (data) (l)) )
  **  ((( &( "box" ) )) # Ptr  |-> box)
  **  ((&((box)  # "sllb" ->ₛ "head")) # Ptr  |-> h)
  **  ((( &( "data" ) )) # UInt  |-> data)
  **  ((&((box)  # "sllb" ->ₛ "ptail")) # Ptr  |-> pt)
|--
  “ False ”
.

Definition cons_list_box_safety_wit_3 :=
forall (l: (@list Z)) (pt: Z) (data: Z) (box: Z) (retval: Z) (pt_new: Z)  (PreH1 : (pt = &((box)  # "sllb" ->ₛ "head"))) (PreH2 : (l <> (@nil Z))) (PreH3 : (pt_new = pt)) (PreH4 : (box <> 0)) (PreH5 : (pt <> &((box)  # "sllb" ->ₛ "head"))) (PreH6 : (l <> (@nil Z))),
  (sll_pt retval pt_new ((@cons Z) (data) (l)) )
  **  ((( &( "box" ) )) # Ptr  |-> box)
  **  ((&((box)  # "sllb" ->ₛ "head")) # Ptr  |-> retval)
  **  ((( &( "data" ) )) # UInt  |-> data)
  **  ((&((box)  # "sllb" ->ₛ "ptail")) # Ptr  |-> pt)
|--
  “ False ”
.

Definition cons_list_box_safety_wit_4 :=
forall (l: (@list Z)) (pt: Z) (data: Z) (box: Z) (retval: Z) (pt_new: Z)  (PreH1 : (pt <> &((box)  # "sllb" ->ₛ "head"))) (PreH2 : ((@nil Z) = (@nil Z))) (PreH3 : (pt_new = &((retval)  # "sll" ->ₛ "next"))) (PreH4 : (box <> 0)) (PreH5 : (pt = &((box)  # "sllb" ->ₛ "head"))) (PreH6 : (l = (@nil Z))),
  (sll_pt retval pt_new ((@cons Z) (data) ((@nil Z))) )
  **  ((( &( "box" ) )) # Ptr  |-> box)
  **  ((&((box)  # "sllb" ->ₛ "head")) # Ptr  |-> retval)
  **  ((( &( "data" ) )) # UInt  |-> data)
  **  ((&((box)  # "sllb" ->ₛ "ptail")) # Ptr  |-> pt)
|--
  “ False ”
.

Definition cons_list_box_return_wit_1 :=
(
forall (l: (@list Z)) (pt: Z) (data: Z) (box: Z) (retval: Z) (pt_new: Z)  (PreH1 : (pt = &((box)  # "sllb" ->ₛ "head"))) (PreH2 : ((@nil Z) = (@nil Z))) (PreH3 : (pt_new = &((retval)  # "sll" ->ₛ "next"))) (PreH4 : (box <> 0)) (PreH5 : (pt = &((box)  # "sllb" ->ₛ "head"))) (PreH6 : (l = (@nil Z))),
  (sll_pt retval pt_new ((@cons Z) (data) ((@nil Z))) )
  **  ((&((box)  # "sllb" ->ₛ "head")) # Ptr  |-> retval)
  **  ((&((box)  # "sllb" ->ₛ "ptail")) # Ptr  |-> &((retval)  # "sll" ->ₛ "next"))
|--
  EX (pt_new_2: Z) ,
  “ (box <> 0) ”
  &&  ((&((box)  # "sllb" ->ₛ "ptail")) # Ptr  |-> pt_new_2)
  **  (sllbseg &((box)  # "sllb" ->ₛ "head") pt_new_2 ((@cons Z) (data) (l)) )
  **  ((pt_new_2) # Ptr  |-> 0)
) \/
(
forall (l: (@list Z)) (pt: Z) (data: Z) (box: Z) (retval: Z) (pt_new: Z)  (PreH1 : (pt = &((box)  # "sllb" ->ₛ "head"))) (PreH2 : (pt_new = &((retval)  # "sll" ->ₛ "next"))) (PreH3 : (box <> 0)) (PreH4 : (pt = &((box)  # "sllb" ->ₛ "head"))) (PreH5 : (l = (@nil Z))),
  (sll_pt retval pt_new ((@cons Z) (data) ((@nil Z))) )
  **  ((&((box)  # "sllb" ->ₛ "head")) # Ptr  |-> retval)
|--
  (sllbseg &((box)  # "sllb" ->ₛ "head") &((retval)  # "sll" ->ₛ "next") ((@cons Z) (data) (l)) )
  **  ((&((retval)  # "sll" ->ₛ "next")) # Ptr  |-> 0)
).

Definition cons_list_box_return_wit_1_split_goal_spatial :=
forall (l: (@list Z)) (pt: Z) (data: Z) (box: Z) (retval: Z) (pt_new: Z)  (PreH1 : (pt = &((box)  # "sllb" ->ₛ "head"))) (PreH2 : (pt_new = &((retval)  # "sll" ->ₛ "next"))) (PreH3 : (box <> 0)) (PreH4 : (pt = &((box)  # "sllb" ->ₛ "head"))) (PreH5 : (l = (@nil Z))),
  (sll_pt retval pt_new ((@cons Z) (data) ((@nil Z))) )
  **  ((&((box)  # "sllb" ->ₛ "head")) # Ptr  |-> retval)
|--
  (sllbseg &((box)  # "sllb" ->ₛ "head") &((retval)  # "sll" ->ₛ "next") ((@cons Z) (data) (l)) )
  **  ((&((retval)  # "sll" ->ₛ "next")) # Ptr  |-> 0)
.

Definition cons_list_box_return_wit_2 :=
(
forall (l: (@list Z)) (pt: Z) (data: Z) (box: Z) (retval: Z) (pt_new: Z)  (PreH1 : (pt <> &((box)  # "sllb" ->ₛ "head"))) (PreH2 : (l <> (@nil Z))) (PreH3 : (pt_new = pt)) (PreH4 : (box <> 0)) (PreH5 : (pt <> &((box)  # "sllb" ->ₛ "head"))) (PreH6 : (l <> (@nil Z))),
  (sll_pt retval pt_new ((@cons Z) (data) (l)) )
  **  ((&((box)  # "sllb" ->ₛ "head")) # Ptr  |-> retval)
  **  ((&((box)  # "sllb" ->ₛ "ptail")) # Ptr  |-> pt)
|--
  EX (pt_new_2: Z) ,
  “ (box <> 0) ”
  &&  ((&((box)  # "sllb" ->ₛ "ptail")) # Ptr  |-> pt_new_2)
  **  (sllbseg &((box)  # "sllb" ->ₛ "head") pt_new_2 ((@cons Z) (data) (l)) )
  **  ((pt_new_2) # Ptr  |-> 0)
) \/
(
forall (l: (@list Z)) (pt: Z) (data: Z) (box: Z) (retval: Z) (pt_new: Z)  (PreH1 : (pt <> &((box)  # "sllb" ->ₛ "head"))) (PreH2 : (l <> (@nil Z))) (PreH3 : (pt_new = pt)) (PreH4 : (box <> 0)) (PreH5 : (pt <> &((box)  # "sllb" ->ₛ "head"))) (PreH6 : (l <> (@nil Z))),
  (sll_pt retval pt_new ((@cons Z) (data) (l)) )
  **  ((&((box)  # "sllb" ->ₛ "head")) # Ptr  |-> retval)
|--
  (sllbseg &((box)  # "sllb" ->ₛ "head") pt ((@cons Z) (data) (l)) )
  **  ((pt) # Ptr  |-> 0)
).

Definition cons_list_box_return_wit_2_split_goal_spatial :=
forall (l: (@list Z)) (pt: Z) (data: Z) (box: Z) (retval: Z) (pt_new: Z)  (PreH1 : (pt <> &((box)  # "sllb" ->ₛ "head"))) (PreH2 : (l <> (@nil Z))) (PreH3 : (pt_new = pt)) (PreH4 : (box <> 0)) (PreH5 : (pt <> &((box)  # "sllb" ->ₛ "head"))) (PreH6 : (l <> (@nil Z))),
  (sll_pt retval pt_new ((@cons Z) (data) (l)) )
  **  ((&((box)  # "sllb" ->ₛ "head")) # Ptr  |-> retval)
|--
  (sllbseg &((box)  # "sllb" ->ₛ "head") pt ((@cons Z) (data) (l)) )
  **  ((pt) # Ptr  |-> 0)
.

Definition cons_list_box_partial_solve_wit_1 :=
forall (l: (@list Z)) (pt: Z) (box: Z)  (PreH1 : (box <> 0)) (PreH2 : (pt <> &((box)  # "sllb" ->ₛ "head"))) (PreH3 : (l <> (@nil Z))),
  ((&((box)  # "sllb" ->ₛ "ptail")) # Ptr  |-> pt)
  **  (sllbseg &((box)  # "sllb" ->ₛ "head") pt l )
  **  ((pt) # Ptr  |-> 0)
|--
  “ (box <> 0) ”
  &&  “ (pt <> &((box)  # "sllb" ->ₛ "head")) ”
  &&  “ (l <> (@nil Z)) ”
  &&  (sllbseg &((box)  # "sllb" ->ₛ "head") pt l )
  **  ((pt) # Ptr  |-> 0)
  **  ((&((box)  # "sllb" ->ₛ "ptail")) # Ptr  |-> pt)
.

Definition cons_list_box_partial_solve_wit_2 :=
forall (l: (@list Z)) (pt: Z) (box: Z)  (PreH1 : (box <> 0)) (PreH2 : (pt = &((box)  # "sllb" ->ₛ "head"))) (PreH3 : (l = (@nil Z))),
  ((&((box)  # "sllb" ->ₛ "ptail")) # Ptr  |-> pt)
  **  (sllbseg &((box)  # "sllb" ->ₛ "head") pt l )
  **  ((pt) # Ptr  |-> 0)
|--
  “ (box <> 0) ”
  &&  “ (pt = &((box)  # "sllb" ->ₛ "head")) ”
  &&  “ (l = (@nil Z)) ”
  &&  (sllbseg &((box)  # "sllb" ->ₛ "head") pt l )
  **  ((pt) # Ptr  |-> 0)
  **  ((&((box)  # "sllb" ->ₛ "ptail")) # Ptr  |-> pt)
.

Definition cons_list_box_partial_solve_wit_3 :=
forall (l: (@list Z)) (pt: Z) (box: Z) (h: Z)  (PreH1 : (box <> 0)) (PreH2 : (pt = &((box)  # "sllb" ->ₛ "head"))) (PreH3 : (l = (@nil Z))),
  ((&((box)  # "sllb" ->ₛ "head")) # Ptr  |-> h)
  **  (sll_pt h pt l )
  **  ((&((box)  # "sllb" ->ₛ "ptail")) # Ptr  |-> pt)
|--
  “ (box <> 0) ”
  &&  “ (pt = &((box)  # "sllb" ->ₛ "head")) ”
  &&  “ (l = (@nil Z)) ”
  &&  (sll_pt h &((box)  # "sllb" ->ₛ "head") (@nil Z) )
  **  ((&((box)  # "sllb" ->ₛ "head")) # Ptr  |-> h)
  **  ((&((box)  # "sllb" ->ₛ "ptail")) # Ptr  |-> pt)
.

Definition cons_list_box_partial_solve_wit_4 :=
forall (l: (@list Z)) (pt: Z) (box: Z) (h: Z)  (PreH1 : (box <> 0)) (PreH2 : (pt <> &((box)  # "sllb" ->ₛ "head"))) (PreH3 : (l <> (@nil Z))),
  ((&((box)  # "sllb" ->ₛ "head")) # Ptr  |-> h)
  **  (sll_pt h pt l )
  **  ((&((box)  # "sllb" ->ₛ "ptail")) # Ptr  |-> pt)
|--
  “ (box <> 0) ”
  &&  “ (pt <> &((box)  # "sllb" ->ₛ "head")) ”
  &&  “ (l <> (@nil Z)) ”
  &&  (sll_pt h pt l )
  **  ((&((box)  # "sllb" ->ₛ "head")) # Ptr  |-> h)
  **  ((&((box)  # "sllb" ->ₛ "ptail")) # Ptr  |-> pt)
.

Definition cons_list_box_which_implies_wit_1 :=
(
forall (l: (@list Z)) (pt: Z) (box: Z) ,
  (sllbseg &((box)  # "sllb" ->ₛ "head") pt l )
  **  ((pt) # Ptr  |-> 0)
|--
  EX (h: Z) ,
  ((&((box)  # "sllb" ->ₛ "head")) # Ptr  |-> h)
  **  (sll_pt h pt l )
) \/
(
forall (l: (@list Z)) (pt: Z) (box: Z) ,
  (sllbseg &((box)  # "sllb" ->ₛ "head") pt l )
  **  ((pt) # Ptr  |-> 0)
|--
  EX (h: Z) ,
  ((&((box)  # "sllb" ->ₛ "head")) # Ptr  |-> h)
  **  (sll_pt h pt l )
).

(*----- Function map_list_box -----*)

Definition map_list_box_return_wit_1 :=
forall (l: (@list Z)) (box: Z) (x: Z) (h: Z)  (PreH1 : (box <> 0)),
  (sll h (map_mult (x) (l)) )
  **  ((&((box)  # "sllb" ->ₛ "head")) # Ptr  |-> h)
  **  ((&((box)  # "sllb" ->ₛ "ptail")) # Ptr  |-> 0)
|--
  (sllb_sll box (map_mult (x) (l)) )
.

Definition map_list_box_partial_solve_wit_1 :=
forall (l: (@list Z)) (box: Z) ,
  (sllb_sll box l )
|--
  (sllb_sll box l )
.

Definition map_list_box_partial_solve_wit_2 :=
forall (l: (@list Z)) (box: Z) (h: Z)  (PreH1 : (box <> 0)),
  ((&((box)  # "sllb" ->ₛ "head")) # Ptr  |-> h)
  **  ((&((box)  # "sllb" ->ₛ "ptail")) # Ptr  |-> 0)
  **  (sll h l )
|--
  “ (box <> 0) ”
  &&  (sll h l )
  **  ((&((box)  # "sllb" ->ₛ "head")) # Ptr  |-> h)
  **  ((&((box)  # "sllb" ->ₛ "ptail")) # Ptr  |-> 0)
.

Definition map_list_box_which_implies_wit_1 :=
forall (l: (@list Z)) (box: Z) ,
  (sllb_sll box l )
|--
  EX (h: Z) ,
  “ (box <> 0) ”
  &&  ((&((box)  # "sllb" ->ₛ "head")) # Ptr  |-> h)
  **  ((&((box)  # "sllb" ->ₛ "ptail")) # Ptr  |-> 0)
  **  (sll h l )
.

(*----- Function free_list_box -----*)

Definition free_list_box_return_wit_1 :=
  TT && emp 
|--
  TT && emp 
.

Definition free_list_box_partial_solve_wit_1 :=
forall (l: (@list Z)) (box: Z) ,
  (sllb box l )
|--
  (sllb box l )
.

Definition free_list_box_partial_solve_wit_2 :=
forall (l: (@list Z)) (box: Z) (h: Z) (pt: Z) ,
  ((&((box)  # "sllb" ->ₛ "head")) # Ptr  |-> h)
  **  ((&((box)  # "sllb" ->ₛ "ptail")) # Ptr  |-> pt)
  **  (sll h l )
|--
  (sll h l )
  **  ((&((box)  # "sllb" ->ₛ "head")) # Ptr  |-> h)
  **  ((&((box)  # "sllb" ->ₛ "ptail")) # Ptr  |-> pt)
.

Definition free_list_box_partial_solve_wit_3 :=
forall (box: Z) (h: Z) (pt: Z) ,
  ((&((box)  # "sllb" ->ₛ "head")) # Ptr  |-> h)
  **  ((&((box)  # "sllb" ->ₛ "ptail")) # Ptr  |-> pt)
|--
  ((&((box)  # "sllb" ->ₛ "head")) # Ptr  |-> h)
  **  ((&((box)  # "sllb" ->ₛ "ptail")) # Ptr  |-> pt)
.

Definition free_list_box_which_implies_wit_1 :=
forall (l: (@list Z)) (box: Z) ,
  (sllb box l )
|--
  EX (h: Z)  (pt: Z) ,
  ((&((box)  # "sllb" ->ₛ "head")) # Ptr  |-> h)
  **  ((&((box)  # "sllb" ->ₛ "ptail")) # Ptr  |-> pt)
  **  (sll h l )
.

(*----- Function app_list_box -----*)

Definition app_list_box_safety_wit_1 :=
forall (l1: (@list Z)) (l2: (@list Z)) (b1: Z) (b2: Z) (pt1: Z) (h2: Z) (pt2: Z)  (PreH1 : (b1 <> 0)) (PreH2 : (b2 <> 0)),
  ((( &( "pt2" ) )) # Ptr  |-> pt2)
  **  ((( &( "h2" ) )) # Ptr  |-> h2)
  **  ((( &( "b1" ) )) # Ptr  |-> b1)
  **  ((( &( "b2" ) )) # Ptr  |-> b2)
  **  ((&((b1)  # "sllb" ->ₛ "ptail")) # Ptr  |-> pt1)
  **  (sllbseg &((b1)  # "sllb" ->ₛ "head") pt1 l1 )
  **  ((pt1) # Ptr  |-> h2)
  **  ((&((b2)  # "sllb" ->ₛ "head")) # Ptr  |-> h2)
  **  ((&((b2)  # "sllb" ->ₛ "ptail")) # Ptr  |-> pt2)
  **  (sll_pt h2 pt2 l2 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition app_list_box_return_wit_1 :=
(
forall (l1: (@list Z)) (l2: (@list Z)) (b1: Z) (b2: Z) (pt1: Z) (h2: Z) (pt2: Z)  (PreH1 : (h2 <> 0)) (PreH2 : (b1 <> 0)) (PreH3 : (b2 <> 0)),
  ((&((b1)  # "sllb" ->ₛ "ptail")) # Ptr  |-> pt2)
  **  (sllbseg &((b1)  # "sllb" ->ₛ "head") pt1 l1 )
  **  ((pt1) # Ptr  |-> h2)
  **  (sll_pt h2 pt2 l2 )
|--
  (sllb b1 ((@app Z) (l1) (l2)) )
) \/
(
forall (l1: (@list Z)) (l2: (@list Z)) (b1: Z) (b2: Z) (pt1: Z) (h2: Z) (pt2: Z)  (PreH1 : (h2 <> 0)) (PreH2 : (b1 <> 0)) (PreH3 : (b2 <> 0)),
  ((&((b1)  # "sllb" ->ₛ "ptail")) # Ptr  |-> pt2)
  **  (sllbseg &((b1)  # "sllb" ->ₛ "head") pt1 l1 )
  **  ((pt1) # Ptr  |-> h2)
  **  (sll_pt h2 pt2 l2 )
|--
  (sllb b1 ((@app Z) (l1) (l2)) )
).

Definition app_list_box_return_wit_1_split_goal_spatial :=
forall (l1: (@list Z)) (l2: (@list Z)) (b1: Z) (b2: Z) (pt1: Z) (h2: Z) (pt2: Z)  (PreH1 : (h2 <> 0)) (PreH2 : (b1 <> 0)) (PreH3 : (b2 <> 0)),
  ((&((b1)  # "sllb" ->ₛ "ptail")) # Ptr  |-> pt2)
  **  (sllbseg &((b1)  # "sllb" ->ₛ "head") pt1 l1 )
  **  ((pt1) # Ptr  |-> h2)
  **  (sll_pt h2 pt2 l2 )
|--
  (sllb b1 ((@app Z) (l1) (l2)) )
.

Definition app_list_box_return_wit_2 :=
(
forall (l1: (@list Z)) (l2: (@list Z)) (b1: Z) (b2: Z) (pt1: Z) (h2: Z) (pt2: Z)  (PreH1 : (h2 = 0)) (PreH2 : (b1 <> 0)) (PreH3 : (b2 <> 0)),
  ((&((b1)  # "sllb" ->ₛ "ptail")) # Ptr  |-> pt1)
  **  (sllbseg &((b1)  # "sllb" ->ₛ "head") pt1 l1 )
  **  ((pt1) # Ptr  |-> h2)
  **  (sll_pt h2 pt2 l2 )
|--
  (sllb b1 ((@app Z) (l1) (l2)) )
) \/
(
forall (l1: (@list Z)) (l2: (@list Z)) (b1: Z) (b2: Z) (pt1: Z) (h2: Z) (pt2: Z)  (PreH1 : (h2 = 0)) (PreH2 : (b1 <> 0)) (PreH3 : (b2 <> 0)),
  ((&((b1)  # "sllb" ->ₛ "ptail")) # Ptr  |-> pt1)
  **  (sllbseg &((b1)  # "sllb" ->ₛ "head") pt1 l1 )
  **  ((pt1) # Ptr  |-> h2)
  **  (sll_pt h2 pt2 l2 )
|--
  (sllb b1 ((@app Z) (l1) (l2)) )
).

Definition app_list_box_return_wit_2_split_goal_spatial :=
forall (l1: (@list Z)) (l2: (@list Z)) (b1: Z) (b2: Z) (pt1: Z) (h2: Z) (pt2: Z)  (PreH1 : (h2 = 0)) (PreH2 : (b1 <> 0)) (PreH3 : (b2 <> 0)),
  ((&((b1)  # "sllb" ->ₛ "ptail")) # Ptr  |-> pt1)
  **  (sllbseg &((b1)  # "sllb" ->ₛ "head") pt1 l1 )
  **  ((pt1) # Ptr  |-> h2)
  **  (sll_pt h2 pt2 l2 )
|--
  (sllb b1 ((@app Z) (l1) (l2)) )
.

Definition app_list_box_partial_solve_wit_1 :=
forall (l1: (@list Z)) (l2: (@list Z)) (b1: Z) (b2: Z) ,
  (sllb b1 l1 )
  **  (sllb b2 l2 )
|--
  (sllb b1 l1 )
  **  (sllb b2 l2 )
.

Definition app_list_box_partial_solve_wit_2 :=
forall (l1: (@list Z)) (l2: (@list Z)) (b1: Z) (b2: Z) (pt1: Z) (h2: Z) (pt2: Z)  (PreH1 : (h2 <> 0)) (PreH2 : (b1 <> 0)) (PreH3 : (b2 <> 0)),
  ((&((b1)  # "sllb" ->ₛ "ptail")) # Ptr  |-> pt2)
  **  (sllbseg &((b1)  # "sllb" ->ₛ "head") pt1 l1 )
  **  ((pt1) # Ptr  |-> h2)
  **  ((&((b2)  # "sllb" ->ₛ "head")) # Ptr  |-> h2)
  **  ((&((b2)  # "sllb" ->ₛ "ptail")) # Ptr  |-> pt2)
  **  (sll_pt h2 pt2 l2 )
|--
  “ (h2 <> 0) ”
  &&  “ (b1 <> 0) ”
  &&  “ (b2 <> 0) ”
  &&  ((&((b2)  # "sllb" ->ₛ "head")) # Ptr  |-> h2)
  **  ((&((b2)  # "sllb" ->ₛ "ptail")) # Ptr  |-> pt2)
  **  ((&((b1)  # "sllb" ->ₛ "ptail")) # Ptr  |-> pt2)
  **  (sllbseg &((b1)  # "sllb" ->ₛ "head") pt1 l1 )
  **  ((pt1) # Ptr  |-> h2)
  **  (sll_pt h2 pt2 l2 )
.

Definition app_list_box_partial_solve_wit_3 :=
forall (l1: (@list Z)) (l2: (@list Z)) (b1: Z) (b2: Z) (pt1: Z) (h2: Z) (pt2: Z)  (PreH1 : (h2 = 0)) (PreH2 : (b1 <> 0)) (PreH3 : (b2 <> 0)),
  ((&((b1)  # "sllb" ->ₛ "ptail")) # Ptr  |-> pt1)
  **  (sllbseg &((b1)  # "sllb" ->ₛ "head") pt1 l1 )
  **  ((pt1) # Ptr  |-> h2)
  **  ((&((b2)  # "sllb" ->ₛ "head")) # Ptr  |-> h2)
  **  ((&((b2)  # "sllb" ->ₛ "ptail")) # Ptr  |-> pt2)
  **  (sll_pt h2 pt2 l2 )
|--
  “ (h2 = 0) ”
  &&  “ (b1 <> 0) ”
  &&  “ (b2 <> 0) ”
  &&  ((&((b2)  # "sllb" ->ₛ "head")) # Ptr  |-> h2)
  **  ((&((b2)  # "sllb" ->ₛ "ptail")) # Ptr  |-> pt2)
  **  ((&((b1)  # "sllb" ->ₛ "ptail")) # Ptr  |-> pt1)
  **  (sllbseg &((b1)  # "sllb" ->ₛ "head") pt1 l1 )
  **  ((pt1) # Ptr  |-> h2)
  **  (sll_pt h2 pt2 l2 )
.

Definition app_list_box_which_implies_wit_1 :=
(
forall (l1: (@list Z)) (l2: (@list Z)) (b1: Z) (b2: Z) ,
  (sllb b1 l1 )
  **  (sllb b2 l2 )
|--
  EX (pt1: Z)  (h2: Z)  (pt2: Z) ,
  “ (b1 <> 0) ”
  &&  “ (b2 <> 0) ”
  &&  ((&((b1)  # "sllb" ->ₛ "ptail")) # Ptr  |-> pt1)
  **  (sllbseg &((b1)  # "sllb" ->ₛ "head") pt1 l1 )
  **  ((pt1) # Ptr  |-> 0)
  **  ((&((b2)  # "sllb" ->ₛ "head")) # Ptr  |-> h2)
  **  ((&((b2)  # "sllb" ->ₛ "ptail")) # Ptr  |-> pt2)
  **  (sll_pt h2 pt2 l2 )
) \/
(
forall (l1: (@list Z)) (l2: (@list Z)) (b1: Z) (b2: Z) (h: Z) (pt: Z) (h_2: Z) (pt_2: Z)  (PreH1 : (b2 <> 0)) (PreH2 : (b1 <> 0)),
  (sll h_2 l2 )
  **  (sll h l1 )
  **  ((&((b1)  # "sllb" ->ₛ "head")) # Ptr  |-> h)
|--
  (sllbseg &((b1)  # "sllb" ->ₛ "head") pt l1 )
  **  ((pt) # Ptr  |-> 0)
  **  (sll_pt h_2 pt_2 l2 )
).

Definition app_list_box_which_implies_wit_1_split_goal_spatial :=
forall (l1: (@list Z)) (l2: (@list Z)) (b1: Z) (b2: Z) (h: Z) (pt: Z) (h_2: Z) (pt_2: Z)  (PreH1 : (b2 <> 0)) (PreH2 : (b1 <> 0)),
  (sll h_2 l2 )
  **  (sll h l1 )
  **  ((&((b1)  # "sllb" ->ₛ "head")) # Ptr  |-> h)
|--
  (sllbseg &((b1)  # "sllb" ->ₛ "head") pt l1 )
  **  ((pt) # Ptr  |-> 0)
  **  (sll_pt h_2 pt_2 l2 )
.

(*----- Function sll_length -----*)

Definition sll_length_safety_wit_1 :=
forall (l: (@list Z)) (head: Z)  (PreH1 : (((@Zlength Z) (l)) <= INT_MAX)),
  ((( &( "len" ) )) # UInt  |->_)
  **  ((( &( "head" ) )) # Ptr  |-> head)
  **  (sll head l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition sll_length_safety_wit_2 :=
forall (l: (@list Z)) (head: Z) (l1: (@list Z)) (l2: (@list Z)) (len: Z) (head_2: Z) (l3: (@list Z)) (head_data: Z) (head_next: Z)  (PreH1 : (l2 = ((@cons Z) (head_data) (l3)))) (PreH2 : (l = ((@app Z) (l1) (l2)))) (PreH3 : (len = ((@Zlength Z) (l1)))) (PreH4 : (((@Zlength Z) (l)) <= INT_MAX)) (PreH5 : (head_2 <> 0)),
  ((( &( "head" ) )) # Ptr  |-> head_2)
  **  ((&((head_2)  # "sll" ->ₛ "data")) # UInt  |-> head_data)
  **  ((&((head_2)  # "sll" ->ₛ "next")) # Ptr  |-> head_next)
  **  (sll head_next l3 )
  **  ((( &( "len" ) )) # UInt  |-> len)
  **  (sllseg head head_2 l1 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sll_length_entail_wit_1 :=
(
forall (l: (@list Z)) (head: Z)  (PreH1 : (((@Zlength Z) (l)) <= INT_MAX)),
  (sll head l )
|--
  EX (l1: (@list Z))  (l2: (@list Z)) ,
  “ (l = ((@app Z) (l1) (l2))) ”
  &&  “ (0 = ((@Zlength Z) (l1))) ”
  &&  “ (((@Zlength Z) (l)) <= INT_MAX) ”
  &&  (sllseg head head l1 )
  **  (sll head l2 )
) \/
(
forall (l: (@list Z))  (PreH1 : (((@Zlength Z) (l)) <= INT_MAX)),
  TT && emp 
|--
  “ (0 = ((@Zlength Z) ((@nil Z)))) ”
  &&  emp
).

Definition sll_length_entail_wit_1_split_goal_1 :=
forall (l: (@list Z))  (PreH1 : (((@Zlength Z) (l)) <= INT_MAX)),
  (0 = ((@Zlength Z) ((@nil Z))))
.

Definition sll_length_entail_wit_2 :=
(
forall (l: (@list Z)) (head: Z) (l1: (@list Z)) (l2: (@list Z)) (len: Z) (head_2: Z) (l3: (@list Z)) (head_data: Z) (head_next: Z)  (PreH1 : (l2 = ((@cons Z) (head_data) (l3)))) (PreH2 : (l = ((@app Z) (l1) (l2)))) (PreH3 : (len = ((@Zlength Z) (l1)))) (PreH4 : (((@Zlength Z) (l)) <= INT_MAX)) (PreH5 : (head_2 <> 0)),
  ((&((head_2)  # "sll" ->ₛ "data")) # UInt  |-> head_data)
  **  ((&((head_2)  # "sll" ->ₛ "next")) # Ptr  |-> head_next)
  **  (sll head_next l3 )
  **  (sllseg head head_2 l1 )
|--
  EX (l1_2: (@list Z))  (l2_2: (@list Z)) ,
  “ (l = ((@app Z) (l1_2) (l2_2))) ”
  &&  “ ((unsigned_last_nbits ((len + 1 )) (32)) = ((@Zlength Z) (l1_2))) ”
  &&  “ (((@Zlength Z) (l)) <= INT_MAX) ”
  &&  (sllseg head head_next l1_2 )
  **  (sll head_next l2_2 )
) \/
(
forall (l: (@list Z)) (head: Z) (l1: (@list Z)) (l2: (@list Z)) (len: Z) (head_2: Z) (l3: (@list Z)) (head_data: Z) (head_next: Z)  (PreH1 : (head_data <= UINT_MAX)) (PreH2 : (head_data >= 0)) (PreH3 : (l2 = ((@cons Z) (head_data) (l3)))) (PreH4 : (l = ((@app Z) (l1) (l2)))) (PreH5 : (len = ((@Zlength Z) (l1)))) (PreH6 : (((@Zlength Z) (l)) <= INT_MAX)) (PreH7 : (head_2 <> 0)),
  ((&((head_2)  # "sll" ->ₛ "data")) # UInt  |-> head_data)
  **  ((&((head_2)  # "sll" ->ₛ "next")) # Ptr  |-> head_next)
  **  (sllseg head head_2 l1 )
|--
  EX (l1_2: (@list Z)) ,
  “ (l = ((@app Z) (l1_2) (l3))) ”
  &&  “ ((unsigned_last_nbits ((len + 1 )) (32)) = ((@Zlength Z) (l1_2))) ”
  &&  “ (((@Zlength Z) (l)) <= INT_MAX) ”
  &&  (sllseg head head_next l1_2 )
).

Definition sll_length_return_wit_1 :=
(
forall (l: (@list Z)) (head: Z) (l1: (@list Z)) (l2: (@list Z)) (len: Z) (head_2: Z)  (PreH1 : (l = ((@app Z) (l1) (l2)))) (PreH2 : (len = ((@Zlength Z) (l1)))) (PreH3 : (((@Zlength Z) (l)) <= INT_MAX)) (PreH4 : (head_2 = 0)),
  (sllseg head head_2 l1 )
  **  (sll head_2 l2 )
|--
  “ (len = ((@Zlength Z) (l))) ”
  &&  (sll head l )
) \/
(
forall (l: (@list Z)) (head: Z) (l1: (@list Z)) (l2: (@list Z)) (len: Z) (head_2: Z)  (PreH1 : (l = ((@app Z) (l1) (l2)))) (PreH2 : (len = ((@Zlength Z) (l1)))) (PreH3 : (((@Zlength Z) (l)) <= INT_MAX)) (PreH4 : (head_2 = 0)),
  (sllseg head head_2 l1 )
  **  (sll head_2 l2 )
|--
  “ (len = ((@Zlength Z) (l))) ”
  &&  (sll head l )
).

Definition sll_length_return_wit_1_split_goal_1 :=
forall (l: (@list Z)) (head: Z) (l1: (@list Z)) (l2: (@list Z)) (len: Z) (head_2: Z)  (PreH1 : (l = ((@app Z) (l1) (l2)))) (PreH2 : (len = ((@Zlength Z) (l1)))) (PreH3 : (((@Zlength Z) (l)) <= INT_MAX)) (PreH4 : (head_2 = 0)),
  (sllseg head head_2 l1 )
  **  (sll head_2 l2 )
|--
  “ (len = ((@Zlength Z) (l))) ”
.

Definition sll_length_return_wit_1_split_goal_spatial :=
forall (l: (@list Z)) (head: Z) (l1: (@list Z)) (l2: (@list Z)) (len: Z) (head_2: Z)  (PreH1 : (l = ((@app Z) (l1) (l2)))) (PreH2 : (len = ((@Zlength Z) (l1)))) (PreH3 : (((@Zlength Z) (l)) <= INT_MAX)) (PreH4 : (head_2 = 0)),
  (sllseg head head_2 l1 )
  **  (sll head_2 l2 )
|--
  (sll head l )
.

Definition sll_length_partial_solve_wit_1 :=
forall (l: (@list Z)) (head: Z) (l1: (@list Z)) (l2: (@list Z)) (len: Z) (head_2: Z)  (PreH1 : (l = ((@app Z) (l1) (l2)))) (PreH2 : (len = ((@Zlength Z) (l1)))) (PreH3 : (((@Zlength Z) (l)) <= INT_MAX)) (PreH4 : (head_2 <> 0)),
  (sllseg head head_2 l1 )
  **  (sll head_2 l2 )
|--
  “ (head_2 <> 0) ”
  &&  “ (l = ((@app Z) (l1) (l2))) ”
  &&  “ (len = ((@Zlength Z) (l1))) ”
  &&  “ (((@Zlength Z) (l)) <= INT_MAX) ”
  &&  “ (head_2 <> 0) ”
  &&  (sll head_2 l2 )
  **  (sllseg head head_2 l1 )
.

Definition sll_length_which_implies_wit_1 :=
(
forall (l2: (@list Z)) (head: Z)  (PreH1 : (head <> 0)),
  (sll head l2 )
|--
  EX (l3: (@list Z))  (head_data: Z)  (head_next: Z) ,
  “ (l2 = ((@cons Z) (head_data) (l3))) ”
  &&  ((&((head)  # "sll" ->ₛ "data")) # UInt  |-> head_data)
  **  ((&((head)  # "sll" ->ₛ "next")) # Ptr  |-> head_next)
  **  (sll head_next l3 )
) \/
(
forall (l2: (@list Z)) (head: Z)  (PreH1 : (head <> 0)),
  (sll head l2 )
|--
  EX (l3: (@list Z))  (head_data: Z)  (head_next: Z) ,
  “ (l2 = ((@cons Z) (head_data) (l3))) ”
  &&  ((&((head)  # "sll" ->ₛ "data")) # UInt  |-> head_data)
  **  ((&((head)  # "sll" ->ₛ "next")) # Ptr  |-> head_next)
  **  (sll head_next l3 )
).

(*----- Function sll2array -----*)

Definition sll2array_safety_wit_1 :=
forall (l: (@list Z)) (head: Z) (out_array: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval = ((@Zlength Z) (l)))) (PreH2 : (((@Zlength Z) (l)) <= INT_MAX)),
  ((( &( "i" ) )) # UInt  |->_)
  **  (UIntArray.undef_seg retval_2 0 retval )
  **  ((( &( "arr" ) )) # Ptr  |-> retval_2)
  **  (sll head l )
  **  ((( &( "len" ) )) # UInt  |-> retval)
  **  ((( &( "head" ) )) # Ptr  |-> head)
  **  ((( &( "out_array" ) )) # Ptr  |-> out_array)
  **  ((out_array) # Ptr  |->_)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition sll2array_safety_wit_2 :=
forall (l: (@list Z)) (head: Z) (out_array: Z) (retval: Z) (l1: (@list Z)) (l2: (@list Z)) (i: Z) (len: Z) (p: Z) (arr: Z) (l3: (@list Z)) (p_data: Z) (p_next: Z)  (PreH1 : (l2 = ((@cons Z) (p_data) (l3)))) (PreH2 : (i < len)) (PreH3 : (l = ((@app Z) (l1) (l2)))) (PreH4 : (i = ((@Zlength Z) (l1)))) (PreH5 : (len = ((@Zlength Z) (l)))) (PreH6 : (0 <= i)) (PreH7 : (i <= len)) (PreH8 : (retval = ((@Zlength Z) (l)))) (PreH9 : (((@Zlength Z) (l)) <= INT_MAX)) (PreH10 : (p <> 0)),
  (UIntArray.seg_shape arr 0 (i + 1 ) )
  **  (UIntArray.undef_seg arr (i + 1 ) len )
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((&((p)  # "sll" ->ₛ "data")) # UInt  |-> p_data)
  **  ((( &( "i" ) )) # UInt  |-> i)
  **  ((( &( "len" ) )) # UInt  |-> len)
  **  ((&((p)  # "sll" ->ₛ "next")) # Ptr  |-> p_next)
  **  (sll p_next l3 )
  **  (sllseg head p l1 )
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "head" ) )) # Ptr  |-> head)
  **  ((( &( "out_array" ) )) # Ptr  |-> out_array)
  **  ((out_array) # Ptr  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sll2array_entail_wit_1 :=
(
forall (l: (@list Z)) (head: Z) (out_array: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval = ((@Zlength Z) (l)))) (PreH2 : (((@Zlength Z) (l)) <= INT_MAX)),
  (UIntArray.undef_seg retval_2 0 retval )
  **  (sll head l )
  **  ((out_array) # Ptr  |->_)
|--
  EX (l1: (@list Z))  (l2: (@list Z)) ,
  “ (l = ((@app Z) (l1) (l2))) ”
  &&  “ (0 = ((@Zlength Z) (l1))) ”
  &&  “ (retval = ((@Zlength Z) (l))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval = ((@Zlength Z) (l))) ”
  &&  “ (((@Zlength Z) (l)) <= INT_MAX) ”
  &&  (sllseg head head l1 )
  **  (sll head l2 )
  **  (UIntArray.seg_shape retval_2 0 0 )
  **  (UIntArray.undef_seg retval_2 0 retval )
  **  ((out_array) # Ptr  |->_)
) \/
(
forall (l: (@list Z)) (retval: Z)  (PreH1 : (retval = ((@Zlength Z) (l)))) (PreH2 : (((@Zlength Z) (l)) <= INT_MAX)),
  TT && emp 
|--
  “ (0 <= retval) ”
  &&  “ (0 = ((@Zlength Z) ((@nil Z)))) ”
  &&  emp
).

Definition sll2array_entail_wit_1_split_goal_1 :=
forall (l: (@list Z)) (retval: Z)  (PreH1 : (retval = ((@Zlength Z) (l)))) (PreH2 : (((@Zlength Z) (l)) <= INT_MAX)),
  (0 <= retval)
.

Definition sll2array_entail_wit_1_split_goal_2 :=
forall (l: (@list Z)) (retval: Z)  (PreH1 : (retval = ((@Zlength Z) (l)))) (PreH2 : (((@Zlength Z) (l)) <= INT_MAX)),
  (0 = ((@Zlength Z) ((@nil Z))))
.

Definition sll2array_entail_wit_2 :=
(
forall (l: (@list Z)) (head: Z) (out_array: Z) (retval: Z) (l1: (@list Z)) (l2: (@list Z)) (i: Z) (len: Z) (p: Z) (arr: Z) (l3: (@list Z)) (p_data: Z) (p_next: Z)  (PreH1 : (l2 = ((@cons Z) (p_data) (l3)))) (PreH2 : (i < len)) (PreH3 : (l = ((@app Z) (l1) (l2)))) (PreH4 : (i = ((@Zlength Z) (l1)))) (PreH5 : (len = ((@Zlength Z) (l)))) (PreH6 : (0 <= i)) (PreH7 : (i <= len)) (PreH8 : (retval = ((@Zlength Z) (l)))) (PreH9 : (((@Zlength Z) (l)) <= INT_MAX)) (PreH10 : (p <> 0)),
  (UIntArray.seg_shape arr 0 (i + 1 ) )
  **  (UIntArray.undef_seg arr (i + 1 ) len )
  **  ((&((p)  # "sll" ->ₛ "data")) # UInt  |-> p_data)
  **  ((&((p)  # "sll" ->ₛ "next")) # Ptr  |-> p_next)
  **  (sll p_next l3 )
  **  (sllseg head p l1 )
  **  ((out_array) # Ptr  |->_)
|--
  EX (l1_2: (@list Z))  (l2_2: (@list Z)) ,
  “ (l = ((@app Z) (l1_2) (l2_2))) ”
  &&  “ ((i + 1 ) = ((@Zlength Z) (l1_2))) ”
  &&  “ (len = ((@Zlength Z) (l))) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= len) ”
  &&  “ (retval = ((@Zlength Z) (l))) ”
  &&  “ (((@Zlength Z) (l)) <= INT_MAX) ”
  &&  (sllseg head p_next l1_2 )
  **  (sll p_next l2_2 )
  **  (UIntArray.seg_shape arr 0 (i + 1 ) )
  **  (UIntArray.undef_seg arr (i + 1 ) len )
  **  ((out_array) # Ptr  |->_)
) \/
(
forall (l: (@list Z)) (head: Z) (retval: Z) (l1: (@list Z)) (l2: (@list Z)) (i: Z) (len: Z) (p: Z) (l3: (@list Z)) (p_data: Z) (p_next: Z)  (PreH1 : (p_data <= UINT_MAX)) (PreH2 : (p_data >= 0)) (PreH3 : (l2 = ((@cons Z) (p_data) (l3)))) (PreH4 : (i < len)) (PreH5 : (l = ((@app Z) (l1) (l2)))) (PreH6 : (i = ((@Zlength Z) (l1)))) (PreH7 : (len = ((@Zlength Z) (l)))) (PreH8 : (0 <= i)) (PreH9 : (i <= len)) (PreH10 : (retval = ((@Zlength Z) (l)))) (PreH11 : (((@Zlength Z) (l)) <= INT_MAX)) (PreH12 : (p <> 0)),
  ((&((p)  # "sll" ->ₛ "data")) # UInt  |-> p_data)
  **  ((&((p)  # "sll" ->ₛ "next")) # Ptr  |-> p_next)
  **  (sllseg head p l1 )
|--
  EX (l1_2: (@list Z)) ,
  “ (l = ((@app Z) (l1_2) (l3))) ”
  &&  “ ((i + 1 ) = ((@Zlength Z) (l1_2))) ”
  &&  “ (len = ((@Zlength Z) (l))) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= len) ”
  &&  “ (retval = ((@Zlength Z) (l))) ”
  &&  “ (((@Zlength Z) (l)) <= INT_MAX) ”
  &&  (sllseg head p_next l1_2 )
).

Definition sll2array_return_wit_1 :=
(
forall (l: (@list Z)) (head: Z) (out_array: Z) (retval: Z) (l1: (@list Z)) (l2: (@list Z)) (i: Z) (len: Z) (p: Z) (arr: Z)  (PreH1 : (l = ((@app Z) (l1) (l2)))) (PreH2 : (i = ((@Zlength Z) (l1)))) (PreH3 : (len = ((@Zlength Z) (l)))) (PreH4 : (0 <= i)) (PreH5 : (i <= len)) (PreH6 : (retval = ((@Zlength Z) (l)))) (PreH7 : (((@Zlength Z) (l)) <= INT_MAX)) (PreH8 : (p = 0)),
  (sllseg head p l1 )
  **  (sll p l2 )
  **  (UIntArray.seg_shape arr 0 i )
  **  (UIntArray.undef_seg arr i len )
  **  ((out_array) # Ptr  |-> arr)
|--
  EX (arr_ret: Z) ,
  (sll head l )
  **  ((out_array) # Ptr  |-> arr_ret)
  **  (UIntArray.full_shape arr_ret ((@Zlength Z) (l)) )
) \/
(
forall (l: (@list Z)) (head: Z) (retval: Z) (l1: (@list Z)) (l2: (@list Z)) (i: Z) (len: Z) (p: Z) (arr: Z)  (PreH1 : (l = ((@app Z) (l1) (l2)))) (PreH2 : (i = ((@Zlength Z) (l1)))) (PreH3 : (len = ((@Zlength Z) (l)))) (PreH4 : (0 <= i)) (PreH5 : (i <= len)) (PreH6 : (retval = ((@Zlength Z) (l)))) (PreH7 : (((@Zlength Z) (l)) <= INT_MAX)) (PreH8 : (p = 0)),
  (sllseg head p l1 )
  **  (sll p l2 )
  **  (UIntArray.seg_shape arr 0 i )
  **  (UIntArray.undef_seg arr i len )
|--
  (sll head l )
  **  (UIntArray.full_shape arr ((@Zlength Z) (l)) )
).

Definition sll2array_return_wit_1_split_goal_spatial :=
forall (l: (@list Z)) (head: Z) (retval: Z) (l1: (@list Z)) (l2: (@list Z)) (i: Z) (len: Z) (p: Z) (arr: Z)  (PreH1 : (l = ((@app Z) (l1) (l2)))) (PreH2 : (i = ((@Zlength Z) (l1)))) (PreH3 : (len = ((@Zlength Z) (l)))) (PreH4 : (0 <= i)) (PreH5 : (i <= len)) (PreH6 : (retval = ((@Zlength Z) (l)))) (PreH7 : (((@Zlength Z) (l)) <= INT_MAX)) (PreH8 : (p = 0)),
  (sllseg head p l1 )
  **  (sll p l2 )
  **  (UIntArray.seg_shape arr 0 i )
  **  (UIntArray.undef_seg arr i len )
|--
  (sll head l )
  **  (UIntArray.full_shape arr ((@Zlength Z) (l)) )
.

Definition sll2array_partial_solve_wit_1 :=
forall (l: (@list Z)) (head: Z) (out_array: Z)  (PreH1 : (((@Zlength Z) (l)) <= INT_MAX)),
  (sll head l )
  **  ((out_array) # Ptr  |->_)
|--
  “ (((@Zlength Z) (l)) <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l)) <= INT_MAX) ”
  &&  (sll head l )
  **  ((out_array) # Ptr  |->_)
.

Definition sll2array_partial_solve_wit_2 :=
forall (l: (@list Z)) (head: Z) (out_array: Z) (retval: Z)  (PreH1 : (retval = ((@Zlength Z) (l)))) (PreH2 : (((@Zlength Z) (l)) <= INT_MAX)),
  (sll head l )
  **  ((out_array) # Ptr  |->_)
|--
  “ (retval = retval) ”
  &&  “ (retval = ((@Zlength Z) (l))) ”
  &&  “ (((@Zlength Z) (l)) <= INT_MAX) ”
  &&  (sll head l )
  **  ((out_array) # Ptr  |->_)
.

Definition sll2array_partial_solve_wit_3_pure :=
(
forall (l: (@list Z)) (head: Z) (out_array: Z) (retval: Z) (l1: (@list Z)) (l2: (@list Z)) (i: Z) (len: Z) (p: Z) (arr: Z)  (PreH1 : (l = ((@app Z) (l1) (l2)))) (PreH2 : (i = ((@Zlength Z) (l1)))) (PreH3 : (len = ((@Zlength Z) (l)))) (PreH4 : (0 <= i)) (PreH5 : (i <= len)) (PreH6 : (retval = ((@Zlength Z) (l)))) (PreH7 : (((@Zlength Z) (l)) <= INT_MAX)) (PreH8 : (p <> 0)),
  ((( &( "i" ) )) # UInt  |-> i)
  **  ((( &( "len" ) )) # UInt  |-> len)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  (sllseg head p l1 )
  **  (sll p l2 )
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  (UIntArray.seg_shape arr 0 i )
  **  (UIntArray.undef_seg arr i len )
  **  ((( &( "head" ) )) # Ptr  |-> head)
  **  ((( &( "out_array" ) )) # Ptr  |-> out_array)
  **  ((out_array) # Ptr  |->_)
|--
  “ (i < len) ”
) \/
(
forall (l: (@list Z)) (head: Z) (out_array: Z) (retval: Z) (l1: (@list Z)) (l2: (@list Z)) (i: Z) (len: Z) (p: Z) (arr: Z)  (PreH1 : (len <= UINT_MAX)) (PreH2 : (i <= UINT_MAX)) (PreH3 : (len >= 0)) (PreH4 : (i >= 0)) (PreH5 : (l = ((@app Z) (l1) (l2)))) (PreH6 : (i = ((@Zlength Z) (l1)))) (PreH7 : (len = ((@Zlength Z) (l)))) (PreH8 : (0 <= i)) (PreH9 : (i <= len)) (PreH10 : (retval = ((@Zlength Z) (l)))) (PreH11 : (((@Zlength Z) (l)) <= INT_MAX)) (PreH12 : (p <> 0)),
  ((( &( "i" ) )) # UInt  |-> i)
  **  ((( &( "len" ) )) # UInt  |-> len)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  (sllseg head p l1 )
  **  (sll p l2 )
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  (UIntArray.seg_shape arr 0 i )
  **  (UIntArray.undef_seg arr i len )
  **  ((( &( "head" ) )) # Ptr  |-> head)
  **  ((( &( "out_array" ) )) # Ptr  |-> out_array)
  **  ((out_array) # Ptr  |->_)
|--
  “ (i < len) ”
).

Definition sll2array_partial_solve_wit_3_pure_split_goal_1 :=
forall (l: (@list Z)) (head: Z) (out_array: Z) (retval: Z) (l1: (@list Z)) (l2: (@list Z)) (i: Z) (len: Z) (p: Z) (arr: Z)  (PreH1 : (len <= UINT_MAX)) (PreH2 : (i <= UINT_MAX)) (PreH3 : (len >= 0)) (PreH4 : (i >= 0)) (PreH5 : (l = ((@app Z) (l1) (l2)))) (PreH6 : (i = ((@Zlength Z) (l1)))) (PreH7 : (len = ((@Zlength Z) (l)))) (PreH8 : (0 <= i)) (PreH9 : (i <= len)) (PreH10 : (retval = ((@Zlength Z) (l)))) (PreH11 : (((@Zlength Z) (l)) <= INT_MAX)) (PreH12 : (p <> 0)),
  ((( &( "i" ) )) # UInt  |-> i)
  **  ((( &( "len" ) )) # UInt  |-> len)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  (sllseg head p l1 )
  **  (sll p l2 )
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  (UIntArray.seg_shape arr 0 i )
  **  (UIntArray.undef_seg arr i len )
  **  ((( &( "head" ) )) # Ptr  |-> head)
  **  ((( &( "out_array" ) )) # Ptr  |-> out_array)
  **  ((out_array) # Ptr  |->_)
|--
  “ (i < len) ”
.

Definition sll2array_partial_solve_wit_3_aux :=
forall (l: (@list Z)) (head: Z) (out_array: Z) (retval: Z) (l1: (@list Z)) (l2: (@list Z)) (i: Z) (len: Z) (p: Z) (arr: Z)  (PreH1 : (l = ((@app Z) (l1) (l2)))) (PreH2 : (i = ((@Zlength Z) (l1)))) (PreH3 : (len = ((@Zlength Z) (l)))) (PreH4 : (0 <= i)) (PreH5 : (i <= len)) (PreH6 : (retval = ((@Zlength Z) (l)))) (PreH7 : (((@Zlength Z) (l)) <= INT_MAX)) (PreH8 : (p <> 0)),
  (sllseg head p l1 )
  **  (sll p l2 )
  **  (UIntArray.seg_shape arr 0 i )
  **  (UIntArray.undef_seg arr i len )
  **  ((out_array) # Ptr  |->_)
|--
  “ (l = ((@app Z) (l1) (l2))) ”
  &&  “ (p <> 0) ”
  &&  “ (i < len) ”
  &&  “ (l = ((@app Z) (l1) (l2))) ”
  &&  “ (i = ((@Zlength Z) (l1))) ”
  &&  “ (len = ((@Zlength Z) (l))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= len) ”
  &&  “ (retval = ((@Zlength Z) (l))) ”
  &&  “ (((@Zlength Z) (l)) <= INT_MAX) ”
  &&  “ (p <> 0) ”
  &&  (sll p l2 )
  **  (sllseg head p l1 )
  **  (UIntArray.seg_shape arr 0 i )
  **  (UIntArray.undef_seg arr i len )
  **  ((out_array) # Ptr  |->_)
.

Definition sll2array_partial_solve_wit_3 := sll2array_partial_solve_wit_3_pure -> sll2array_partial_solve_wit_3_aux.

Definition sll2array_partial_solve_wit_4 :=
forall (l: (@list Z)) (head: Z) (out_array: Z) (retval: Z) (l1: (@list Z)) (l2: (@list Z)) (i: Z) (len: Z) (p: Z) (arr: Z) (l3: (@list Z)) (p_data: Z) (p_next: Z)  (PreH1 : (l2 = ((@cons Z) (p_data) (l3)))) (PreH2 : (i < len)) (PreH3 : (l = ((@app Z) (l1) (l2)))) (PreH4 : (i = ((@Zlength Z) (l1)))) (PreH5 : (len = ((@Zlength Z) (l)))) (PreH6 : (0 <= i)) (PreH7 : (i <= len)) (PreH8 : (retval = ((@Zlength Z) (l)))) (PreH9 : (((@Zlength Z) (l)) <= INT_MAX)) (PreH10 : (p <> 0)),
  ((&((p)  # "sll" ->ₛ "data")) # UInt  |-> p_data)
  **  ((&((p)  # "sll" ->ₛ "next")) # Ptr  |-> p_next)
  **  (sll p_next l3 )
  **  (sllseg head p l1 )
  **  (UIntArray.seg_shape arr 0 i )
  **  (UIntArray.undef_seg arr i len )
  **  ((out_array) # Ptr  |->_)
|--
  “ (l2 = ((@cons Z) (p_data) (l3))) ”
  &&  “ (i < len) ”
  &&  “ (l = ((@app Z) (l1) (l2))) ”
  &&  “ (i = ((@Zlength Z) (l1))) ”
  &&  “ (len = ((@Zlength Z) (l))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= len) ”
  &&  “ (retval = ((@Zlength Z) (l))) ”
  &&  “ (((@Zlength Z) (l)) <= INT_MAX) ”
  &&  “ (p <> 0) ”
  &&  (((arr + (i * sizeof(UINT)))) # UInt  |->_)
  **  (UIntArray.undef_seg arr (i + 1 ) len )
  **  ((&((p)  # "sll" ->ₛ "data")) # UInt  |-> p_data)
  **  ((&((p)  # "sll" ->ₛ "next")) # Ptr  |-> p_next)
  **  (sll p_next l3 )
  **  (sllseg head p l1 )
  **  (UIntArray.seg_shape arr 0 i )
  **  ((out_array) # Ptr  |->_)
.

Definition sll2array_which_implies_wit_1 :=
(
forall (l: (@list Z)) (head: Z) (l1: (@list Z)) (l2: (@list Z)) (p: Z) (i: Z) (len: Z) (arr: Z)  (PreH1 : (l = ((@app Z) (l1) (l2)))) (PreH2 : (p <> 0)) (PreH3 : (i < len)),
  (sll p l2 )
  **  (sllseg head p l1 )
  **  (UIntArray.seg_shape arr 0 i )
  **  (UIntArray.undef_seg arr i len )
|--
  EX (l3: (@list Z))  (p_data: Z)  (p_next: Z) ,
  “ (l2 = ((@cons Z) (p_data) (l3))) ”
  &&  “ (i < len) ”
  &&  ((&((p)  # "sll" ->ₛ "data")) # UInt  |-> p_data)
  **  ((&((p)  # "sll" ->ₛ "next")) # Ptr  |-> p_next)
  **  (sll p_next l3 )
  **  (sllseg head p l1 )
  **  (UIntArray.seg_shape arr 0 i )
  **  (UIntArray.undef_seg arr i len )
) \/
(
forall (l: (@list Z)) (l1: (@list Z)) (l2: (@list Z)) (p: Z) (i: Z) (len: Z)  (PreH1 : (l = ((@app Z) (l1) (l2)))) (PreH2 : (p <> 0)) (PreH3 : (i < len)),
  (sll p l2 )
|--
  EX (l3: (@list Z))  (p_data: Z)  (p_next: Z) ,
  “ (l2 = ((@cons Z) (p_data) (l3))) ”
  &&  “ (i < len) ”
  &&  ((&((p)  # "sll" ->ₛ "data")) # UInt  |-> p_data)
  **  ((&((p)  # "sll" ->ₛ "next")) # Ptr  |-> p_next)
  **  (sll p_next l3 )
).

(*----- Function sllb2array -----*)

Definition sllb2array_return_wit_1 :=
forall (l: (@list Z)) (box: Z) (out_array: Z) (h: Z) (arr_ret: Z)  (PreH1 : (box <> 0)) (PreH2 : (((@Zlength Z) (l)) <= INT_MAX)),
  (sll h l )
  **  ((out_array) # Ptr  |-> arr_ret)
  **  (UIntArray.full_shape arr_ret ((@Zlength Z) (l)) )
  **  ((&((box)  # "sllb" ->ₛ "head")) # Ptr  |-> h)
  **  ((&((box)  # "sllb" ->ₛ "ptail")) # Ptr  |-> 0)
|--
  EX (arr_ret_2: Z) ,
  (sllb_sll box l )
  **  ((out_array) # Ptr  |-> arr_ret_2)
  **  (UIntArray.full_shape arr_ret_2 ((@Zlength Z) (l)) )
.

Definition sllb2array_partial_solve_wit_1 :=
forall (l: (@list Z)) (box: Z) (out_array: Z)  (PreH1 : (((@Zlength Z) (l)) <= INT_MAX)),
  (sllb_sll box l )
  **  ((out_array) # Ptr  |->_)
|--
  “ (((@Zlength Z) (l)) <= INT_MAX) ”
  &&  (sllb_sll box l )
  **  ((out_array) # Ptr  |->_)
.

Definition sllb2array_partial_solve_wit_2 :=
forall (l: (@list Z)) (box: Z) (out_array: Z) (h: Z)  (PreH1 : (box <> 0)) (PreH2 : (((@Zlength Z) (l)) <= INT_MAX)),
  ((&((box)  # "sllb" ->ₛ "head")) # Ptr  |-> h)
  **  ((&((box)  # "sllb" ->ₛ "ptail")) # Ptr  |-> 0)
  **  (sll h l )
  **  ((out_array) # Ptr  |->_)
|--
  “ (((@Zlength Z) (l)) <= INT_MAX) ”
  &&  “ (box <> 0) ”
  &&  “ (((@Zlength Z) (l)) <= INT_MAX) ”
  &&  (sll h l )
  **  ((out_array) # Ptr  |->_)
  **  ((&((box)  # "sllb" ->ₛ "head")) # Ptr  |-> h)
  **  ((&((box)  # "sllb" ->ₛ "ptail")) # Ptr  |-> 0)
.

Definition sllb2array_which_implies_wit_1 :=
forall (l: (@list Z)) (box: Z) ,
  (sllb_sll box l )
|--
  EX (h: Z) ,
  “ (box <> 0) ”
  &&  ((&((box)  # "sllb" ->ₛ "head")) # Ptr  |-> h)
  **  ((&((box)  # "sllb" ->ₛ "ptail")) # Ptr  |-> 0)
  **  (sll h l )
.

Module Type VC_Correct.

Include sll_project_Strategy_Correct.

Axiom proof_of_nil_list_safety_wit_1 : nil_list_safety_wit_1.
Axiom proof_of_nil_list_return_wit_1 : nil_list_return_wit_1.
Axiom proof_of_cons_list_return_wit_1 : cons_list_return_wit_1.
Axiom proof_of_cons_list_partial_solve_wit_1 : cons_list_partial_solve_wit_1.
Axiom proof_of_free_list_entail_wit_1 : free_list_entail_wit_1.
Axiom proof_of_free_list_entail_wit_2 : free_list_entail_wit_2.
Axiom proof_of_free_list_return_wit_1 : free_list_return_wit_1.
Axiom proof_of_free_list_partial_solve_wit_1 : free_list_partial_solve_wit_1.
Axiom proof_of_free_list_partial_solve_wit_2 : free_list_partial_solve_wit_2.
Axiom proof_of_free_list_which_implies_wit_1 : free_list_which_implies_wit_1.
Axiom proof_of_map_list_safety_wit_1 : map_list_safety_wit_1.
Axiom proof_of_map_list_entail_wit_1 : map_list_entail_wit_1.
Axiom proof_of_map_list_entail_wit_2 : map_list_entail_wit_2.
Axiom proof_of_map_list_return_wit_1 : map_list_return_wit_1.
Axiom proof_of_map_list_partial_solve_wit_1 : map_list_partial_solve_wit_1.
Axiom proof_of_map_list_which_implies_wit_1 : map_list_which_implies_wit_1.
Axiom proof_of_nil_list_box_return_wit_1 : nil_list_box_return_wit_1.
Axiom proof_of_nil_list_box_partial_solve_wit_1 : nil_list_box_partial_solve_wit_1.
Axiom proof_of_nil_list_box_partial_solve_wit_2 : nil_list_box_partial_solve_wit_2.
Axiom proof_of_cons_list_box_safety_wit_1 : cons_list_box_safety_wit_1.
Axiom proof_of_cons_list_box_safety_wit_2 : cons_list_box_safety_wit_2.
Axiom proof_of_cons_list_box_safety_wit_3 : cons_list_box_safety_wit_3.
Axiom proof_of_cons_list_box_safety_wit_4 : cons_list_box_safety_wit_4.
Axiom proof_of_cons_list_box_return_wit_1 : cons_list_box_return_wit_1.
Axiom proof_of_cons_list_box_return_wit_2 : cons_list_box_return_wit_2.
Axiom proof_of_cons_list_box_partial_solve_wit_1 : cons_list_box_partial_solve_wit_1.
Axiom proof_of_cons_list_box_partial_solve_wit_2 : cons_list_box_partial_solve_wit_2.
Axiom proof_of_cons_list_box_partial_solve_wit_3 : cons_list_box_partial_solve_wit_3.
Axiom proof_of_cons_list_box_partial_solve_wit_4 : cons_list_box_partial_solve_wit_4.
Axiom proof_of_cons_list_box_which_implies_wit_1 : cons_list_box_which_implies_wit_1.
Axiom proof_of_map_list_box_return_wit_1 : map_list_box_return_wit_1.
Axiom proof_of_map_list_box_partial_solve_wit_1 : map_list_box_partial_solve_wit_1.
Axiom proof_of_map_list_box_partial_solve_wit_2 : map_list_box_partial_solve_wit_2.
Axiom proof_of_map_list_box_which_implies_wit_1 : map_list_box_which_implies_wit_1.
Axiom proof_of_free_list_box_return_wit_1 : free_list_box_return_wit_1.
Axiom proof_of_free_list_box_partial_solve_wit_1 : free_list_box_partial_solve_wit_1.
Axiom proof_of_free_list_box_partial_solve_wit_2 : free_list_box_partial_solve_wit_2.
Axiom proof_of_free_list_box_partial_solve_wit_3 : free_list_box_partial_solve_wit_3.
Axiom proof_of_free_list_box_which_implies_wit_1 : free_list_box_which_implies_wit_1.
Axiom proof_of_app_list_box_safety_wit_1 : app_list_box_safety_wit_1.
Axiom proof_of_app_list_box_return_wit_1 : app_list_box_return_wit_1.
Axiom proof_of_app_list_box_return_wit_2 : app_list_box_return_wit_2.
Axiom proof_of_app_list_box_partial_solve_wit_1 : app_list_box_partial_solve_wit_1.
Axiom proof_of_app_list_box_partial_solve_wit_2 : app_list_box_partial_solve_wit_2.
Axiom proof_of_app_list_box_partial_solve_wit_3 : app_list_box_partial_solve_wit_3.
Axiom proof_of_app_list_box_which_implies_wit_1 : app_list_box_which_implies_wit_1.
Axiom proof_of_sll_length_safety_wit_1 : sll_length_safety_wit_1.
Axiom proof_of_sll_length_safety_wit_2 : sll_length_safety_wit_2.
Axiom proof_of_sll_length_entail_wit_1 : sll_length_entail_wit_1.
Axiom proof_of_sll_length_entail_wit_2 : sll_length_entail_wit_2.
Axiom proof_of_sll_length_return_wit_1 : sll_length_return_wit_1.
Axiom proof_of_sll_length_partial_solve_wit_1 : sll_length_partial_solve_wit_1.
Axiom proof_of_sll_length_which_implies_wit_1 : sll_length_which_implies_wit_1.
Axiom proof_of_sll2array_safety_wit_1 : sll2array_safety_wit_1.
Axiom proof_of_sll2array_safety_wit_2 : sll2array_safety_wit_2.
Axiom proof_of_sll2array_entail_wit_1 : sll2array_entail_wit_1.
Axiom proof_of_sll2array_entail_wit_2 : sll2array_entail_wit_2.
Axiom proof_of_sll2array_return_wit_1 : sll2array_return_wit_1.
Axiom proof_of_sll2array_partial_solve_wit_1 : sll2array_partial_solve_wit_1.
Axiom proof_of_sll2array_partial_solve_wit_2 : sll2array_partial_solve_wit_2.
Axiom proof_of_sll2array_partial_solve_wit_3_pure : sll2array_partial_solve_wit_3_pure.
Axiom proof_of_sll2array_partial_solve_wit_3 : sll2array_partial_solve_wit_3.
Axiom proof_of_sll2array_partial_solve_wit_4 : sll2array_partial_solve_wit_4.
Axiom proof_of_sll2array_which_implies_wit_1 : sll2array_which_implies_wit_1.
Axiom proof_of_sllb2array_return_wit_1 : sllb2array_return_wit_1.
Axiom proof_of_sllb2array_partial_solve_wit_1 : sllb2array_partial_solve_wit_1.
Axiom proof_of_sllb2array_partial_solve_wit_2 : sllb2array_partial_solve_wit_2.
Axiom proof_of_sllb2array_which_implies_wit_1 : sllb2array_which_implies_wit_1.

End VC_Correct.
