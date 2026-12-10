From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_LLM.bst_fp_lib.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import bst_fp_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import bst_fp_strategy_proof.

Module Specs.
Module insert.
Definition low_level_spec : naive_C_Rules.Spec ([ *  * struct "tree"; i32; i32], void)%ctype :=
  fun F =>
ALL (tr: tree),
HoareFun ([ *  * struct "tree"; i32; i32], void)%ctype
  (fun '((_ as b), ((_ as x), (_ as value))) =>
  (EX (b_v: Z) ,
  “ (INT_MIN <= x) ”
  &&  “ (x <= INT_MAX) ”
  &&  ((b) # Ptr  |-> b_v)
  **  (store_tree b_v 0 tr )))
  (fun '((_ as b), ((_ as x), (_ as value))) (_ : unit) =>
  (EX (b_v_2: Z) ,
  ((b) # Ptr  |-> b_v_2)
  **  (store_tree b_v_2 0 (tree_insert (x) (value) (tr)) )))
  F.
Definition high_level_spec : naive_C_Rules.Spec ([ *  * struct "tree"; i32; i32], void)%ctype :=
  fun F =>
ALL (m: mapping),
HoareFun ([ *  * struct "tree"; i32; i32], void)%ctype
  (fun '((_ as b), ((_ as x), (_ as value))) =>
  (EX (b_v: Z) ,
  “ (INT_MIN <= x) ”
  &&  “ (x <= INT_MAX) ”
  &&  ((b) # Ptr  |-> b_v)
  **  (Bst.store_map b_v m )))
  (fun '((_ as b), ((_ as x), (_ as value))) (_ : unit) =>
  (EX (b_v_2: Z) ,
  ((b) # Ptr  |-> b_v_2)
  **  (Bst.store_map b_v_2 (map_insert (x) (value) (m)) )))
  F.
End insert.
Module malloc_tree_node.
Definition default : naive_C_Rules.Spec ([],  * struct "tree")%ctype :=
  fun F =>
HoareFun ([],  * struct "tree")%ctype
  (fun _ =>
  (TT && emp ))
  (fun _ retval =>
  (“ (retval <> 0) ”
  &&  ((&((retval)  # "tree" ->ₛ "key")) # Int  |->_)
  **  ((&((retval)  # "tree" ->ₛ "value")) # Int  |->_)
  **  ((&((retval)  # "tree" ->ₛ "left")) # Ptr  |->_)
  **  ((&((retval)  # "tree" ->ₛ "right")) # Ptr  |->_)
  **  ((&((retval)  # "tree" ->ₛ "father")) # Ptr  |->_)))
  F.
End malloc_tree_node.
End Specs.

Module FnPtrSpec.
Module insert.
Definition low_level_spec : Assertion :=
  func_ptr_spec ( &( "insert" ) ) Specs.insert.low_level_spec.
Definition high_level_spec : Assertion :=
  func_ptr_spec ( &( "insert" ) ) Specs.insert.high_level_spec.
End insert.
Module malloc_tree_node.
Definition default : Assertion :=
  func_ptr_spec ( &( "malloc_tree_node" ) ) Specs.malloc_tree_node.default.
End malloc_tree_node.
End FnPtrSpec.

(*----- Function insert -----*)

Definition insert_safety_wit_1 :=
forall (tr: tree) (b: Z) (x: Z) (value: Z) (b_v: Z)  (PreH1 : (INT_MIN <= x)) (PreH2 : (x <= INT_MAX)),
  ((( &( "fa" ) )) # Ptr  |->_)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((b) # Ptr  |-> b_v)
  **  (store_tree b_v 0 tr )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition insert_safety_wit_2 :=
forall (tr: tree) (b: Z) (x: Z) (value: Z) (pt0: partial_tree) (tr0: tree) (fa: Z) (b_2: Z) (b_v: Z)  (PreH1 : (INT_MIN <= x)) (PreH2 : (x <= INT_MAX)) (PreH3 : ((combine_tree (pt0) ((tree_insert (x) (value) (tr0)))) = (tree_insert (x) (value) (tr)))),
  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "fa" ) )) # Ptr  |-> fa)
  **  ((( &( "b" ) )) # Ptr  |-> b_2)
  **  (store_ptb b_2 b fa 0 pt0 )
  **  ((b_2) # Ptr  |-> b_v)
  **  (store_tree b_v fa tr0 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition insert_safety_wit_3 :=
forall (tr: tree) (b: Z) (x: Z) (value: Z) (pt0: partial_tree) (tr0: tree) (fa: Z) (b_2: Z) (b_v: Z)  (PreH1 : (INT_MIN <= x)) (PreH2 : (x <= INT_MAX)) (PreH3 : ((combine_tree (pt0) ((tree_insert (x) (value) (tr0)))) = (tree_insert (x) (value) (tr)))),
  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "fa" ) )) # Ptr  |-> fa)
  **  ((( &( "b" ) )) # Ptr  |-> b_2)
  **  (store_ptb b_2 b fa 0 pt0 )
  **  ((b_2) # Ptr  |-> b_v)
  **  (store_tree b_v fa tr0 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition insert_safety_wit_4 :=
forall (tr: tree) (b: Z) (x: Z) (value: Z) (pt0: partial_tree) (tr0: tree) (fa: Z) (b_2: Z) (b_v: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (b_v = 0)) (PreH3 : (INT_MIN <= x)) (PreH4 : (x <= INT_MAX)) (PreH5 : ((combine_tree (pt0) ((tree_insert (x) (value) (tr0)))) = (tree_insert (x) (value) (tr)))),
  ((&((retval)  # "tree" ->ₛ "key")) # Int  |-> x)
  **  ((&((retval)  # "tree" ->ₛ "value")) # Int  |-> value)
  **  ((&((retval)  # "tree" ->ₛ "left")) # Ptr  |->_)
  **  ((&((retval)  # "tree" ->ₛ "right")) # Ptr  |->_)
  **  ((&((retval)  # "tree" ->ₛ "father")) # Ptr  |->_)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "fa" ) )) # Ptr  |-> fa)
  **  ((( &( "b" ) )) # Ptr  |-> b_2)
  **  (store_ptb b_2 b fa 0 pt0 )
  **  ((b_2) # Ptr  |-> retval)
  **  (store_tree b_v fa tr0 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition insert_safety_wit_5 :=
forall (tr: tree) (b: Z) (x: Z) (value: Z) (pt0: partial_tree) (tr0: tree) (fa: Z) (b_2: Z) (b_v: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (b_v = 0)) (PreH3 : (INT_MIN <= x)) (PreH4 : (x <= INT_MAX)) (PreH5 : ((combine_tree (pt0) ((tree_insert (x) (value) (tr0)))) = (tree_insert (x) (value) (tr)))),
  ((&((retval)  # "tree" ->ₛ "key")) # Int  |-> x)
  **  ((&((retval)  # "tree" ->ₛ "value")) # Int  |-> value)
  **  ((&((retval)  # "tree" ->ₛ "left")) # Ptr  |-> 0)
  **  ((&((retval)  # "tree" ->ₛ "right")) # Ptr  |->_)
  **  ((&((retval)  # "tree" ->ₛ "father")) # Ptr  |->_)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "fa" ) )) # Ptr  |-> fa)
  **  ((( &( "b" ) )) # Ptr  |-> b_2)
  **  (store_ptb b_2 b fa 0 pt0 )
  **  ((b_2) # Ptr  |-> retval)
  **  (store_tree b_v fa tr0 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition insert_entail_wit_1 :=
(
forall (tr: tree) (b: Z) (x: Z) (value: Z) (b_v: Z)  (PreH1 : (INT_MIN <= x)) (PreH2 : (x <= INT_MAX)),
  ((b) # Ptr  |-> b_v)
  **  (store_tree b_v 0 tr )
|--
  EX (pt0: partial_tree)  (tr0: tree)  (b_v_2: Z) ,
  “ (INT_MIN <= x) ”
  &&  “ (x <= INT_MAX) ”
  &&  “ ((combine_tree (pt0) ((tree_insert (x) (value) (tr0)))) = (tree_insert (x) (value) (tr))) ”
  &&  (store_ptb b b 0 0 pt0 )
  **  ((b) # Ptr  |-> b_v_2)
  **  (store_tree b_v_2 0 tr0 )
) \/
(
forall (tr: tree) (x: Z) (value: Z)  (PreH1 : (INT_MIN <= x)) (PreH2 : (x <= INT_MAX)),
  TT && emp 
|--
  “ ((combine_tree (empty_partial_tree) ((tree_insert (x) (value) (tr)))) = (tree_insert (x) (value) (tr))) ”
  &&  emp
).

Definition insert_entail_wit_1_split_goal_1 :=
forall (tr: tree) (x: Z) (value: Z)  (PreH1 : (INT_MIN <= x)) (PreH2 : (x <= INT_MAX)),
  ((combine_tree (empty_partial_tree) ((tree_insert (x) (value) (tr)))) = (tree_insert (x) (value) (tr)))
.

Definition insert_entail_wit_2 :=
(
forall (tr: tree) (b: Z) (x: Z) (value: Z) (pt0: partial_tree) (tr0: tree) (fa: Z) (b_2: Z) (b_v: Z)  (PreH1 : (b_v <> 0)) (PreH2 : (INT_MIN <= x)) (PreH3 : (x <= INT_MAX)) (PreH4 : ((combine_tree (pt0) ((tree_insert (x) (value) (tr0)))) = (tree_insert (x) (value) (tr)))),
  (store_ptb b_2 b fa 0 pt0 )
  **  ((b_2) # Ptr  |-> b_v)
  **  (store_tree b_v fa tr0 )
|--
  EX (pt0_2: partial_tree)  (tr0_2: tree)  (l0: tree)  (r0: tree)  (b_v_2: Z)  (b_v_key: Z)  (b_v_father: Z)  (b_v_value: Z)  (b_v_left: Z)  (b_v_right: Z) ,
  “ (INT_MIN <= x) ”
  &&  “ (x <= INT_MAX) ”
  &&  “ (b_v_2 <> 0) ”
  &&  “ ((combine_tree (pt0_2) ((tree_insert (x) (value) (tr0_2)))) = (tree_insert (x) (value) (tr))) ”
  &&  “ (INT_MIN <= b_v_key) ”
  &&  “ (b_v_key <= INT_MAX) ”
  &&  “ (b_v_father = fa) ”
  &&  “ (tr0_2 = (make_tree (l0) (b_v_key) (b_v_value) (r0))) ”
  &&  ((b_2) # Ptr  |-> b_v_2)
  **  (store_ptb b_2 b fa 0 pt0_2 )
  **  ((&((b_v_2)  # "tree" ->ₛ "key")) # Int  |-> b_v_key)
  **  ((&((b_v_2)  # "tree" ->ₛ "father")) # Ptr  |-> b_v_father)
  **  ((&((b_v_2)  # "tree" ->ₛ "value")) # Int  |-> b_v_value)
  **  ((&((b_v_2)  # "tree" ->ₛ "left")) # Ptr  |-> b_v_left)
  **  (store_tree b_v_left b_v_2 l0 )
  **  ((&((b_v_2)  # "tree" ->ₛ "right")) # Ptr  |-> b_v_right)
  **  (store_tree b_v_right b_v_2 r0 )
) \/
(
forall (tr: tree) (b: Z) (x: Z) (value: Z) (pt0: partial_tree) (tr0: tree) (fa: Z) (b_2: Z) (b_v: Z)  (PreH1 : (b_v <> 0)) (PreH2 : (INT_MIN <= x)) (PreH3 : (x <= INT_MAX)) (PreH4 : ((combine_tree (pt0) ((tree_insert (x) (value) (tr0)))) = (tree_insert (x) (value) (tr)))),
  (store_ptb b_2 b fa 0 pt0 )
  **  (store_tree b_v fa tr0 )
|--
  EX (pt0_2: partial_tree)  (l0: tree)  (r0: tree)  (b_v_key: Z)  (b_v_value: Z)  (b_v_left: Z)  (b_v_right: Z) ,
  “ (INT_MIN <= x) ”
  &&  “ (x <= INT_MAX) ”
  &&  “ (b_v <> 0) ”
  &&  “ ((combine_tree (pt0_2) ((tree_insert (x) (value) ((make_tree (l0) (b_v_key) (b_v_value) (r0)))))) = (tree_insert (x) (value) (tr))) ”
  &&  “ (INT_MIN <= b_v_key) ”
  &&  “ (b_v_key <= INT_MAX) ”
  &&  (store_ptb b_2 b fa 0 pt0_2 )
  **  ((&((b_v)  # "tree" ->ₛ "key")) # Int  |-> b_v_key)
  **  ((&((b_v)  # "tree" ->ₛ "father")) # Ptr  |-> fa)
  **  ((&((b_v)  # "tree" ->ₛ "value")) # Int  |-> b_v_value)
  **  ((&((b_v)  # "tree" ->ₛ "left")) # Ptr  |-> b_v_left)
  **  (store_tree b_v_left b_v l0 )
  **  ((&((b_v)  # "tree" ->ₛ "right")) # Ptr  |-> b_v_right)
  **  (store_tree b_v_right b_v r0 )
).

Definition insert_entail_wit_3_1 :=
(
forall (tr: tree) (b: Z) (x: Z) (value: Z) (pt0: partial_tree) (tr0: tree) (l0: tree) (r0: tree) (b_2: Z) (b_v: Z) (fa: Z) (b_v_key: Z) (b_v_father: Z) (b_v_value: Z) (b_v_left: Z) (b_v_right: Z)  (PreH1 : (x < b_v_key)) (PreH2 : (INT_MIN <= x)) (PreH3 : (x <= INT_MAX)) (PreH4 : (b_v <> 0)) (PreH5 : ((combine_tree (pt0) ((tree_insert (x) (value) (tr0)))) = (tree_insert (x) (value) (tr)))) (PreH6 : (INT_MIN <= b_v_key)) (PreH7 : (b_v_key <= INT_MAX)) (PreH8 : (b_v_father = fa)) (PreH9 : (tr0 = (make_tree (l0) (b_v_key) (b_v_value) (r0)))),
  ((b_2) # Ptr  |-> b_v)
  **  (store_ptb b_2 b fa 0 pt0 )
  **  ((&((b_v)  # "tree" ->ₛ "key")) # Int  |-> b_v_key)
  **  ((&((b_v)  # "tree" ->ₛ "father")) # Ptr  |-> b_v_father)
  **  ((&((b_v)  # "tree" ->ₛ "value")) # Int  |-> b_v_value)
  **  ((&((b_v)  # "tree" ->ₛ "left")) # Ptr  |-> b_v_left)
  **  (store_tree b_v_left b_v l0 )
  **  ((&((b_v)  # "tree" ->ₛ "right")) # Ptr  |-> b_v_right)
  **  (store_tree b_v_right b_v r0 )
|--
  EX (pt0_2: partial_tree)  (tr0_2: tree)  (b_v_2: Z) ,
  “ (INT_MIN <= x) ”
  &&  “ (x <= INT_MAX) ”
  &&  “ ((combine_tree (pt0_2) ((tree_insert (x) (value) (tr0_2)))) = (tree_insert (x) (value) (tr))) ”
  &&  (store_ptb &((b_v)  # "tree" ->ₛ "left") b b_v 0 pt0_2 )
  **  ((&((b_v)  # "tree" ->ₛ "left")) # Ptr  |-> b_v_2)
  **  (store_tree b_v_2 b_v tr0_2 )
) \/
(
forall (tr: tree) (b: Z) (x: Z) (value: Z) (pt0: partial_tree) (tr0: tree) (l0: tree) (r0: tree) (b_2: Z) (b_v: Z) (fa: Z) (b_v_key: Z) (b_v_father: Z) (b_v_value: Z) (b_v_right: Z)  (PreH1 : (b_v_value <= INT_MAX)) (PreH2 : (b_v_value >= INT_MIN)) (PreH3 : (b_v_key >= INT_MIN)) (PreH4 : (x < b_v_key)) (PreH5 : (INT_MIN <= x)) (PreH6 : (x <= INT_MAX)) (PreH7 : (b_v <> 0)) (PreH8 : ((combine_tree (pt0) ((tree_insert (x) (value) (tr0)))) = (tree_insert (x) (value) (tr)))) (PreH9 : (INT_MIN <= b_v_key)) (PreH10 : (b_v_key <= INT_MAX)) (PreH11 : (b_v_father = fa)) (PreH12 : (tr0 = (make_tree (l0) (b_v_key) (b_v_value) (r0)))),
  ((b_2) # Ptr  |-> b_v)
  **  (store_ptb b_2 b fa 0 pt0 )
  **  ((&((b_v)  # "tree" ->ₛ "key")) # Int  |-> b_v_key)
  **  ((&((b_v)  # "tree" ->ₛ "father")) # Ptr  |-> b_v_father)
  **  ((&((b_v)  # "tree" ->ₛ "value")) # Int  |-> b_v_value)
  **  ((&((b_v)  # "tree" ->ₛ "right")) # Ptr  |-> b_v_right)
  **  (store_tree b_v_right b_v r0 )
|--
  EX (pt0_2: partial_tree) ,
  “ (INT_MIN <= x) ”
  &&  “ (x <= INT_MAX) ”
  &&  “ ((combine_tree (pt0_2) ((tree_insert (x) (value) (l0)))) = (tree_insert (x) (value) (tr))) ”
  &&  (store_ptb &((b_v)  # "tree" ->ₛ "left") b b_v 0 pt0_2 )
).

Definition insert_entail_wit_3_2 :=
(
forall (tr: tree) (b: Z) (x: Z) (value: Z) (pt0: partial_tree) (tr0: tree) (l0: tree) (r0: tree) (b_2: Z) (b_v: Z) (fa: Z) (b_v_key: Z) (b_v_father: Z) (b_v_value: Z) (b_v_left: Z) (b_v_right: Z)  (PreH1 : (b_v_key < x)) (PreH2 : (x >= b_v_key)) (PreH3 : (INT_MIN <= x)) (PreH4 : (x <= INT_MAX)) (PreH5 : (b_v <> 0)) (PreH6 : ((combine_tree (pt0) ((tree_insert (x) (value) (tr0)))) = (tree_insert (x) (value) (tr)))) (PreH7 : (INT_MIN <= b_v_key)) (PreH8 : (b_v_key <= INT_MAX)) (PreH9 : (b_v_father = fa)) (PreH10 : (tr0 = (make_tree (l0) (b_v_key) (b_v_value) (r0)))),
  ((b_2) # Ptr  |-> b_v)
  **  (store_ptb b_2 b fa 0 pt0 )
  **  ((&((b_v)  # "tree" ->ₛ "key")) # Int  |-> b_v_key)
  **  ((&((b_v)  # "tree" ->ₛ "father")) # Ptr  |-> b_v_father)
  **  ((&((b_v)  # "tree" ->ₛ "value")) # Int  |-> b_v_value)
  **  ((&((b_v)  # "tree" ->ₛ "left")) # Ptr  |-> b_v_left)
  **  (store_tree b_v_left b_v l0 )
  **  ((&((b_v)  # "tree" ->ₛ "right")) # Ptr  |-> b_v_right)
  **  (store_tree b_v_right b_v r0 )
|--
  EX (pt0_2: partial_tree)  (tr0_2: tree)  (b_v_2: Z) ,
  “ (INT_MIN <= x) ”
  &&  “ (x <= INT_MAX) ”
  &&  “ ((combine_tree (pt0_2) ((tree_insert (x) (value) (tr0_2)))) = (tree_insert (x) (value) (tr))) ”
  &&  (store_ptb &((b_v)  # "tree" ->ₛ "right") b b_v 0 pt0_2 )
  **  ((&((b_v)  # "tree" ->ₛ "right")) # Ptr  |-> b_v_2)
  **  (store_tree b_v_2 b_v tr0_2 )
) \/
(
forall (tr: tree) (b: Z) (x: Z) (value: Z) (pt0: partial_tree) (tr0: tree) (l0: tree) (r0: tree) (b_2: Z) (b_v: Z) (fa: Z) (b_v_key: Z) (b_v_father: Z) (b_v_value: Z) (b_v_left: Z)  (PreH1 : (b_v_value <= INT_MAX)) (PreH2 : (b_v_value >= INT_MIN)) (PreH3 : (b_v_key >= INT_MIN)) (PreH4 : (b_v_key < x)) (PreH5 : (x >= b_v_key)) (PreH6 : (INT_MIN <= x)) (PreH7 : (x <= INT_MAX)) (PreH8 : (b_v <> 0)) (PreH9 : ((combine_tree (pt0) ((tree_insert (x) (value) (tr0)))) = (tree_insert (x) (value) (tr)))) (PreH10 : (INT_MIN <= b_v_key)) (PreH11 : (b_v_key <= INT_MAX)) (PreH12 : (b_v_father = fa)) (PreH13 : (tr0 = (make_tree (l0) (b_v_key) (b_v_value) (r0)))),
  ((b_2) # Ptr  |-> b_v)
  **  (store_ptb b_2 b fa 0 pt0 )
  **  ((&((b_v)  # "tree" ->ₛ "key")) # Int  |-> b_v_key)
  **  ((&((b_v)  # "tree" ->ₛ "father")) # Ptr  |-> b_v_father)
  **  ((&((b_v)  # "tree" ->ₛ "value")) # Int  |-> b_v_value)
  **  ((&((b_v)  # "tree" ->ₛ "left")) # Ptr  |-> b_v_left)
  **  (store_tree b_v_left b_v l0 )
|--
  EX (pt0_2: partial_tree) ,
  “ (INT_MIN <= x) ”
  &&  “ (x <= INT_MAX) ”
  &&  “ ((combine_tree (pt0_2) ((tree_insert (x) (value) (r0)))) = (tree_insert (x) (value) (tr))) ”
  &&  (store_ptb &((b_v)  # "tree" ->ₛ "right") b b_v 0 pt0_2 )
).

Definition insert_return_wit_1 :=
(
forall (tr: tree) (b: Z) (x: Z) (value: Z) (pt0: partial_tree) (tr0: tree) (l0: tree) (r0: tree) (b_2: Z) (b_v: Z) (fa: Z) (b_v_key: Z) (b_v_father: Z) (b_v_value: Z) (b_v_left: Z) (b_v_right: Z)  (PreH1 : (b_v_key >= x)) (PreH2 : (x >= b_v_key)) (PreH3 : (INT_MIN <= x)) (PreH4 : (x <= INT_MAX)) (PreH5 : (b_v <> 0)) (PreH6 : ((combine_tree (pt0) ((tree_insert (x) (value) (tr0)))) = (tree_insert (x) (value) (tr)))) (PreH7 : (INT_MIN <= b_v_key)) (PreH8 : (b_v_key <= INT_MAX)) (PreH9 : (b_v_father = fa)) (PreH10 : (tr0 = (make_tree (l0) (b_v_key) (b_v_value) (r0)))),
  ((b_2) # Ptr  |-> b_v)
  **  (store_ptb b_2 b fa 0 pt0 )
  **  ((&((b_v)  # "tree" ->ₛ "key")) # Int  |-> b_v_key)
  **  ((&((b_v)  # "tree" ->ₛ "father")) # Ptr  |-> b_v_father)
  **  ((&((b_v)  # "tree" ->ₛ "value")) # Int  |-> value)
  **  ((&((b_v)  # "tree" ->ₛ "left")) # Ptr  |-> b_v_left)
  **  (store_tree b_v_left b_v l0 )
  **  ((&((b_v)  # "tree" ->ₛ "right")) # Ptr  |-> b_v_right)
  **  (store_tree b_v_right b_v r0 )
|--
  EX (b_v_2: Z) ,
  ((b) # Ptr  |-> b_v_2)
  **  (store_tree b_v_2 0 (tree_insert (x) (value) (tr)) )
) \/
(
forall (tr: tree) (b: Z) (x: Z) (value: Z) (pt0: partial_tree) (tr0: tree) (l0: tree) (r0: tree) (b_2: Z) (b_v: Z) (fa: Z) (b_v_key: Z) (b_v_father: Z) (b_v_value: Z) (b_v_left: Z) (b_v_right: Z)  (PreH1 : (value <= INT_MAX)) (PreH2 : (value >= INT_MIN)) (PreH3 : (b_v_key >= INT_MIN)) (PreH4 : (b_v_key >= x)) (PreH5 : (x >= b_v_key)) (PreH6 : (INT_MIN <= x)) (PreH7 : (x <= INT_MAX)) (PreH8 : (b_v <> 0)) (PreH9 : ((combine_tree (pt0) ((tree_insert (x) (value) (tr0)))) = (tree_insert (x) (value) (tr)))) (PreH10 : (INT_MIN <= b_v_key)) (PreH11 : (b_v_key <= INT_MAX)) (PreH12 : (b_v_father = fa)) (PreH13 : (tr0 = (make_tree (l0) (b_v_key) (b_v_value) (r0)))),
  ((b_2) # Ptr  |-> b_v)
  **  (store_ptb b_2 b fa 0 pt0 )
  **  ((&((b_v)  # "tree" ->ₛ "key")) # Int  |-> b_v_key)
  **  ((&((b_v)  # "tree" ->ₛ "father")) # Ptr  |-> b_v_father)
  **  ((&((b_v)  # "tree" ->ₛ "value")) # Int  |-> value)
  **  ((&((b_v)  # "tree" ->ₛ "left")) # Ptr  |-> b_v_left)
  **  (store_tree b_v_left b_v l0 )
  **  ((&((b_v)  # "tree" ->ₛ "right")) # Ptr  |-> b_v_right)
  **  (store_tree b_v_right b_v r0 )
|--
  EX (b_v_2: Z) ,
  ((b) # Ptr  |-> b_v_2)
  **  (store_tree b_v_2 0 (tree_insert (x) (value) (tr)) )
).

Definition insert_return_wit_2 :=
(
forall (tr: tree) (b: Z) (x: Z) (value: Z) (pt0: partial_tree) (tr0: tree) (fa: Z) (b_2: Z) (b_v: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (b_v = 0)) (PreH3 : (INT_MIN <= x)) (PreH4 : (x <= INT_MAX)) (PreH5 : ((combine_tree (pt0) ((tree_insert (x) (value) (tr0)))) = (tree_insert (x) (value) (tr)))),
  ((&((retval)  # "tree" ->ₛ "key")) # Int  |-> x)
  **  ((&((retval)  # "tree" ->ₛ "value")) # Int  |-> value)
  **  ((&((retval)  # "tree" ->ₛ "left")) # Ptr  |-> 0)
  **  ((&((retval)  # "tree" ->ₛ "right")) # Ptr  |-> 0)
  **  ((&((retval)  # "tree" ->ₛ "father")) # Ptr  |-> fa)
  **  (store_ptb b_2 b fa 0 pt0 )
  **  ((b_2) # Ptr  |-> retval)
  **  (store_tree b_v fa tr0 )
|--
  EX (b_v_2: Z) ,
  ((b) # Ptr  |-> b_v_2)
  **  (store_tree b_v_2 0 (tree_insert (x) (value) (tr)) )
) \/
(
forall (tr: tree) (b: Z) (x: Z) (value: Z) (pt0: partial_tree) (tr0: tree) (fa: Z) (b_2: Z) (b_v: Z) (retval: Z)  (PreH1 : (value <= INT_MAX)) (PreH2 : (value >= INT_MIN)) (PreH3 : (x >= INT_MIN)) (PreH4 : (retval <> 0)) (PreH5 : (b_v = 0)) (PreH6 : (INT_MIN <= x)) (PreH7 : (x <= INT_MAX)) (PreH8 : ((combine_tree (pt0) ((tree_insert (x) (value) (tr0)))) = (tree_insert (x) (value) (tr)))),
  ((&((retval)  # "tree" ->ₛ "key")) # Int  |-> x)
  **  ((&((retval)  # "tree" ->ₛ "value")) # Int  |-> value)
  **  ((&((retval)  # "tree" ->ₛ "left")) # Ptr  |-> 0)
  **  ((&((retval)  # "tree" ->ₛ "right")) # Ptr  |-> 0)
  **  ((&((retval)  # "tree" ->ₛ "father")) # Ptr  |-> fa)
  **  (store_ptb b_2 b fa 0 pt0 )
  **  ((b_2) # Ptr  |-> retval)
  **  (store_tree b_v fa tr0 )
|--
  EX (b_v_2: Z) ,
  ((b) # Ptr  |-> b_v_2)
  **  (store_tree b_v_2 0 (tree_insert (x) (value) (tr)) )
).

Definition insert_partial_solve_wit_1 :=
forall (tr: tree) (b: Z) (x: Z) (value: Z) (pt0: partial_tree) (tr0: tree) (fa: Z) (b_2: Z) (b_v: Z)  (PreH1 : (b_v = 0)) (PreH2 : (INT_MIN <= x)) (PreH3 : (x <= INT_MAX)) (PreH4 : ((combine_tree (pt0) ((tree_insert (x) (value) (tr0)))) = (tree_insert (x) (value) (tr)))),
  (store_ptb b_2 b fa 0 pt0 )
  **  ((b_2) # Ptr  |-> b_v)
  **  (store_tree b_v fa tr0 )
|--
  “ (b_v = 0) ”
  &&  “ (INT_MIN <= x) ”
  &&  “ (x <= INT_MAX) ”
  &&  “ ((combine_tree (pt0) ((tree_insert (x) (value) (tr0)))) = (tree_insert (x) (value) (tr))) ”
  &&  (store_ptb b_2 b fa 0 pt0 )
  **  ((b_2) # Ptr  |-> b_v)
  **  (store_tree b_v fa tr0 )
.

(* Shallow FunAssertion specs for insert. *)
Definition insert_sig : FuncSig := ([ *  * struct "tree"; i32; i32], void)%ctype.

Definition insert_low_level_spec : naive_C_Rules.Spec insert_sig :=
  fun F =>
ALL (tr: tree),
HoareFun ([ *  * struct "tree"; i32; i32], void)%ctype
  (fun '((_ as b), ((_ as x), (_ as value))) =>
  (EX (b_v: Z) ,
  “ (INT_MIN <= x) ”
  &&  “ (x <= INT_MAX) ”
  &&  ((b) # Ptr  |-> b_v)
  **  (store_tree b_v 0 tr )))
  (fun '((_ as b), ((_ as x), (_ as value))) (_ : unit) =>
  (EX (b_v_2: Z) ,
  ((b) # Ptr  |-> b_v_2)
  **  (store_tree b_v_2 0 (tree_insert (x) (value) (tr)) )))
  F.

Definition insert_high_level_spec : naive_C_Rules.Spec insert_sig :=
  fun F =>
ALL (m: mapping),
HoareFun ([ *  * struct "tree"; i32; i32], void)%ctype
  (fun '((_ as b), ((_ as x), (_ as value))) =>
  (EX (b_v: Z) ,
  “ (INT_MIN <= x) ”
  &&  “ (x <= INT_MAX) ”
  &&  ((b) # Ptr  |-> b_v)
  **  (Bst.store_map b_v m )))
  (fun '((_ as b), ((_ as x), (_ as value))) (_ : unit) =>
  (EX (b_v_2: Z) ,
  ((b) # Ptr  |-> b_v_2)
  **  (Bst.store_map b_v_2 (map_insert (x) (value) (m)) )))
  F.

Definition insert_low_level_spec_entail_high_level_spec :=
forall (m: mapping) (b: Z) (x: Z) (value: Z) ,
  (EX (b_v: Z) ,
  “ (INT_MIN <= x) ”
  &&  “ (x <= INT_MAX) ”
  &&  ((b) # Ptr  |-> b_v)
  **  (Bst.store_map b_v m ))
|--
EX (tr: tree) ,
  (EX (b_v_3: Z) ,
  “ (INT_MIN <= x) ”
  &&  “ (x <= INT_MAX) ”
  &&  ((b) # Ptr  |-> b_v_3)
  **  (store_tree b_v_3 0 tr ))
  **
  (  (EX (b_v_4: Z) ,
  ((b) # Ptr  |-> b_v_4)
  **  (store_tree b_v_4 0 (tree_insert (x) (value) (tr)) ))
  -*
  (EX (b_v_2: Z) ,
  ((b) # Ptr  |-> b_v_2)
  **  (Bst.store_map b_v_2 (map_insert (x) (value) (m)) )))
.

Module Type VC_Correct.

Include bst_fp_Strategy_Correct.

Axiom proof_of_insert_safety_wit_1 : insert_safety_wit_1.
Axiom proof_of_insert_safety_wit_2 : insert_safety_wit_2.
Axiom proof_of_insert_safety_wit_3 : insert_safety_wit_3.
Axiom proof_of_insert_safety_wit_4 : insert_safety_wit_4.
Axiom proof_of_insert_safety_wit_5 : insert_safety_wit_5.
Axiom proof_of_insert_entail_wit_1 : insert_entail_wit_1.
Axiom proof_of_insert_entail_wit_2 : insert_entail_wit_2.
Axiom proof_of_insert_entail_wit_3_1 : insert_entail_wit_3_1.
Axiom proof_of_insert_entail_wit_3_2 : insert_entail_wit_3_2.
Axiom proof_of_insert_return_wit_1 : insert_return_wit_1.
Axiom proof_of_insert_return_wit_2 : insert_return_wit_2.
Axiom proof_of_insert_partial_solve_wit_1 : insert_partial_solve_wit_1.
Axiom proof_of_insert_low_level_spec_entail_high_level_spec : insert_low_level_spec_entail_high_level_spec.

End VC_Correct.
