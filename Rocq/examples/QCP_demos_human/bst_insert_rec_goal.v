From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_human.bst_lib.
Import get_right_most.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_human Require Import bst_strategy_goal.
From SimpleC.EE.QCP_demos_human Require Import bst_strategy_proof.

Module Specs.
Module insert.
Definition low_level_spec : naive_C_Rules.Spec ([ * struct "tree"; i32; i32],  * struct "tree")%ctype :=
  fun F =>
ALL (tr: tree),
HoareFun ([ * struct "tree"; i32; i32],  * struct "tree")%ctype
  (fun '((_ as b), ((_ as x), (_ as value))) =>
  (“ (INT_MIN <= x) ”
  &&  “ (x <= INT_MAX) ”
  &&  (store_tree b tr )))
  (fun '((_ as b), ((_ as x), (_ as value))) retval =>
  ((store_tree retval (tree_insert (x) (value) (tr)) )))
  F.
Definition high_level_spec : naive_C_Rules.Spec ([ * struct "tree"; i32; i32],  * struct "tree")%ctype :=
  fun F =>
ALL (m: mapping),
HoareFun ([ * struct "tree"; i32; i32],  * struct "tree")%ctype
  (fun '((_ as b), ((_ as x), (_ as value))) =>
  (“ (INT_MIN <= x) ”
  &&  “ (x <= INT_MAX) ”
  &&  (Bst.store_map b m )))
  (fun '((_ as b), ((_ as x), (_ as value))) retval =>
  ((Bst.store_map retval (map_insert (x) (value) (m)) )))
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
  **  ((&((retval)  # "tree" ->ₛ "right")) # Ptr  |->_)))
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
forall (tr: tree) (b: Z) (x: Z) (value: Z)  (PreH1 : (INT_MIN <= x)) (PreH2 : (x <= INT_MAX)),
  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  (store_tree b tr )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition insert_safety_wit_2 :=
forall (tr: tree) (b: Z) (x: Z) (value: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (b = 0)) (PreH3 : (INT_MIN <= x)) (PreH4 : (x <= INT_MAX)),
  ((&((retval)  # "tree" ->ₛ "key")) # Int  |-> x)
  **  ((&((retval)  # "tree" ->ₛ "value")) # Int  |-> value)
  **  ((&((retval)  # "tree" ->ₛ "left")) # Ptr  |->_)
  **  ((&((retval)  # "tree" ->ₛ "right")) # Ptr  |->_)
  **  ((( &( "b" ) )) # Ptr  |-> retval)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  (store_tree b tr )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition insert_safety_wit_3 :=
forall (tr: tree) (b: Z) (x: Z) (value: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (b = 0)) (PreH3 : (INT_MIN <= x)) (PreH4 : (x <= INT_MAX)),
  ((&((retval)  # "tree" ->ₛ "key")) # Int  |-> x)
  **  ((&((retval)  # "tree" ->ₛ "value")) # Int  |-> value)
  **  ((&((retval)  # "tree" ->ₛ "left")) # Ptr  |-> 0)
  **  ((&((retval)  # "tree" ->ₛ "right")) # Ptr  |->_)
  **  ((( &( "b" ) )) # Ptr  |-> retval)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  (store_tree b tr )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition insert_return_wit_1 :=
(
forall (tr: tree) (b: Z) (x: Z) (value: Z) (l0: tree) (r0: tree) (b_key: Z) (b_value: Z) (b_left: Z) (b_right: Z)  (PreH1 : (b_key >= x)) (PreH2 : (x >= b_key)) (PreH3 : (INT_MIN <= b_key)) (PreH4 : (b_key <= INT_MAX)) (PreH5 : (tr = (make_tree (l0) (b_key) (b_value) (r0)))) (PreH6 : (b <> 0)) (PreH7 : (INT_MIN <= x)) (PreH8 : (x <= INT_MAX)),
  ((&((b)  # "tree" ->ₛ "key")) # Int  |-> b_key)
  **  ((&((b)  # "tree" ->ₛ "value")) # Int  |-> value)
  **  ((&((b)  # "tree" ->ₛ "left")) # Ptr  |-> b_left)
  **  (store_tree b_left l0 )
  **  ((&((b)  # "tree" ->ₛ "right")) # Ptr  |-> b_right)
  **  (store_tree b_right r0 )
|--
  (store_tree b (tree_insert (x) (value) (tr)) )
) \/
(
forall (tr: tree) (b: Z) (x: Z) (value: Z) (l0: tree) (r0: tree) (b_key: Z) (b_value: Z) (b_left: Z) (b_right: Z)  (PreH1 : (value <= INT_MAX)) (PreH2 : (value >= INT_MIN)) (PreH3 : (b_key >= INT_MIN)) (PreH4 : (b_key >= x)) (PreH5 : (x >= b_key)) (PreH6 : (INT_MIN <= b_key)) (PreH7 : (b_key <= INT_MAX)) (PreH8 : (tr = (make_tree (l0) (b_key) (b_value) (r0)))) (PreH9 : (b <> 0)) (PreH10 : (INT_MIN <= x)) (PreH11 : (x <= INT_MAX)),
  ((&((b)  # "tree" ->ₛ "key")) # Int  |-> b_key)
  **  ((&((b)  # "tree" ->ₛ "value")) # Int  |-> value)
  **  ((&((b)  # "tree" ->ₛ "left")) # Ptr  |-> b_left)
  **  (store_tree b_left l0 )
  **  ((&((b)  # "tree" ->ₛ "right")) # Ptr  |-> b_right)
  **  (store_tree b_right r0 )
|--
  (store_tree b (tree_insert (x) (value) (tr)) )
).

Definition insert_return_wit_1_split_goal_spatial :=
forall (tr: tree) (b: Z) (x: Z) (value: Z) (l0: tree) (r0: tree) (b_key: Z) (b_value: Z) (b_left: Z) (b_right: Z)  (PreH1 : (value <= INT_MAX)) (PreH2 : (value >= INT_MIN)) (PreH3 : (b_key >= INT_MIN)) (PreH4 : (b_key >= x)) (PreH5 : (x >= b_key)) (PreH6 : (INT_MIN <= b_key)) (PreH7 : (b_key <= INT_MAX)) (PreH8 : (tr = (make_tree (l0) (b_key) (b_value) (r0)))) (PreH9 : (b <> 0)) (PreH10 : (INT_MIN <= x)) (PreH11 : (x <= INT_MAX)),
  ((&((b)  # "tree" ->ₛ "key")) # Int  |-> b_key)
  **  ((&((b)  # "tree" ->ₛ "value")) # Int  |-> value)
  **  ((&((b)  # "tree" ->ₛ "left")) # Ptr  |-> b_left)
  **  (store_tree b_left l0 )
  **  ((&((b)  # "tree" ->ₛ "right")) # Ptr  |-> b_right)
  **  (store_tree b_right r0 )
|--
  (store_tree b (tree_insert (x) (value) (tr)) )
.

Definition insert_return_wit_2 :=
(
forall (tr: tree) (b: Z) (x: Z) (value: Z) (l0: tree) (r0: tree) (b_key: Z) (b_value: Z) (b_left: Z) (retval: Z)  (PreH1 : (b_key < x)) (PreH2 : (x >= b_key)) (PreH3 : (INT_MIN <= b_key)) (PreH4 : (b_key <= INT_MAX)) (PreH5 : (tr = (make_tree (l0) (b_key) (b_value) (r0)))) (PreH6 : (b <> 0)) (PreH7 : (INT_MIN <= x)) (PreH8 : (x <= INT_MAX)),
  (store_tree retval (tree_insert (x) (value) (r0)) )
  **  ((&((b)  # "tree" ->ₛ "key")) # Int  |-> b_key)
  **  ((&((b)  # "tree" ->ₛ "value")) # Int  |-> b_value)
  **  ((&((b)  # "tree" ->ₛ "left")) # Ptr  |-> b_left)
  **  (store_tree b_left l0 )
  **  ((&((b)  # "tree" ->ₛ "right")) # Ptr  |-> retval)
|--
  (store_tree b (tree_insert (x) (value) (tr)) )
) \/
(
forall (tr: tree) (b: Z) (x: Z) (value: Z) (l0: tree) (r0: tree) (b_key: Z) (b_value: Z) (b_left: Z) (retval: Z)  (PreH1 : (b_value <= INT_MAX)) (PreH2 : (b_value >= INT_MIN)) (PreH3 : (b_key >= INT_MIN)) (PreH4 : (b_key < x)) (PreH5 : (x >= b_key)) (PreH6 : (INT_MIN <= b_key)) (PreH7 : (b_key <= INT_MAX)) (PreH8 : (tr = (make_tree (l0) (b_key) (b_value) (r0)))) (PreH9 : (b <> 0)) (PreH10 : (INT_MIN <= x)) (PreH11 : (x <= INT_MAX)),
  (store_tree retval (tree_insert (x) (value) (r0)) )
  **  ((&((b)  # "tree" ->ₛ "key")) # Int  |-> b_key)
  **  ((&((b)  # "tree" ->ₛ "value")) # Int  |-> b_value)
  **  ((&((b)  # "tree" ->ₛ "left")) # Ptr  |-> b_left)
  **  (store_tree b_left l0 )
  **  ((&((b)  # "tree" ->ₛ "right")) # Ptr  |-> retval)
|--
  (store_tree b (tree_insert (x) (value) (tr)) )
).

Definition insert_return_wit_2_split_goal_spatial :=
forall (tr: tree) (b: Z) (x: Z) (value: Z) (l0: tree) (r0: tree) (b_key: Z) (b_value: Z) (b_left: Z) (retval: Z)  (PreH1 : (b_value <= INT_MAX)) (PreH2 : (b_value >= INT_MIN)) (PreH3 : (b_key >= INT_MIN)) (PreH4 : (b_key < x)) (PreH5 : (x >= b_key)) (PreH6 : (INT_MIN <= b_key)) (PreH7 : (b_key <= INT_MAX)) (PreH8 : (tr = (make_tree (l0) (b_key) (b_value) (r0)))) (PreH9 : (b <> 0)) (PreH10 : (INT_MIN <= x)) (PreH11 : (x <= INT_MAX)),
  (store_tree retval (tree_insert (x) (value) (r0)) )
  **  ((&((b)  # "tree" ->ₛ "key")) # Int  |-> b_key)
  **  ((&((b)  # "tree" ->ₛ "value")) # Int  |-> b_value)
  **  ((&((b)  # "tree" ->ₛ "left")) # Ptr  |-> b_left)
  **  (store_tree b_left l0 )
  **  ((&((b)  # "tree" ->ₛ "right")) # Ptr  |-> retval)
|--
  (store_tree b (tree_insert (x) (value) (tr)) )
.

Definition insert_return_wit_3 :=
(
forall (tr: tree) (b: Z) (x: Z) (value: Z) (l0: tree) (r0: tree) (b_key: Z) (b_value: Z) (b_right: Z) (retval: Z)  (PreH1 : (x < b_key)) (PreH2 : (INT_MIN <= b_key)) (PreH3 : (b_key <= INT_MAX)) (PreH4 : (tr = (make_tree (l0) (b_key) (b_value) (r0)))) (PreH5 : (b <> 0)) (PreH6 : (INT_MIN <= x)) (PreH7 : (x <= INT_MAX)),
  (store_tree retval (tree_insert (x) (value) (l0)) )
  **  ((&((b)  # "tree" ->ₛ "key")) # Int  |-> b_key)
  **  ((&((b)  # "tree" ->ₛ "value")) # Int  |-> b_value)
  **  ((&((b)  # "tree" ->ₛ "left")) # Ptr  |-> retval)
  **  ((&((b)  # "tree" ->ₛ "right")) # Ptr  |-> b_right)
  **  (store_tree b_right r0 )
|--
  (store_tree b (tree_insert (x) (value) (tr)) )
) \/
(
forall (tr: tree) (b: Z) (x: Z) (value: Z) (l0: tree) (r0: tree) (b_key: Z) (b_value: Z) (b_right: Z) (retval: Z)  (PreH1 : (b_value <= INT_MAX)) (PreH2 : (b_value >= INT_MIN)) (PreH3 : (b_key >= INT_MIN)) (PreH4 : (x < b_key)) (PreH5 : (INT_MIN <= b_key)) (PreH6 : (b_key <= INT_MAX)) (PreH7 : (tr = (make_tree (l0) (b_key) (b_value) (r0)))) (PreH8 : (b <> 0)) (PreH9 : (INT_MIN <= x)) (PreH10 : (x <= INT_MAX)),
  (store_tree retval (tree_insert (x) (value) (l0)) )
  **  ((&((b)  # "tree" ->ₛ "key")) # Int  |-> b_key)
  **  ((&((b)  # "tree" ->ₛ "value")) # Int  |-> b_value)
  **  ((&((b)  # "tree" ->ₛ "left")) # Ptr  |-> retval)
  **  ((&((b)  # "tree" ->ₛ "right")) # Ptr  |-> b_right)
  **  (store_tree b_right r0 )
|--
  (store_tree b (tree_insert (x) (value) (tr)) )
).

Definition insert_return_wit_3_split_goal_spatial :=
forall (tr: tree) (b: Z) (x: Z) (value: Z) (l0: tree) (r0: tree) (b_key: Z) (b_value: Z) (b_right: Z) (retval: Z)  (PreH1 : (b_value <= INT_MAX)) (PreH2 : (b_value >= INT_MIN)) (PreH3 : (b_key >= INT_MIN)) (PreH4 : (x < b_key)) (PreH5 : (INT_MIN <= b_key)) (PreH6 : (b_key <= INT_MAX)) (PreH7 : (tr = (make_tree (l0) (b_key) (b_value) (r0)))) (PreH8 : (b <> 0)) (PreH9 : (INT_MIN <= x)) (PreH10 : (x <= INT_MAX)),
  (store_tree retval (tree_insert (x) (value) (l0)) )
  **  ((&((b)  # "tree" ->ₛ "key")) # Int  |-> b_key)
  **  ((&((b)  # "tree" ->ₛ "value")) # Int  |-> b_value)
  **  ((&((b)  # "tree" ->ₛ "left")) # Ptr  |-> retval)
  **  ((&((b)  # "tree" ->ₛ "right")) # Ptr  |-> b_right)
  **  (store_tree b_right r0 )
|--
  (store_tree b (tree_insert (x) (value) (tr)) )
.

Definition insert_return_wit_4 :=
(
forall (tr: tree) (b: Z) (x: Z) (value: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (b = 0)) (PreH3 : (INT_MIN <= x)) (PreH4 : (x <= INT_MAX)),
  ((&((retval)  # "tree" ->ₛ "key")) # Int  |-> x)
  **  ((&((retval)  # "tree" ->ₛ "value")) # Int  |-> value)
  **  ((&((retval)  # "tree" ->ₛ "left")) # Ptr  |-> 0)
  **  ((&((retval)  # "tree" ->ₛ "right")) # Ptr  |-> 0)
  **  (store_tree b tr )
|--
  (store_tree retval (tree_insert (x) (value) (tr)) )
) \/
(
forall (tr: tree) (b: Z) (x: Z) (value: Z) (retval: Z)  (PreH1 : (value <= INT_MAX)) (PreH2 : (value >= INT_MIN)) (PreH3 : (x >= INT_MIN)) (PreH4 : (retval <> 0)) (PreH5 : (b = 0)) (PreH6 : (INT_MIN <= x)) (PreH7 : (x <= INT_MAX)),
  ((&((retval)  # "tree" ->ₛ "key")) # Int  |-> x)
  **  ((&((retval)  # "tree" ->ₛ "value")) # Int  |-> value)
  **  ((&((retval)  # "tree" ->ₛ "left")) # Ptr  |-> 0)
  **  ((&((retval)  # "tree" ->ₛ "right")) # Ptr  |-> 0)
  **  (store_tree b tr )
|--
  (store_tree retval (tree_insert (x) (value) (tr)) )
).

Definition insert_return_wit_4_split_goal_spatial :=
forall (tr: tree) (b: Z) (x: Z) (value: Z) (retval: Z)  (PreH1 : (value <= INT_MAX)) (PreH2 : (value >= INT_MIN)) (PreH3 : (x >= INT_MIN)) (PreH4 : (retval <> 0)) (PreH5 : (b = 0)) (PreH6 : (INT_MIN <= x)) (PreH7 : (x <= INT_MAX)),
  ((&((retval)  # "tree" ->ₛ "key")) # Int  |-> x)
  **  ((&((retval)  # "tree" ->ₛ "value")) # Int  |-> value)
  **  ((&((retval)  # "tree" ->ₛ "left")) # Ptr  |-> 0)
  **  ((&((retval)  # "tree" ->ₛ "right")) # Ptr  |-> 0)
  **  (store_tree b tr )
|--
  (store_tree retval (tree_insert (x) (value) (tr)) )
.

Definition insert_partial_solve_wit_1 :=
forall (tr: tree) (b: Z) (x: Z)  (PreH1 : (b = 0)) (PreH2 : (INT_MIN <= x)) (PreH3 : (x <= INT_MAX)),
  (store_tree b tr )
|--
  “ (b = 0) ”
  &&  “ (INT_MIN <= x) ”
  &&  “ (x <= INT_MAX) ”
  &&  (store_tree b tr )
.

Definition insert_partial_solve_wit_2 :=
forall (tr: tree) (b: Z) (x: Z)  (PreH1 : (b <> 0)) (PreH2 : (INT_MIN <= x)) (PreH3 : (x <= INT_MAX)),
  (store_tree b tr )
|--
  “ (b <> 0) ”
  &&  “ (b <> 0) ”
  &&  “ (INT_MIN <= x) ”
  &&  “ (x <= INT_MAX) ”
  &&  (store_tree b tr )
.

Definition insert_partial_solve_wit_3 :=
forall (tr: tree) (b: Z) (x: Z) (l0: tree) (r0: tree) (b_key: Z) (b_value: Z) (b_left: Z) (b_right: Z)  (PreH1 : (x < b_key)) (PreH2 : (INT_MIN <= b_key)) (PreH3 : (b_key <= INT_MAX)) (PreH4 : (tr = (make_tree (l0) (b_key) (b_value) (r0)))) (PreH5 : (b <> 0)) (PreH6 : (INT_MIN <= x)) (PreH7 : (x <= INT_MAX)),
  ((&((b)  # "tree" ->ₛ "key")) # Int  |-> b_key)
  **  ((&((b)  # "tree" ->ₛ "value")) # Int  |-> b_value)
  **  ((&((b)  # "tree" ->ₛ "left")) # Ptr  |-> b_left)
  **  (store_tree b_left l0 )
  **  ((&((b)  # "tree" ->ₛ "right")) # Ptr  |-> b_right)
  **  (store_tree b_right r0 )
|--
  “ (INT_MIN <= x) ”
  &&  “ (x <= INT_MAX) ”
  &&  “ (x < b_key) ”
  &&  “ (INT_MIN <= b_key) ”
  &&  “ (b_key <= INT_MAX) ”
  &&  “ (tr = (make_tree (l0) (b_key) (b_value) (r0))) ”
  &&  “ (b <> 0) ”
  &&  “ (INT_MIN <= x) ”
  &&  “ (x <= INT_MAX) ”
  &&  (store_tree b_left l0 )
  **  ((&((b)  # "tree" ->ₛ "key")) # Int  |-> b_key)
  **  ((&((b)  # "tree" ->ₛ "value")) # Int  |-> b_value)
  **  ((&((b)  # "tree" ->ₛ "left")) # Ptr  |-> b_left)
  **  ((&((b)  # "tree" ->ₛ "right")) # Ptr  |-> b_right)
  **  (store_tree b_right r0 )
.

Definition insert_partial_solve_wit_4 :=
forall (tr: tree) (b: Z) (x: Z) (l0: tree) (r0: tree) (b_key: Z) (b_value: Z) (b_left: Z) (b_right: Z)  (PreH1 : (b_key < x)) (PreH2 : (x >= b_key)) (PreH3 : (INT_MIN <= b_key)) (PreH4 : (b_key <= INT_MAX)) (PreH5 : (tr = (make_tree (l0) (b_key) (b_value) (r0)))) (PreH6 : (b <> 0)) (PreH7 : (INT_MIN <= x)) (PreH8 : (x <= INT_MAX)),
  ((&((b)  # "tree" ->ₛ "key")) # Int  |-> b_key)
  **  ((&((b)  # "tree" ->ₛ "value")) # Int  |-> b_value)
  **  ((&((b)  # "tree" ->ₛ "left")) # Ptr  |-> b_left)
  **  (store_tree b_left l0 )
  **  ((&((b)  # "tree" ->ₛ "right")) # Ptr  |-> b_right)
  **  (store_tree b_right r0 )
|--
  “ (INT_MIN <= x) ”
  &&  “ (x <= INT_MAX) ”
  &&  “ (b_key < x) ”
  &&  “ (x >= b_key) ”
  &&  “ (INT_MIN <= b_key) ”
  &&  “ (b_key <= INT_MAX) ”
  &&  “ (tr = (make_tree (l0) (b_key) (b_value) (r0))) ”
  &&  “ (b <> 0) ”
  &&  “ (INT_MIN <= x) ”
  &&  “ (x <= INT_MAX) ”
  &&  (store_tree b_right r0 )
  **  ((&((b)  # "tree" ->ₛ "key")) # Int  |-> b_key)
  **  ((&((b)  # "tree" ->ₛ "value")) # Int  |-> b_value)
  **  ((&((b)  # "tree" ->ₛ "left")) # Ptr  |-> b_left)
  **  (store_tree b_left l0 )
  **  ((&((b)  # "tree" ->ₛ "right")) # Ptr  |-> b_right)
.

Definition insert_which_implies_wit_1 :=
(
forall (tr: tree) (tr0: tree) (b: Z)  (PreH1 : (b <> 0)),
  (store_tree b tr0 )
|--
  EX (l0: tree)  (r0: tree)  (b_key: Z)  (b_value: Z)  (b_left: Z)  (b_right: Z) ,
  “ (INT_MIN <= b_key) ”
  &&  “ (b_key <= INT_MAX) ”
  &&  “ (tr0 = (make_tree (l0) (b_key) (b_value) (r0))) ”
  &&  ((&((b)  # "tree" ->ₛ "key")) # Int  |-> b_key)
  **  ((&((b)  # "tree" ->ₛ "value")) # Int  |-> b_value)
  **  ((&((b)  # "tree" ->ₛ "left")) # Ptr  |-> b_left)
  **  (store_tree b_left l0 )
  **  ((&((b)  # "tree" ->ₛ "right")) # Ptr  |-> b_right)
  **  (store_tree b_right r0 )
) \/
(
forall (tr: tree) (tr0: tree) (b: Z)  (PreH1 : (b <> 0)),
  (store_tree b tr0 )
|--
  EX (l0: tree)  (r0: tree)  (b_key: Z)  (b_value: Z)  (b_left: Z)  (b_right: Z) ,
  “ (INT_MIN <= b_key) ”
  &&  “ (b_key <= INT_MAX) ”
  &&  “ (tr0 = (make_tree (l0) (b_key) (b_value) (r0))) ”
  &&  ((&((b)  # "tree" ->ₛ "key")) # Int  |-> b_key)
  **  ((&((b)  # "tree" ->ₛ "value")) # Int  |-> b_value)
  **  ((&((b)  # "tree" ->ₛ "left")) # Ptr  |-> b_left)
  **  (store_tree b_left l0 )
  **  ((&((b)  # "tree" ->ₛ "right")) # Ptr  |-> b_right)
  **  (store_tree b_right r0 )
).

(* Shallow FunAssertion specs for insert. *)
Definition insert_sig : FuncSig := ([ * struct "tree"; i32; i32],  * struct "tree")%ctype.

Definition insert_low_level_spec : naive_C_Rules.Spec insert_sig :=
  fun F =>
ALL (tr: tree),
HoareFun ([ * struct "tree"; i32; i32],  * struct "tree")%ctype
  (fun '((_ as b), ((_ as x), (_ as value))) =>
  (“ (INT_MIN <= x) ”
  &&  “ (x <= INT_MAX) ”
  &&  (store_tree b tr )))
  (fun '((_ as b), ((_ as x), (_ as value))) retval =>
  ((store_tree retval (tree_insert (x) (value) (tr)) )))
  F.

Definition insert_high_level_spec : naive_C_Rules.Spec insert_sig :=
  fun F =>
ALL (m: mapping),
HoareFun ([ * struct "tree"; i32; i32],  * struct "tree")%ctype
  (fun '((_ as b), ((_ as x), (_ as value))) =>
  (“ (INT_MIN <= x) ”
  &&  “ (x <= INT_MAX) ”
  &&  (Bst.store_map b m )))
  (fun '((_ as b), ((_ as x), (_ as value))) retval =>
  ((Bst.store_map retval (map_insert (x) (value) (m)) )))
  F.

Definition insert_low_level_spec_entail_high_level_spec :=
forall (m: mapping) (b: Z) (x: Z) (value: Z) ,
  (“ (INT_MIN <= x) ”
  &&  “ (x <= INT_MAX) ”
  &&  (Bst.store_map b m ))
|--
EX (tr: tree) ,
  (“ (INT_MIN <= x) ”
  &&  “ (x <= INT_MAX) ”
  &&  (store_tree b tr ))
  **
  (ALL (retval: Z),
  ((store_tree retval (tree_insert (x) (value) (tr)) ))
  -*
  ((Bst.store_map retval (map_insert (x) (value) (m)) )))
.

Module Type VC_Correct.

Include bst_Strategy_Correct.

Axiom proof_of_insert_safety_wit_1 : insert_safety_wit_1.
Axiom proof_of_insert_safety_wit_2 : insert_safety_wit_2.
Axiom proof_of_insert_safety_wit_3 : insert_safety_wit_3.
Axiom proof_of_insert_return_wit_1 : insert_return_wit_1.
Axiom proof_of_insert_return_wit_2 : insert_return_wit_2.
Axiom proof_of_insert_return_wit_3 : insert_return_wit_3.
Axiom proof_of_insert_return_wit_4 : insert_return_wit_4.
Axiom proof_of_insert_partial_solve_wit_1 : insert_partial_solve_wit_1.
Axiom proof_of_insert_partial_solve_wit_2 : insert_partial_solve_wit_2.
Axiom proof_of_insert_partial_solve_wit_3 : insert_partial_solve_wit_3.
Axiom proof_of_insert_partial_solve_wit_4 : insert_partial_solve_wit_4.
Axiom proof_of_insert_which_implies_wit_1 : insert_which_implies_wit_1.
Axiom proof_of_insert_low_level_spec_entail_high_level_spec : insert_low_level_spec_entail_high_level_spec.

End VC_Correct.
