From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.QCP_demos_LLM Require Import bst_insert_rec_c_program.
From SimpleC.EE.QCP_demos_LLM Require Import bst_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import bst_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import bst_insert_rec_c_program_spec.
Import bst_insert_rec_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_LLM.bst_lib.
Import get_right_most.
Local Open Scope sac_scope.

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
  ((&(((RE_const (retval) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> x)
  **  ((&(((RE_const (retval) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> value)
  **  ((&(((RE_const (retval) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |->_)
  **  ((&(((RE_const (retval) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |->_)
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
  ((&(((RE_const (retval) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> x)
  **  ((&(((RE_const (retval) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> value)
  **  ((&(((RE_const (retval) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> 0)
  **  ((&(((RE_const (retval) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |->_)
  **  ((( &( "b" ) )) # Ptr  |-> retval)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  (store_tree b tr )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition insert_entail_wit_1 :=
(
forall (tr: tree) (b: Z) (x: Z)  (PreH1 : (b <> 0)) (PreH2 : (INT_MIN <= x)) (PreH3 : (x <= INT_MAX)),
  (store_tree b tr )
|--
  EX (tr0: tree)  (l0: tree)  (r0: tree)  (b_key: Z)  (b_value: Z)  (b_left: Z)  (b_right: Z) ,
  “ (b <> 0) ”
  &&  “ (tr = tr0) ”
  &&  “ (INT_MIN <= b_key) ”
  &&  “ (b_key <= INT_MAX) ”
  &&  “ (tr0 = (make_tree (l0) (b_key) (b_value) (r0))) ”
  &&  ((&(((RE_const (b) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_key)
  **  ((&(((RE_const (b) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> b_value)
  **  ((&(((RE_const (b) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> b_left)
  **  (store_tree b_left l0 )
  **  ((&(((RE_const (b) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_right)
  **  (store_tree b_right r0 )
) \/
(
forall (tr: tree) (b: Z) (x: Z)  (PreH1 : (b <> 0)) (PreH2 : (INT_MIN <= x)) (PreH3 : (x <= INT_MAX)),
  (store_tree b tr )
|--
  EX (l0: tree)  (r0: tree)  (b_key: Z)  (b_value: Z)  (b_left: Z)  (b_right: Z) ,
  “ (b <> 0) ”
  &&  “ (tr = (make_tree (l0) (b_key) (b_value) (r0))) ”
  &&  “ (INT_MIN <= b_key) ”
  &&  “ (b_key <= INT_MAX) ”
  &&  ((&(((RE_const (b) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_key)
  **  ((&(((RE_const (b) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> b_value)
  **  ((&(((RE_const (b) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> b_left)
  **  (store_tree b_left l0 )
  **  ((&(((RE_const (b) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_right)
  **  (store_tree b_right r0 )
).

Definition insert_return_wit_1 :=
(
forall (tr: tree) (x: Z) (value: Z) (tr0: tree) (l0: tree) (r0: tree) (b: Z) (b_key: Z) (b_value: Z) (b_left: Z) (b_right: Z)  (PreH1 : (b_key >= x)) (PreH2 : (x >= b_key)) (PreH3 : (b <> 0)) (PreH4 : (tr = tr0)) (PreH5 : (INT_MIN <= b_key)) (PreH6 : (b_key <= INT_MAX)) (PreH7 : (tr0 = (make_tree (l0) (b_key) (b_value) (r0)))),
  ((&(((RE_const (b) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_key)
  **  ((&(((RE_const (b) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> value)
  **  ((&(((RE_const (b) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> b_left)
  **  (store_tree b_left l0 )
  **  ((&(((RE_const (b) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_right)
  **  (store_tree b_right r0 )
|--
  (store_tree b (tree_insert (x) (value) (tr)) )
) \/
(
forall (tr: tree) (x: Z) (value: Z) (tr0: tree) (l0: tree) (r0: tree) (b: Z) (b_key: Z) (b_value: Z) (b_left: Z) (b_right: Z)  (PreH1 : (value <= INT_MAX)) (PreH2 : (value >= INT_MIN)) (PreH3 : (b_key >= INT_MIN)) (PreH4 : (b_key >= x)) (PreH5 : (x >= b_key)) (PreH6 : (b <> 0)) (PreH7 : (tr = tr0)) (PreH8 : (INT_MIN <= b_key)) (PreH9 : (b_key <= INT_MAX)) (PreH10 : (tr0 = (make_tree (l0) (b_key) (b_value) (r0)))),
  ((&(((RE_const (b) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_key)
  **  ((&(((RE_const (b) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> value)
  **  ((&(((RE_const (b) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> b_left)
  **  (store_tree b_left l0 )
  **  ((&(((RE_const (b) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_right)
  **  (store_tree b_right r0 )
|--
  (store_tree b (tree_insert (x) (value) (tr)) )
).

Definition insert_return_wit_1_split_goal_spatial :=
forall (tr: tree) (x: Z) (value: Z) (tr0: tree) (l0: tree) (r0: tree) (b: Z) (b_key: Z) (b_value: Z) (b_left: Z) (b_right: Z)  (PreH1 : (value <= INT_MAX)) (PreH2 : (value >= INT_MIN)) (PreH3 : (b_key >= INT_MIN)) (PreH4 : (b_key >= x)) (PreH5 : (x >= b_key)) (PreH6 : (b <> 0)) (PreH7 : (tr = tr0)) (PreH8 : (INT_MIN <= b_key)) (PreH9 : (b_key <= INT_MAX)) (PreH10 : (tr0 = (make_tree (l0) (b_key) (b_value) (r0)))),
  ((&(((RE_const (b) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_key)
  **  ((&(((RE_const (b) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> value)
  **  ((&(((RE_const (b) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> b_left)
  **  (store_tree b_left l0 )
  **  ((&(((RE_const (b) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_right)
  **  (store_tree b_right r0 )
|--
  (store_tree b (tree_insert (x) (value) (tr)) )
.

Definition insert_return_wit_2 :=
(
forall (tr: tree) (x: Z) (value: Z) (tr0: tree) (l0: tree) (r0: tree) (b: Z) (b_key: Z) (b_value: Z) (b_left: Z) (retval: Z)  (PreH1 : (b_key < x)) (PreH2 : (x >= b_key)) (PreH3 : (b <> 0)) (PreH4 : (tr = tr0)) (PreH5 : (INT_MIN <= b_key)) (PreH6 : (b_key <= INT_MAX)) (PreH7 : (tr0 = (make_tree (l0) (b_key) (b_value) (r0)))),
  (store_tree retval (tree_insert (x) (value) (r0)) )
  **  ((&(((RE_const (b) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_key)
  **  ((&(((RE_const (b) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> b_value)
  **  ((&(((RE_const (b) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> b_left)
  **  (store_tree b_left l0 )
  **  ((&(((RE_const (b) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> retval)
|--
  (store_tree b (tree_insert (x) (value) (tr)) )
) \/
(
forall (tr: tree) (x: Z) (value: Z) (tr0: tree) (l0: tree) (r0: tree) (b: Z) (b_key: Z) (b_value: Z) (b_left: Z) (retval: Z)  (PreH1 : (b_value <= INT_MAX)) (PreH2 : (b_value >= INT_MIN)) (PreH3 : (b_key >= INT_MIN)) (PreH4 : (b_key < x)) (PreH5 : (x >= b_key)) (PreH6 : (b <> 0)) (PreH7 : (tr = tr0)) (PreH8 : (INT_MIN <= b_key)) (PreH9 : (b_key <= INT_MAX)) (PreH10 : (tr0 = (make_tree (l0) (b_key) (b_value) (r0)))),
  (store_tree retval (tree_insert (x) (value) (r0)) )
  **  ((&(((RE_const (b) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_key)
  **  ((&(((RE_const (b) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> b_value)
  **  ((&(((RE_const (b) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> b_left)
  **  (store_tree b_left l0 )
  **  ((&(((RE_const (b) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> retval)
|--
  (store_tree b (tree_insert (x) (value) (tr)) )
).

Definition insert_return_wit_2_split_goal_spatial :=
forall (tr: tree) (x: Z) (value: Z) (tr0: tree) (l0: tree) (r0: tree) (b: Z) (b_key: Z) (b_value: Z) (b_left: Z) (retval: Z)  (PreH1 : (b_value <= INT_MAX)) (PreH2 : (b_value >= INT_MIN)) (PreH3 : (b_key >= INT_MIN)) (PreH4 : (b_key < x)) (PreH5 : (x >= b_key)) (PreH6 : (b <> 0)) (PreH7 : (tr = tr0)) (PreH8 : (INT_MIN <= b_key)) (PreH9 : (b_key <= INT_MAX)) (PreH10 : (tr0 = (make_tree (l0) (b_key) (b_value) (r0)))),
  (store_tree retval (tree_insert (x) (value) (r0)) )
  **  ((&(((RE_const (b) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_key)
  **  ((&(((RE_const (b) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> b_value)
  **  ((&(((RE_const (b) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> b_left)
  **  (store_tree b_left l0 )
  **  ((&(((RE_const (b) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> retval)
|--
  (store_tree b (tree_insert (x) (value) (tr)) )
.

Definition insert_return_wit_3 :=
(
forall (tr: tree) (x: Z) (value: Z) (tr0: tree) (l0: tree) (r0: tree) (b: Z) (b_key: Z) (b_value: Z) (b_right: Z) (retval: Z)  (PreH1 : (x < b_key)) (PreH2 : (b <> 0)) (PreH3 : (tr = tr0)) (PreH4 : (INT_MIN <= b_key)) (PreH5 : (b_key <= INT_MAX)) (PreH6 : (tr0 = (make_tree (l0) (b_key) (b_value) (r0)))),
  (store_tree retval (tree_insert (x) (value) (l0)) )
  **  ((&(((RE_const (b) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_key)
  **  ((&(((RE_const (b) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> b_value)
  **  ((&(((RE_const (b) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> retval)
  **  ((&(((RE_const (b) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_right)
  **  (store_tree b_right r0 )
|--
  (store_tree b (tree_insert (x) (value) (tr)) )
) \/
(
forall (tr: tree) (x: Z) (value: Z) (tr0: tree) (l0: tree) (r0: tree) (b: Z) (b_key: Z) (b_value: Z) (b_right: Z) (retval: Z)  (PreH1 : (b_value <= INT_MAX)) (PreH2 : (b_value >= INT_MIN)) (PreH3 : (b_key >= INT_MIN)) (PreH4 : (x < b_key)) (PreH5 : (b <> 0)) (PreH6 : (tr = tr0)) (PreH7 : (INT_MIN <= b_key)) (PreH8 : (b_key <= INT_MAX)) (PreH9 : (tr0 = (make_tree (l0) (b_key) (b_value) (r0)))),
  (store_tree retval (tree_insert (x) (value) (l0)) )
  **  ((&(((RE_const (b) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_key)
  **  ((&(((RE_const (b) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> b_value)
  **  ((&(((RE_const (b) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> retval)
  **  ((&(((RE_const (b) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_right)
  **  (store_tree b_right r0 )
|--
  (store_tree b (tree_insert (x) (value) (tr)) )
).

Definition insert_return_wit_3_split_goal_spatial :=
forall (tr: tree) (x: Z) (value: Z) (tr0: tree) (l0: tree) (r0: tree) (b: Z) (b_key: Z) (b_value: Z) (b_right: Z) (retval: Z)  (PreH1 : (b_value <= INT_MAX)) (PreH2 : (b_value >= INT_MIN)) (PreH3 : (b_key >= INT_MIN)) (PreH4 : (x < b_key)) (PreH5 : (b <> 0)) (PreH6 : (tr = tr0)) (PreH7 : (INT_MIN <= b_key)) (PreH8 : (b_key <= INT_MAX)) (PreH9 : (tr0 = (make_tree (l0) (b_key) (b_value) (r0)))),
  (store_tree retval (tree_insert (x) (value) (l0)) )
  **  ((&(((RE_const (b) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_key)
  **  ((&(((RE_const (b) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> b_value)
  **  ((&(((RE_const (b) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> retval)
  **  ((&(((RE_const (b) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_right)
  **  (store_tree b_right r0 )
|--
  (store_tree b (tree_insert (x) (value) (tr)) )
.

Definition insert_return_wit_4 :=
(
forall (tr: tree) (b: Z) (x: Z) (value: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (b = 0)) (PreH3 : (INT_MIN <= x)) (PreH4 : (x <= INT_MAX)),
  ((&(((RE_const (retval) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> x)
  **  ((&(((RE_const (retval) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> value)
  **  ((&(((RE_const (retval) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> 0)
  **  ((&(((RE_const (retval) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> 0)
  **  (store_tree b tr )
|--
  (store_tree retval (tree_insert (x) (value) (tr)) )
) \/
(
forall (tr: tree) (b: Z) (x: Z) (value: Z) (retval: Z)  (PreH1 : (value <= INT_MAX)) (PreH2 : (value >= INT_MIN)) (PreH3 : (x >= INT_MIN)) (PreH4 : (retval <> 0)) (PreH5 : (b = 0)) (PreH6 : (INT_MIN <= x)) (PreH7 : (x <= INT_MAX)),
  ((&(((RE_const (retval) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> x)
  **  ((&(((RE_const (retval) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> value)
  **  ((&(((RE_const (retval) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> 0)
  **  ((&(((RE_const (retval) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> 0)
  **  (store_tree b tr )
|--
  (store_tree retval (tree_insert (x) (value) (tr)) )
).

Definition insert_return_wit_4_split_goal_spatial :=
forall (tr: tree) (b: Z) (x: Z) (value: Z) (retval: Z)  (PreH1 : (value <= INT_MAX)) (PreH2 : (value >= INT_MIN)) (PreH3 : (x >= INT_MIN)) (PreH4 : (retval <> 0)) (PreH5 : (b = 0)) (PreH6 : (INT_MIN <= x)) (PreH7 : (x <= INT_MAX)),
  ((&(((RE_const (retval) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> x)
  **  ((&(((RE_const (retval) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> value)
  **  ((&(((RE_const (retval) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> 0)
  **  ((&(((RE_const (retval) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> 0)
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

Definition insert_partial_solve_wit_2_pure :=
forall (tr: tree) (x: Z) (value: Z) (tr0: tree) (l0: tree) (r0: tree) (b: Z) (b_key: Z) (b_value: Z) (b_left: Z) (b_right: Z)  (PreH1 : (x < b_key)) (PreH2 : (b <> 0)) (PreH3 : (tr = tr0)) (PreH4 : (INT_MIN <= b_key)) (PreH5 : (b_key <= INT_MAX)) (PreH6 : (tr0 = (make_tree (l0) (b_key) (b_value) (r0)))),
  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((&(((RE_const (b) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_key)
  **  ((&(((RE_const (b) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> b_value)
  **  ((&(((RE_const (b) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> b_left)
  **  (store_tree b_left l0 )
  **  ((&(((RE_const (b) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_right)
  **  (store_tree b_right r0 )
|--
  “ (INT_MIN <= x) ”
.

Definition insert_partial_solve_wit_2_aux :=
forall (tr: tree) (x: Z) (tr0: tree) (l0: tree) (r0: tree) (b: Z) (b_key: Z) (b_value: Z) (b_left: Z) (b_right: Z)  (PreH1 : (x < b_key)) (PreH2 : (b <> 0)) (PreH3 : (tr = tr0)) (PreH4 : (INT_MIN <= b_key)) (PreH5 : (b_key <= INT_MAX)) (PreH6 : (tr0 = (make_tree (l0) (b_key) (b_value) (r0)))),
  ((&(((RE_const (b) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_key)
  **  ((&(((RE_const (b) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> b_value)
  **  ((&(((RE_const (b) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> b_left)
  **  (store_tree b_left l0 )
  **  ((&(((RE_const (b) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_right)
  **  (store_tree b_right r0 )
|--
  “ (INT_MIN <= x) ”
  &&  “ (x <= INT_MAX) ”
  &&  “ (x < b_key) ”
  &&  “ (b <> 0) ”
  &&  “ (tr = tr0) ”
  &&  “ (INT_MIN <= b_key) ”
  &&  “ (b_key <= INT_MAX) ”
  &&  “ (tr0 = (make_tree (l0) (b_key) (b_value) (r0))) ”
  &&  (store_tree b_left l0 )
  **  ((&(((RE_const (b) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_key)
  **  ((&(((RE_const (b) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> b_value)
  **  ((&(((RE_const (b) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> b_left)
  **  ((&(((RE_const (b) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_right)
  **  (store_tree b_right r0 )
.

Definition insert_partial_solve_wit_2 := insert_partial_solve_wit_2_pure -> insert_partial_solve_wit_2_aux.

Definition insert_partial_solve_wit_3_pure :=
forall (tr: tree) (x: Z) (value: Z) (tr0: tree) (l0: tree) (r0: tree) (b: Z) (b_key: Z) (b_value: Z) (b_left: Z) (b_right: Z)  (PreH1 : (b_key < x)) (PreH2 : (x >= b_key)) (PreH3 : (b <> 0)) (PreH4 : (tr = tr0)) (PreH5 : (INT_MIN <= b_key)) (PreH6 : (b_key <= INT_MAX)) (PreH7 : (tr0 = (make_tree (l0) (b_key) (b_value) (r0)))),
  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((&(((RE_const (b) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_key)
  **  ((&(((RE_const (b) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> b_value)
  **  ((&(((RE_const (b) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> b_left)
  **  (store_tree b_left l0 )
  **  ((&(((RE_const (b) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_right)
  **  (store_tree b_right r0 )
|--
  “ (x <= INT_MAX) ”
.

Definition insert_partial_solve_wit_3_aux :=
forall (tr: tree) (x: Z) (tr0: tree) (l0: tree) (r0: tree) (b: Z) (b_key: Z) (b_value: Z) (b_left: Z) (b_right: Z)  (PreH1 : (b_key < x)) (PreH2 : (x >= b_key)) (PreH3 : (b <> 0)) (PreH4 : (tr = tr0)) (PreH5 : (INT_MIN <= b_key)) (PreH6 : (b_key <= INT_MAX)) (PreH7 : (tr0 = (make_tree (l0) (b_key) (b_value) (r0)))),
  ((&(((RE_const (b) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_key)
  **  ((&(((RE_const (b) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> b_value)
  **  ((&(((RE_const (b) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> b_left)
  **  (store_tree b_left l0 )
  **  ((&(((RE_const (b) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_right)
  **  (store_tree b_right r0 )
|--
  “ (INT_MIN <= x) ”
  &&  “ (x <= INT_MAX) ”
  &&  “ (b_key < x) ”
  &&  “ (x >= b_key) ”
  &&  “ (b <> 0) ”
  &&  “ (tr = tr0) ”
  &&  “ (INT_MIN <= b_key) ”
  &&  “ (b_key <= INT_MAX) ”
  &&  “ (tr0 = (make_tree (l0) (b_key) (b_value) (r0))) ”
  &&  (store_tree b_right r0 )
  **  ((&(((RE_const (b) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_key)
  **  ((&(((RE_const (b) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> b_value)
  **  ((&(((RE_const (b) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> b_left)
  **  (store_tree b_left l0 )
  **  ((&(((RE_const (b) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_right)
.

Definition insert_partial_solve_wit_3 := insert_partial_solve_wit_3_pure -> insert_partial_solve_wit_3_aux.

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
Axiom proof_of_insert_entail_wit_1 : insert_entail_wit_1.
Axiom proof_of_insert_return_wit_1 : insert_return_wit_1.
Axiom proof_of_insert_return_wit_2 : insert_return_wit_2.
Axiom proof_of_insert_return_wit_3 : insert_return_wit_3.
Axiom proof_of_insert_return_wit_4 : insert_return_wit_4.
Axiom proof_of_insert_partial_solve_wit_1 : insert_partial_solve_wit_1.
Axiom proof_of_insert_partial_solve_wit_2_pure : insert_partial_solve_wit_2_pure.
Axiom proof_of_insert_partial_solve_wit_2 : insert_partial_solve_wit_2.
Axiom proof_of_insert_partial_solve_wit_3_pure : insert_partial_solve_wit_3_pure.
Axiom proof_of_insert_partial_solve_wit_3 : insert_partial_solve_wit_3.
Axiom proof_of_insert_low_level_spec_entail_high_level_spec : insert_low_level_spec_entail_high_level_spec.

End VC_Correct.
