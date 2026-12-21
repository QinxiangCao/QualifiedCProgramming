From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.QCP_demos_LLM Require Import bst_delete_rec_c_program.
From SimpleC.EE.QCP_demos_LLM Require Import bst_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import bst_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import bst_delete_rec_c_program_spec.
Import bst_delete_rec_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_LLM.bst_lib.
Import get_right_most.
Local Open Scope sac_scope.

(*----- Function get_pre -----*)

Definition get_pre_safety_wit_1 :=
forall (tr: tree) (t: Z) (l0: tree) (r0: tree) (t_key: Z) (t_value: Z) (t_left: Z) (t_right: Z)  (PreH1 : (t <> 0)) (PreH2 : (INT_MIN <= t_key)) (PreH3 : (t_key <= INT_MAX)) (PreH4 : (tr = (make_tree (l0) (t_key) (t_value) (r0)))),
  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((&(((RE_const (t) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> t_key)
  **  ((&(((RE_const (t) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> t_value)
  **  ((&(((RE_const (t) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> t_left)
  **  (store_tree t_left l0 )
  **  ((&(((RE_const (t) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> t_right)
  **  (store_tree t_right r0 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition get_pre_entail_wit_1 :=
(
forall (tr: tree) (t: Z)  (PreH1 : (t <> 0)),
  (store_tree t tr )
|--
  EX (l0: tree)  (r0: tree)  (t_key: Z)  (t_value: Z)  (t_left: Z)  (t_right: Z) ,
  “ (t <> 0) ”
  &&  “ (INT_MIN <= t_key) ”
  &&  “ (t_key <= INT_MAX) ”
  &&  “ (tr = (make_tree (l0) (t_key) (t_value) (r0))) ”
  &&  ((&(((RE_const (t) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> t_key)
  **  ((&(((RE_const (t) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> t_value)
  **  ((&(((RE_const (t) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> t_left)
  **  (store_tree t_left l0 )
  **  ((&(((RE_const (t) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> t_right)
  **  (store_tree t_right r0 )
) \/
(
forall (tr: tree) (t: Z)  (PreH1 : (t <> 0)),
  (store_tree t tr )
|--
  EX (l0: tree)  (r0: tree)  (t_key: Z)  (t_value: Z)  (t_left: Z)  (t_right: Z) ,
  “ (t <> 0) ”
  &&  “ (INT_MIN <= t_key) ”
  &&  “ (t_key <= INT_MAX) ”
  &&  “ (tr = (make_tree (l0) (t_key) (t_value) (r0))) ”
  &&  ((&(((RE_const (t) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> t_key)
  **  ((&(((RE_const (t) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> t_value)
  **  ((&(((RE_const (t) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> t_left)
  **  (store_tree t_left l0 )
  **  ((&(((RE_const (t) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> t_right)
  **  (store_tree t_right r0 )
).

Definition get_pre_return_wit_1 :=
(
forall (tr: tree) (t: Z) (l0: tree) (r0: tree) (t_key: Z) (t_value: Z) (t_left: Z) (t_right: Z) (retval: Z) (pt_2: partial_tree) (tr_ret_left: tree) (retval_value: Z) (retval_key: Z) (retval_right: Z) (retval_left: Z)  (PreH1 : (retval <> 0)) (PreH2 : forall (tr_ret_right : tree), ((tree_pre_merge (r0) (tr_ret_right)) = (combine_tree (pt_2) ((make_tree (tr_ret_left) (retval_key) (retval_value) (tr_ret_right)))))) (PreH3 : (retval_right = 0)) (PreH4 : (INT_MIN <= retval_key)) (PreH5 : (retval_key <= INT_MAX)) (PreH6 : (t_right <> 0)) (PreH7 : (t <> 0)) (PreH8 : (INT_MIN <= t_key)) (PreH9 : (t_key <= INT_MAX)) (PreH10 : (tr = (make_tree (l0) (t_key) (t_value) (r0)))),
  ((&(((RE_const (retval) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> retval_value)
  **  ((&(((RE_const (retval) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> retval_key)
  **  ((&(((RE_const (retval) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> retval_right)
  **  ((&(((RE_const (retval) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> retval_left)
  **  (store_tree retval_left tr_ret_left )
  **  (store_pt retval t_right pt_2 )
  **  ((&(((RE_const (t) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> t_key)
  **  ((&(((RE_const (t) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> t_value)
  **  ((&(((RE_const (t) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> t_left)
  **  (store_tree t_left l0 )
  **  ((&(((RE_const (t) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> t_right)
|--
  EX (pt_3: partial_tree)  (tr_ret_left_2: tree)  (retval_value_2: Z)  (retval_key_2: Z)  (retval_right_2: Z)  (retval_left_2: Z) ,
  “ (retval <> 0) ”
  &&  “ forall (tr_ret_right : tree), ((tree_pre_merge (tr) (tr_ret_right)) = (combine_tree (pt_3) ((make_tree (tr_ret_left_2) (retval_key_2) (retval_value_2) (tr_ret_right))))) ”
  &&  “ (retval_right_2 = 0) ”
  &&  “ (INT_MIN <= retval_key_2) ”
  &&  “ (retval_key_2 <= INT_MAX) ”
  &&  ((&(((RE_const (retval) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> retval_value_2)
  **  ((&(((RE_const (retval) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> retval_key_2)
  **  ((&(((RE_const (retval) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> retval_right_2)
  **  ((&(((RE_const (retval) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> retval_left_2)
  **  (store_tree retval_left_2 tr_ret_left_2 )
  **  (store_pt retval t pt_3 )
) \/
(
forall (tr: tree) (t: Z) (l0: tree) (r0: tree) (t_key: Z) (t_value: Z) (t_left: Z) (t_right: Z) (retval: Z) (pt_2: partial_tree) (tr_ret_left: tree) (retval_value: Z) (retval_key: Z) (retval_right: Z)  (PreH1 : (t_value <= INT_MAX)) (PreH2 : (t_value >= INT_MIN)) (PreH3 : (t_key >= INT_MIN)) (PreH4 : (retval <> 0)) (PreH5 : forall (tr_ret_right : tree), ((tree_pre_merge (r0) (tr_ret_right)) = (combine_tree (pt_2) ((make_tree (tr_ret_left) (retval_key) (retval_value) (tr_ret_right)))))) (PreH6 : (retval_right = 0)) (PreH7 : (INT_MIN <= retval_key)) (PreH8 : (retval_key <= INT_MAX)) (PreH9 : (t_right <> 0)) (PreH10 : (t <> 0)) (PreH11 : (INT_MIN <= t_key)) (PreH12 : (t_key <= INT_MAX)) (PreH13 : (tr = (make_tree (l0) (t_key) (t_value) (r0)))),
  (store_pt retval t_right pt_2 )
  **  ((&(((RE_const (t) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> t_key)
  **  ((&(((RE_const (t) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> t_value)
  **  ((&(((RE_const (t) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> t_left)
  **  (store_tree t_left l0 )
  **  ((&(((RE_const (t) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> t_right)
|--
  EX (pt_3: partial_tree) ,
  “ (retval_right = 0) ”
  &&  “ (retval_right = 0) ”
  &&  “ (retval <> 0) ”
  &&  “ forall (tr_ret_right : tree), ((tree_pre_merge (tr) (tr_ret_right)) = (combine_tree (pt_3) ((make_tree (tr_ret_left) (retval_key) (retval_value) (tr_ret_right))))) ”
  &&  “ (INT_MIN <= retval_key) ”
  &&  “ (retval_key <= INT_MAX) ”
  &&  (store_pt retval t pt_3 )
).

Definition get_pre_return_wit_2 :=
(
forall (tr: tree) (t: Z) (l0: tree) (r0: tree) (t_key: Z) (t_value: Z) (t_left: Z) (t_right: Z)  (PreH1 : (t_right = 0)) (PreH2 : (t <> 0)) (PreH3 : (INT_MIN <= t_key)) (PreH4 : (t_key <= INT_MAX)) (PreH5 : (tr = (make_tree (l0) (t_key) (t_value) (r0)))),
  ((&(((RE_const (t) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> t_key)
  **  ((&(((RE_const (t) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> t_value)
  **  ((&(((RE_const (t) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> t_left)
  **  (store_tree t_left l0 )
  **  ((&(((RE_const (t) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> t_right)
  **  (store_tree t_right r0 )
|--
  EX (pt_2: partial_tree)  (tr_ret_left: tree)  (retval_value: Z)  (retval_key: Z)  (retval_right: Z)  (retval_left: Z) ,
  “ (t <> 0) ”
  &&  “ forall (tr_ret_right : tree), ((tree_pre_merge (tr) (tr_ret_right)) = (combine_tree (pt_2) ((make_tree (tr_ret_left) (retval_key) (retval_value) (tr_ret_right))))) ”
  &&  “ (retval_right = 0) ”
  &&  “ (INT_MIN <= retval_key) ”
  &&  “ (retval_key <= INT_MAX) ”
  &&  ((&(((RE_const (t) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> retval_value)
  **  ((&(((RE_const (t) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> retval_key)
  **  ((&(((RE_const (t) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> retval_right)
  **  ((&(((RE_const (t) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> retval_left)
  **  (store_tree retval_left tr_ret_left )
  **  (store_pt t t pt_2 )
) \/
(
forall (tr: tree) (t: Z) (l0: tree) (r0: tree) (t_key: Z) (t_value: Z) (t_right: Z)  (PreH1 : (t_right = 0)) (PreH2 : (t <> 0)) (PreH3 : (INT_MIN <= t_key)) (PreH4 : (t_key <= INT_MAX)) (PreH5 : (tr = (make_tree (l0) (t_key) (t_value) (r0)))),
  (store_tree t_right r0 )
|--
  EX (pt_2: partial_tree) ,
  “ (t_right = 0) ”
  &&  “ (t_right = 0) ”
  &&  “ (t <> 0) ”
  &&  “ forall (tr_ret_right : tree), ((tree_pre_merge (tr) (tr_ret_right)) = (combine_tree (pt_2) ((make_tree (l0) (t_key) (t_value) (tr_ret_right))))) ”
  &&  “ (INT_MIN <= t_key) ”
  &&  “ (t_key <= INT_MAX) ”
  &&  (store_pt t t pt_2 )
).

Definition get_pre_partial_solve_wit_1 :=
forall (tr: tree) (t: Z) (l0: tree) (r0: tree) (t_key: Z) (t_value: Z) (t_left: Z) (t_right: Z)  (PreH1 : (t_right <> 0)) (PreH2 : (t <> 0)) (PreH3 : (INT_MIN <= t_key)) (PreH4 : (t_key <= INT_MAX)) (PreH5 : (tr = (make_tree (l0) (t_key) (t_value) (r0)))),
  ((&(((RE_const (t) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> t_key)
  **  ((&(((RE_const (t) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> t_value)
  **  ((&(((RE_const (t) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> t_left)
  **  (store_tree t_left l0 )
  **  ((&(((RE_const (t) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> t_right)
  **  (store_tree t_right r0 )
|--
  “ (t_right <> 0) ”
  &&  “ (t_right <> 0) ”
  &&  “ (t <> 0) ”
  &&  “ (INT_MIN <= t_key) ”
  &&  “ (t_key <= INT_MAX) ”
  &&  “ (tr = (make_tree (l0) (t_key) (t_value) (r0))) ”
  &&  (store_tree t_right r0 )
  **  ((&(((RE_const (t) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> t_key)
  **  ((&(((RE_const (t) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> t_value)
  **  ((&(((RE_const (t) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> t_left)
  **  (store_tree t_left l0 )
  **  ((&(((RE_const (t) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> t_right)
.

(*----- Function delete -----*)

Definition delete_safety_wit_1 :=
forall (tr: tree) (b: Z) (x: Z) (b_v: Z)  (PreH1 : (INT_MIN <= x)) (PreH2 : (x <= INT_MAX)),
  ((( &( "p" ) )) # Ptr  |-> b_v)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((b) # Ptr  |-> b_v)
  **  (store_tree b_v tr )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition delete_safety_wit_2 :=
forall (tr: tree) (b: Z) (x: Z) (p: Z) (b_v: Z) (l0: tree) (r0: tree) (p_key: Z) (p_value: Z) (p_left: Z) (p_right: Z)  (PreH1 : (x <= p_key)) (PreH2 : (x >= p_key)) (PreH3 : (p = b_v)) (PreH4 : (p <> 0)) (PreH5 : (INT_MIN <= p_key)) (PreH6 : (p_key <= INT_MAX)) (PreH7 : (tr = (make_tree (l0) (p_key) (p_value) (r0)))),
  ((( &( "y" ) )) # Int  |-> p_key)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((b) # Ptr  |-> b_v)
  **  ((&(((RE_const (p) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> p_key)
  **  ((&(((RE_const (p) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> p_value)
  **  ((&(((RE_const (p) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> p_left)
  **  (store_tree p_left l0 )
  **  ((&(((RE_const (p) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> p_right)
  **  (store_tree p_right r0 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition delete_safety_wit_3 :=
forall (tr: tree) (b: Z) (x: Z) (p: Z) (b_v: Z) (l0: tree) (r0: tree) (p_key: Z) (p_value: Z) (p_left: Z) (p_right: Z) (retval: Z) (pt_2: partial_tree) (tr_ret_left: tree) (retval_value: Z) (retval_key: Z) (retval_right: Z) (retval_left: Z)  (PreH1 : (retval <> 0)) (PreH2 : forall (tr_ret_right : tree), ((tree_pre_merge (l0) (tr_ret_right)) = (combine_tree (pt_2) ((make_tree (tr_ret_left) (retval_key) (retval_value) (tr_ret_right)))))) (PreH3 : (retval_right = 0)) (PreH4 : (INT_MIN <= retval_key)) (PreH5 : (retval_key <= INT_MAX)) (PreH6 : (p_left <> 0)) (PreH7 : (x <= p_key)) (PreH8 : (x >= p_key)) (PreH9 : (p = b_v)) (PreH10 : (p <> 0)) (PreH11 : (INT_MIN <= p_key)) (PreH12 : (p_key <= INT_MAX)) (PreH13 : (tr = (make_tree (l0) (p_key) (p_value) (r0)))),
  ((&(((RE_const (retval) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> retval_value)
  **  ((&(((RE_const (retval) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> retval_key)
  **  ((&(((RE_const (retval) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> p_right)
  **  ((&(((RE_const (retval) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> retval_left)
  **  (store_tree retval_left tr_ret_left )
  **  (store_pt retval p_left pt_2 )
  **  ((( &( "pre" ) )) # Ptr  |-> retval)
  **  ((( &( "y" ) )) # Int  |-> p_key)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((b) # Ptr  |-> b_v)
  **  ((&(((RE_const (p) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> p_key)
  **  ((&(((RE_const (p) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> p_value)
  **  ((&(((RE_const (p) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> p_left)
  **  ((&(((RE_const (p) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> p_right)
  **  (store_tree p_right r0 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition delete_entail_wit_1 :=
(
forall (tr: tree) (b: Z) (x: Z) (b_v: Z)  (PreH1 : (b_v <> 0)) (PreH2 : (INT_MIN <= x)) (PreH3 : (x <= INT_MAX)),
  ((b) # Ptr  |-> b_v)
  **  (store_tree b_v tr )
|--
  EX (b_v_2: Z)  (l0: tree)  (r0: tree)  (p_key: Z)  (p_value: Z)  (p_left: Z)  (p_right: Z) ,
  “ (b_v = b_v_2) ”
  &&  “ (b_v <> 0) ”
  &&  “ (INT_MIN <= p_key) ”
  &&  “ (p_key <= INT_MAX) ”
  &&  “ (tr = (make_tree (l0) (p_key) (p_value) (r0))) ”
  &&  ((b) # Ptr  |-> b_v_2)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> p_key)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> p_value)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> p_left)
  **  (store_tree p_left l0 )
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> p_right)
  **  (store_tree p_right r0 )
) \/
(
forall (tr: tree) (x: Z) (b_v: Z)  (PreH1 : (b_v <> 0)) (PreH2 : (INT_MIN <= x)) (PreH3 : (x <= INT_MAX)),
  (store_tree b_v tr )
|--
  EX (l0: tree)  (r0: tree)  (p_key: Z)  (p_value: Z)  (p_left: Z)  (p_right: Z) ,
  “ (b_v <> 0) ”
  &&  “ (INT_MIN <= p_key) ”
  &&  “ (p_key <= INT_MAX) ”
  &&  “ (tr = (make_tree (l0) (p_key) (p_value) (r0))) ”
  &&  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> p_key)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> p_value)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> p_left)
  **  (store_tree p_left l0 )
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> p_right)
  **  (store_tree p_right r0 )
).

Definition delete_return_wit_1 :=
(
forall (tr: tree) (b: Z) (x: Z) (b_v: Z)  (PreH1 : (b_v = 0)) (PreH2 : (INT_MIN <= x)) (PreH3 : (x <= INT_MAX)),
  ((b) # Ptr  |-> b_v)
  **  (store_tree b_v tr )
|--
  EX (b_v_2: Z) ,
  ((b) # Ptr  |-> b_v_2)
  **  (store_tree b_v_2 (tree_delete (x) (tr)) )
) \/
(
forall (tr: tree) (x: Z) (b_v: Z)  (PreH1 : (b_v = 0)) (PreH2 : (INT_MIN <= x)) (PreH3 : (x <= INT_MAX)),
  TT && emp 
|--
  “ (tr = (tree_delete (x) (tr))) ”
  &&  emp
).

Definition delete_return_wit_1_split_goal_1 :=
forall (tr: tree) (x: Z) (b_v: Z)  (PreH1 : (b_v = 0)) (PreH2 : (INT_MIN <= x)) (PreH3 : (x <= INT_MAX)),
  (tr = (tree_delete (x) (tr)))
.

Definition delete_return_wit_2 :=
(
forall (tr: tree) (b: Z) (x: Z) (p: Z) (b_v: Z) (l0: tree) (r0: tree) (p_key: Z) (p_value: Z) (p_right: Z) (b_v_2: Z)  (PreH1 : (x < p_key)) (PreH2 : (p = b_v)) (PreH3 : (p <> 0)) (PreH4 : (INT_MIN <= p_key)) (PreH5 : (p_key <= INT_MAX)) (PreH6 : (tr = (make_tree (l0) (p_key) (p_value) (r0)))),
  ((&(((RE_const (p) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> b_v_2)
  **  (store_tree b_v_2 (tree_delete (x) (l0)) )
  **  ((b) # Ptr  |-> b_v)
  **  ((&(((RE_const (p) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> p_key)
  **  ((&(((RE_const (p) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> p_value)
  **  ((&(((RE_const (p) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> p_right)
  **  (store_tree p_right r0 )
|--
  EX (b_v_3: Z) ,
  ((b) # Ptr  |-> b_v_3)
  **  (store_tree b_v_3 (tree_delete (x) (tr)) )
) \/
(
forall (tr: tree) (x: Z) (p: Z) (b_v: Z) (l0: tree) (r0: tree) (p_key: Z) (p_value: Z) (p_right: Z) (b_v_2: Z)  (PreH1 : (p_value <= INT_MAX)) (PreH2 : (p_value >= INT_MIN)) (PreH3 : (p_key >= INT_MIN)) (PreH4 : (x < p_key)) (PreH5 : (p = b_v)) (PreH6 : (p <> 0)) (PreH7 : (INT_MIN <= p_key)) (PreH8 : (p_key <= INT_MAX)) (PreH9 : (tr = (make_tree (l0) (p_key) (p_value) (r0)))),
  ((&(((RE_const (p) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> b_v_2)
  **  (store_tree b_v_2 (tree_delete (x) (l0)) )
  **  ((&(((RE_const (p) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> p_key)
  **  ((&(((RE_const (p) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> p_value)
  **  ((&(((RE_const (p) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> p_right)
  **  (store_tree p_right r0 )
|--
  (store_tree b_v (tree_delete (x) (tr)) )
).

Definition delete_return_wit_2_split_goal_spatial :=
forall (tr: tree) (x: Z) (p: Z) (b_v: Z) (l0: tree) (r0: tree) (p_key: Z) (p_value: Z) (p_right: Z) (b_v_2: Z)  (PreH1 : (p_value <= INT_MAX)) (PreH2 : (p_value >= INT_MIN)) (PreH3 : (p_key >= INT_MIN)) (PreH4 : (x < p_key)) (PreH5 : (p = b_v)) (PreH6 : (p <> 0)) (PreH7 : (INT_MIN <= p_key)) (PreH8 : (p_key <= INT_MAX)) (PreH9 : (tr = (make_tree (l0) (p_key) (p_value) (r0)))),
  ((&(((RE_const (p) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> b_v_2)
  **  (store_tree b_v_2 (tree_delete (x) (l0)) )
  **  ((&(((RE_const (p) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> p_key)
  **  ((&(((RE_const (p) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> p_value)
  **  ((&(((RE_const (p) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> p_right)
  **  (store_tree p_right r0 )
|--
  (store_tree b_v (tree_delete (x) (tr)) )
.

Definition delete_return_wit_3 :=
(
forall (tr: tree) (b: Z) (x: Z) (p: Z) (b_v: Z) (l0: tree) (r0: tree) (p_key: Z) (p_value: Z) (p_left: Z) (b_v_2: Z)  (PreH1 : (x > p_key)) (PreH2 : (x >= p_key)) (PreH3 : (p = b_v)) (PreH4 : (p <> 0)) (PreH5 : (INT_MIN <= p_key)) (PreH6 : (p_key <= INT_MAX)) (PreH7 : (tr = (make_tree (l0) (p_key) (p_value) (r0)))),
  ((&(((RE_const (p) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_v_2)
  **  (store_tree b_v_2 (tree_delete (x) (r0)) )
  **  ((b) # Ptr  |-> b_v)
  **  ((&(((RE_const (p) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> p_key)
  **  ((&(((RE_const (p) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> p_value)
  **  ((&(((RE_const (p) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> p_left)
  **  (store_tree p_left l0 )
|--
  EX (b_v_3: Z) ,
  ((b) # Ptr  |-> b_v_3)
  **  (store_tree b_v_3 (tree_delete (x) (tr)) )
) \/
(
forall (tr: tree) (x: Z) (p: Z) (b_v: Z) (l0: tree) (r0: tree) (p_key: Z) (p_value: Z) (p_left: Z) (b_v_2: Z)  (PreH1 : (p_value <= INT_MAX)) (PreH2 : (p_value >= INT_MIN)) (PreH3 : (p_key >= INT_MIN)) (PreH4 : (x > p_key)) (PreH5 : (x >= p_key)) (PreH6 : (p = b_v)) (PreH7 : (p <> 0)) (PreH8 : (INT_MIN <= p_key)) (PreH9 : (p_key <= INT_MAX)) (PreH10 : (tr = (make_tree (l0) (p_key) (p_value) (r0)))),
  ((&(((RE_const (p) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_v_2)
  **  (store_tree b_v_2 (tree_delete (x) (r0)) )
  **  ((&(((RE_const (p) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> p_key)
  **  ((&(((RE_const (p) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> p_value)
  **  ((&(((RE_const (p) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> p_left)
  **  (store_tree p_left l0 )
|--
  (store_tree b_v (tree_delete (x) (tr)) )
).

Definition delete_return_wit_3_split_goal_spatial :=
forall (tr: tree) (x: Z) (p: Z) (b_v: Z) (l0: tree) (r0: tree) (p_key: Z) (p_value: Z) (p_left: Z) (b_v_2: Z)  (PreH1 : (p_value <= INT_MAX)) (PreH2 : (p_value >= INT_MIN)) (PreH3 : (p_key >= INT_MIN)) (PreH4 : (x > p_key)) (PreH5 : (x >= p_key)) (PreH6 : (p = b_v)) (PreH7 : (p <> 0)) (PreH8 : (INT_MIN <= p_key)) (PreH9 : (p_key <= INT_MAX)) (PreH10 : (tr = (make_tree (l0) (p_key) (p_value) (r0)))),
  ((&(((RE_const (p) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_v_2)
  **  (store_tree b_v_2 (tree_delete (x) (r0)) )
  **  ((&(((RE_const (p) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> p_key)
  **  ((&(((RE_const (p) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> p_value)
  **  ((&(((RE_const (p) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> p_left)
  **  (store_tree p_left l0 )
|--
  (store_tree b_v (tree_delete (x) (tr)) )
.

Definition delete_return_wit_4 :=
(
forall (tr: tree) (b: Z) (x: Z) (p: Z) (b_v: Z) (l0: tree) (r0: tree) (p_key: Z) (p_value: Z) (p_left: Z) (p_right: Z)  (PreH1 : (p_left = 0)) (PreH2 : (x <= p_key)) (PreH3 : (x >= p_key)) (PreH4 : (p = b_v)) (PreH5 : (p <> 0)) (PreH6 : (INT_MIN <= p_key)) (PreH7 : (p_key <= INT_MAX)) (PreH8 : (tr = (make_tree (l0) (p_key) (p_value) (r0)))),
  ((b) # Ptr  |-> p_right)
  **  (store_tree p_left l0 )
  **  (store_tree p_right r0 )
|--
  EX (b_v_2: Z) ,
  ((b) # Ptr  |-> b_v_2)
  **  (store_tree b_v_2 (tree_delete (x) (tr)) )
) \/
(
forall (tr: tree) (x: Z) (p: Z) (b_v: Z) (l0: tree) (r0: tree) (p_key: Z) (p_value: Z) (p_left: Z)  (PreH1 : (p_left = 0)) (PreH2 : (x <= p_key)) (PreH3 : (x >= p_key)) (PreH4 : (p = b_v)) (PreH5 : (p <> 0)) (PreH6 : (INT_MIN <= p_key)) (PreH7 : (p_key <= INT_MAX)) (PreH8 : (tr = (make_tree (l0) (p_key) (p_value) (r0)))),
  (store_tree p_left l0 )
|--
  “ (r0 = (tree_delete (x) (tr))) ”
  &&  emp
).

Definition delete_return_wit_4_split_goal_1 :=
forall (tr: tree) (x: Z) (p: Z) (b_v: Z) (l0: tree) (r0: tree) (p_key: Z) (p_value: Z) (p_left: Z)  (PreH1 : (p_left = 0)) (PreH2 : (x <= p_key)) (PreH3 : (x >= p_key)) (PreH4 : (p = b_v)) (PreH5 : (p <> 0)) (PreH6 : (INT_MIN <= p_key)) (PreH7 : (p_key <= INT_MAX)) (PreH8 : (tr = (make_tree (l0) (p_key) (p_value) (r0)))),
  (store_tree p_left l0 )
|--
  “ (r0 = (tree_delete (x) (tr))) ”
.

Definition delete_return_wit_4_split_goal_spatial :=
forall (tr: tree) (x: Z) (p: Z) (b_v: Z) (l0: tree) (r0: tree) (p_key: Z) (p_value: Z) (p_left: Z)  (PreH1 : (p_left = 0)) (PreH2 : (x <= p_key)) (PreH3 : (x >= p_key)) (PreH4 : (p = b_v)) (PreH5 : (p <> 0)) (PreH6 : (INT_MIN <= p_key)) (PreH7 : (p_key <= INT_MAX)) (PreH8 : (tr = (make_tree (l0) (p_key) (p_value) (r0)))),
  (store_tree p_left l0 )
|--
  TT && emp 
.

Definition delete_return_wit_5 :=
(
forall (tr: tree) (b: Z) (x: Z) (p: Z) (b_v: Z) (l0: tree) (r0: tree) (p_key: Z) (p_value: Z) (p_left: Z) (p_right: Z) (retval: Z) (pt_2: partial_tree) (tr_ret_left: tree) (retval_value: Z) (retval_key: Z) (retval_right: Z) (retval_left: Z)  (PreH1 : (retval <> 0)) (PreH2 : forall (tr_ret_right : tree), ((tree_pre_merge (l0) (tr_ret_right)) = (combine_tree (pt_2) ((make_tree (tr_ret_left) (retval_key) (retval_value) (tr_ret_right)))))) (PreH3 : (retval_right = 0)) (PreH4 : (INT_MIN <= retval_key)) (PreH5 : (retval_key <= INT_MAX)) (PreH6 : (p_left <> 0)) (PreH7 : (x <= p_key)) (PreH8 : (x >= p_key)) (PreH9 : (p = b_v)) (PreH10 : (p <> 0)) (PreH11 : (INT_MIN <= p_key)) (PreH12 : (p_key <= INT_MAX)) (PreH13 : (tr = (make_tree (l0) (p_key) (p_value) (r0)))),
  ((&(((RE_const (retval) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> retval_value)
  **  ((&(((RE_const (retval) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> retval_key)
  **  ((&(((RE_const (retval) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> p_right)
  **  ((&(((RE_const (retval) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> retval_left)
  **  (store_tree retval_left tr_ret_left )
  **  (store_pt retval p_left pt_2 )
  **  ((b) # Ptr  |-> p_left)
  **  (store_tree p_right r0 )
|--
  EX (b_v_2: Z) ,
  ((b) # Ptr  |-> b_v_2)
  **  (store_tree b_v_2 (tree_delete (x) (tr)) )
) \/
(
forall (tr: tree) (x: Z) (p: Z) (b_v: Z) (l0: tree) (r0: tree) (p_key: Z) (p_value: Z) (p_left: Z) (p_right: Z) (retval: Z) (pt_2: partial_tree) (tr_ret_left: tree) (retval_value: Z) (retval_key: Z) (retval_right: Z) (retval_left: Z)  (PreH1 : (retval_value <= INT_MAX)) (PreH2 : (retval_key >= INT_MIN)) (PreH3 : (retval_value >= INT_MIN)) (PreH4 : (retval <> 0)) (PreH5 : forall (tr_ret_right : tree), ((tree_pre_merge (l0) (tr_ret_right)) = (combine_tree (pt_2) ((make_tree (tr_ret_left) (retval_key) (retval_value) (tr_ret_right)))))) (PreH6 : (retval_right = 0)) (PreH7 : (INT_MIN <= retval_key)) (PreH8 : (retval_key <= INT_MAX)) (PreH9 : (p_left <> 0)) (PreH10 : (x <= p_key)) (PreH11 : (x >= p_key)) (PreH12 : (p = b_v)) (PreH13 : (p <> 0)) (PreH14 : (INT_MIN <= p_key)) (PreH15 : (p_key <= INT_MAX)) (PreH16 : (tr = (make_tree (l0) (p_key) (p_value) (r0)))),
  ((&(((RE_const (retval) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> retval_value)
  **  ((&(((RE_const (retval) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> retval_key)
  **  ((&(((RE_const (retval) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> p_right)
  **  ((&(((RE_const (retval) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> retval_left)
  **  (store_tree retval_left tr_ret_left )
  **  (store_pt retval p_left pt_2 )
  **  (store_tree p_right r0 )
|--
  (store_tree p_left (tree_delete (x) (tr)) )
).

Definition delete_return_wit_5_split_goal_spatial :=
forall (tr: tree) (x: Z) (p: Z) (b_v: Z) (l0: tree) (r0: tree) (p_key: Z) (p_value: Z) (p_left: Z) (p_right: Z) (retval: Z) (pt_2: partial_tree) (tr_ret_left: tree) (retval_value: Z) (retval_key: Z) (retval_right: Z) (retval_left: Z)  (PreH1 : (retval_value <= INT_MAX)) (PreH2 : (retval_key >= INT_MIN)) (PreH3 : (retval_value >= INT_MIN)) (PreH4 : (retval <> 0)) (PreH5 : forall (tr_ret_right : tree), ((tree_pre_merge (l0) (tr_ret_right)) = (combine_tree (pt_2) ((make_tree (tr_ret_left) (retval_key) (retval_value) (tr_ret_right)))))) (PreH6 : (retval_right = 0)) (PreH7 : (INT_MIN <= retval_key)) (PreH8 : (retval_key <= INT_MAX)) (PreH9 : (p_left <> 0)) (PreH10 : (x <= p_key)) (PreH11 : (x >= p_key)) (PreH12 : (p = b_v)) (PreH13 : (p <> 0)) (PreH14 : (INT_MIN <= p_key)) (PreH15 : (p_key <= INT_MAX)) (PreH16 : (tr = (make_tree (l0) (p_key) (p_value) (r0)))),
  ((&(((RE_const (retval) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> retval_value)
  **  ((&(((RE_const (retval) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> retval_key)
  **  ((&(((RE_const (retval) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> p_right)
  **  ((&(((RE_const (retval) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> retval_left)
  **  (store_tree retval_left tr_ret_left )
  **  (store_pt retval p_left pt_2 )
  **  (store_tree p_right r0 )
|--
  (store_tree p_left (tree_delete (x) (tr)) )
.

Definition delete_partial_solve_wit_1_pure :=
forall (tr: tree) (b: Z) (x: Z) (p: Z) (b_v: Z) (l0: tree) (r0: tree) (p_key: Z) (p_value: Z) (p_left: Z) (p_right: Z)  (PreH1 : (x < p_key)) (PreH2 : (p = b_v)) (PreH3 : (p <> 0)) (PreH4 : (INT_MIN <= p_key)) (PreH5 : (p_key <= INT_MAX)) (PreH6 : (tr = (make_tree (l0) (p_key) (p_value) (r0)))),
  ((( &( "y" ) )) # Int  |-> p_key)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((b) # Ptr  |-> b_v)
  **  ((&(((RE_const (p) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> p_key)
  **  ((&(((RE_const (p) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> p_value)
  **  ((&(((RE_const (p) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> p_left)
  **  (store_tree p_left l0 )
  **  ((&(((RE_const (p) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> p_right)
  **  (store_tree p_right r0 )
|--
  “ (INT_MIN <= x) ”
.

Definition delete_partial_solve_wit_1_aux :=
forall (tr: tree) (b: Z) (x: Z) (p: Z) (b_v: Z) (l0: tree) (r0: tree) (p_key: Z) (p_value: Z) (p_left: Z) (p_right: Z)  (PreH1 : (x < p_key)) (PreH2 : (p = b_v)) (PreH3 : (p <> 0)) (PreH4 : (INT_MIN <= p_key)) (PreH5 : (p_key <= INT_MAX)) (PreH6 : (tr = (make_tree (l0) (p_key) (p_value) (r0)))),
  ((b) # Ptr  |-> b_v)
  **  ((&(((RE_const (p) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> p_key)
  **  ((&(((RE_const (p) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> p_value)
  **  ((&(((RE_const (p) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> p_left)
  **  (store_tree p_left l0 )
  **  ((&(((RE_const (p) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> p_right)
  **  (store_tree p_right r0 )
|--
  “ (INT_MIN <= x) ”
  &&  “ (x <= INT_MAX) ”
  &&  “ (x < p_key) ”
  &&  “ (p = b_v) ”
  &&  “ (p <> 0) ”
  &&  “ (INT_MIN <= p_key) ”
  &&  “ (p_key <= INT_MAX) ”
  &&  “ (tr = (make_tree (l0) (p_key) (p_value) (r0))) ”
  &&  ((&(((RE_const (p) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> p_left)
  **  (store_tree p_left l0 )
  **  ((b) # Ptr  |-> b_v)
  **  ((&(((RE_const (p) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> p_key)
  **  ((&(((RE_const (p) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> p_value)
  **  ((&(((RE_const (p) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> p_right)
  **  (store_tree p_right r0 )
.

Definition delete_partial_solve_wit_1 := delete_partial_solve_wit_1_pure -> delete_partial_solve_wit_1_aux.

Definition delete_partial_solve_wit_2_pure :=
forall (tr: tree) (b: Z) (x: Z) (p: Z) (b_v: Z) (l0: tree) (r0: tree) (p_key: Z) (p_value: Z) (p_left: Z) (p_right: Z)  (PreH1 : (x > p_key)) (PreH2 : (x >= p_key)) (PreH3 : (p = b_v)) (PreH4 : (p <> 0)) (PreH5 : (INT_MIN <= p_key)) (PreH6 : (p_key <= INT_MAX)) (PreH7 : (tr = (make_tree (l0) (p_key) (p_value) (r0)))),
  ((( &( "y" ) )) # Int  |-> p_key)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((b) # Ptr  |-> b_v)
  **  ((&(((RE_const (p) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> p_key)
  **  ((&(((RE_const (p) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> p_value)
  **  ((&(((RE_const (p) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> p_left)
  **  (store_tree p_left l0 )
  **  ((&(((RE_const (p) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> p_right)
  **  (store_tree p_right r0 )
|--
  “ (x <= INT_MAX) ”
.

Definition delete_partial_solve_wit_2_aux :=
forall (tr: tree) (b: Z) (x: Z) (p: Z) (b_v: Z) (l0: tree) (r0: tree) (p_key: Z) (p_value: Z) (p_left: Z) (p_right: Z)  (PreH1 : (x > p_key)) (PreH2 : (x >= p_key)) (PreH3 : (p = b_v)) (PreH4 : (p <> 0)) (PreH5 : (INT_MIN <= p_key)) (PreH6 : (p_key <= INT_MAX)) (PreH7 : (tr = (make_tree (l0) (p_key) (p_value) (r0)))),
  ((b) # Ptr  |-> b_v)
  **  ((&(((RE_const (p) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> p_key)
  **  ((&(((RE_const (p) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> p_value)
  **  ((&(((RE_const (p) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> p_left)
  **  (store_tree p_left l0 )
  **  ((&(((RE_const (p) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> p_right)
  **  (store_tree p_right r0 )
|--
  “ (INT_MIN <= x) ”
  &&  “ (x <= INT_MAX) ”
  &&  “ (x > p_key) ”
  &&  “ (x >= p_key) ”
  &&  “ (p = b_v) ”
  &&  “ (p <> 0) ”
  &&  “ (INT_MIN <= p_key) ”
  &&  “ (p_key <= INT_MAX) ”
  &&  “ (tr = (make_tree (l0) (p_key) (p_value) (r0))) ”
  &&  ((&(((RE_const (p) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> p_right)
  **  (store_tree p_right r0 )
  **  ((b) # Ptr  |-> b_v)
  **  ((&(((RE_const (p) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> p_key)
  **  ((&(((RE_const (p) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> p_value)
  **  ((&(((RE_const (p) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> p_left)
  **  (store_tree p_left l0 )
.

Definition delete_partial_solve_wit_2 := delete_partial_solve_wit_2_pure -> delete_partial_solve_wit_2_aux.

Definition delete_partial_solve_wit_3 :=
forall (tr: tree) (b: Z) (x: Z) (p: Z) (b_v: Z) (l0: tree) (r0: tree) (p_key: Z) (p_value: Z) (p_left: Z) (p_right: Z)  (PreH1 : (p_left = 0)) (PreH2 : (x <= p_key)) (PreH3 : (x >= p_key)) (PreH4 : (p = b_v)) (PreH5 : (p <> 0)) (PreH6 : (INT_MIN <= p_key)) (PreH7 : (p_key <= INT_MAX)) (PreH8 : (tr = (make_tree (l0) (p_key) (p_value) (r0)))),
  ((b) # Ptr  |-> p_right)
  **  ((&(((RE_const (p) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> p_key)
  **  ((&(((RE_const (p) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> p_value)
  **  ((&(((RE_const (p) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> p_left)
  **  (store_tree p_left l0 )
  **  ((&(((RE_const (p) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> p_right)
  **  (store_tree p_right r0 )
|--
  “ (p_left = 0) ”
  &&  “ (x <= p_key) ”
  &&  “ (x >= p_key) ”
  &&  “ (p = b_v) ”
  &&  “ (p <> 0) ”
  &&  “ (INT_MIN <= p_key) ”
  &&  “ (p_key <= INT_MAX) ”
  &&  “ (tr = (make_tree (l0) (p_key) (p_value) (r0))) ”
  &&  ((&(((RE_const (p) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> p_key)
  **  ((&(((RE_const (p) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> p_value)
  **  ((&(((RE_const (p) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> p_left)
  **  ((&(((RE_const (p) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> p_right)
  **  ((b) # Ptr  |-> p_right)
  **  (store_tree p_left l0 )
  **  (store_tree p_right r0 )
.

Definition delete_partial_solve_wit_4 :=
forall (tr: tree) (b: Z) (x: Z) (p: Z) (b_v: Z) (l0: tree) (r0: tree) (p_key: Z) (p_value: Z) (p_left: Z) (p_right: Z)  (PreH1 : (p_left <> 0)) (PreH2 : (x <= p_key)) (PreH3 : (x >= p_key)) (PreH4 : (p = b_v)) (PreH5 : (p <> 0)) (PreH6 : (INT_MIN <= p_key)) (PreH7 : (p_key <= INT_MAX)) (PreH8 : (tr = (make_tree (l0) (p_key) (p_value) (r0)))),
  ((b) # Ptr  |-> b_v)
  **  ((&(((RE_const (p) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> p_key)
  **  ((&(((RE_const (p) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> p_value)
  **  ((&(((RE_const (p) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> p_left)
  **  (store_tree p_left l0 )
  **  ((&(((RE_const (p) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> p_right)
  **  (store_tree p_right r0 )
|--
  “ (p_left <> 0) ”
  &&  “ (p_left <> 0) ”
  &&  “ (x <= p_key) ”
  &&  “ (x >= p_key) ”
  &&  “ (p = b_v) ”
  &&  “ (p <> 0) ”
  &&  “ (INT_MIN <= p_key) ”
  &&  “ (p_key <= INT_MAX) ”
  &&  “ (tr = (make_tree (l0) (p_key) (p_value) (r0))) ”
  &&  (store_tree p_left l0 )
  **  ((b) # Ptr  |-> b_v)
  **  ((&(((RE_const (p) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> p_key)
  **  ((&(((RE_const (p) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> p_value)
  **  ((&(((RE_const (p) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> p_left)
  **  ((&(((RE_const (p) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> p_right)
  **  (store_tree p_right r0 )
.

Definition delete_partial_solve_wit_5 :=
forall (tr: tree) (b: Z) (x: Z) (p: Z) (b_v: Z) (l0: tree) (r0: tree) (p_key: Z) (p_value: Z) (p_left: Z) (p_right: Z) (retval: Z) (pt_2: partial_tree) (tr_ret_left: tree) (retval_value: Z) (retval_key: Z) (retval_right: Z) (retval_left: Z)  (PreH1 : (retval <> 0)) (PreH2 : forall (tr_ret_right : tree), ((tree_pre_merge (l0) (tr_ret_right)) = (combine_tree (pt_2) ((make_tree (tr_ret_left) (retval_key) (retval_value) (tr_ret_right)))))) (PreH3 : (retval_right = 0)) (PreH4 : (INT_MIN <= retval_key)) (PreH5 : (retval_key <= INT_MAX)) (PreH6 : (p_left <> 0)) (PreH7 : (x <= p_key)) (PreH8 : (x >= p_key)) (PreH9 : (p = b_v)) (PreH10 : (p <> 0)) (PreH11 : (INT_MIN <= p_key)) (PreH12 : (p_key <= INT_MAX)) (PreH13 : (tr = (make_tree (l0) (p_key) (p_value) (r0)))),
  ((&(((RE_const (retval) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> retval_value)
  **  ((&(((RE_const (retval) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> retval_key)
  **  ((&(((RE_const (retval) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> p_right)
  **  ((&(((RE_const (retval) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> retval_left)
  **  (store_tree retval_left tr_ret_left )
  **  (store_pt retval p_left pt_2 )
  **  ((b) # Ptr  |-> p_left)
  **  ((&(((RE_const (p) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> p_key)
  **  ((&(((RE_const (p) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> p_value)
  **  ((&(((RE_const (p) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> p_left)
  **  ((&(((RE_const (p) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> 0)
  **  (store_tree p_right r0 )
|--
  “ (retval <> 0) ”
  &&  “ forall (tr_ret_right : tree), ((tree_pre_merge (l0) (tr_ret_right)) = (combine_tree (pt_2) ((make_tree (tr_ret_left) (retval_key) (retval_value) (tr_ret_right))))) ”
  &&  “ (retval_right = 0) ”
  &&  “ (INT_MIN <= retval_key) ”
  &&  “ (retval_key <= INT_MAX) ”
  &&  “ (p_left <> 0) ”
  &&  “ (x <= p_key) ”
  &&  “ (x >= p_key) ”
  &&  “ (p = b_v) ”
  &&  “ (p <> 0) ”
  &&  “ (INT_MIN <= p_key) ”
  &&  “ (p_key <= INT_MAX) ”
  &&  “ (tr = (make_tree (l0) (p_key) (p_value) (r0))) ”
  &&  ((&(((RE_const (p) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> p_key)
  **  ((&(((RE_const (p) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> p_value)
  **  ((&(((RE_const (p) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> p_left)
  **  ((&(((RE_const (p) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> 0)
  **  ((&(((RE_const (retval) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> retval_value)
  **  ((&(((RE_const (retval) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> retval_key)
  **  ((&(((RE_const (retval) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> p_right)
  **  ((&(((RE_const (retval) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> retval_left)
  **  (store_tree retval_left tr_ret_left )
  **  (store_pt retval p_left pt_2 )
  **  ((b) # Ptr  |-> p_left)
  **  (store_tree p_right r0 )
.

Definition delete_low_level_spec_entail_high_level_spec :=
forall (m: mapping) (b: Z) (x: Z) ,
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
  **  (store_tree b_v_3 tr ))
  **
  (  (EX (b_v_4: Z) ,
  ((b) # Ptr  |-> b_v_4)
  **  (store_tree b_v_4 (tree_delete (x) (tr)) ))
  -*
  (EX (b_v_2: Z) ,
  ((b) # Ptr  |-> b_v_2)
  **  (Bst.store_map b_v_2 (map_delete (x) (m)) )))
.

Module Type VC_Correct.

Include bst_Strategy_Correct.

Axiom proof_of_get_pre_safety_wit_1 : get_pre_safety_wit_1.
Axiom proof_of_get_pre_entail_wit_1 : get_pre_entail_wit_1.
Axiom proof_of_get_pre_return_wit_1 : get_pre_return_wit_1.
Axiom proof_of_get_pre_return_wit_2 : get_pre_return_wit_2.
Axiom proof_of_get_pre_partial_solve_wit_1 : get_pre_partial_solve_wit_1.
Axiom proof_of_delete_safety_wit_1 : delete_safety_wit_1.
Axiom proof_of_delete_safety_wit_2 : delete_safety_wit_2.
Axiom proof_of_delete_safety_wit_3 : delete_safety_wit_3.
Axiom proof_of_delete_entail_wit_1 : delete_entail_wit_1.
Axiom proof_of_delete_return_wit_1 : delete_return_wit_1.
Axiom proof_of_delete_return_wit_2 : delete_return_wit_2.
Axiom proof_of_delete_return_wit_3 : delete_return_wit_3.
Axiom proof_of_delete_return_wit_4 : delete_return_wit_4.
Axiom proof_of_delete_return_wit_5 : delete_return_wit_5.
Axiom proof_of_delete_partial_solve_wit_1_pure : delete_partial_solve_wit_1_pure.
Axiom proof_of_delete_partial_solve_wit_1 : delete_partial_solve_wit_1.
Axiom proof_of_delete_partial_solve_wit_2_pure : delete_partial_solve_wit_2_pure.
Axiom proof_of_delete_partial_solve_wit_2 : delete_partial_solve_wit_2.
Axiom proof_of_delete_partial_solve_wit_3 : delete_partial_solve_wit_3.
Axiom proof_of_delete_partial_solve_wit_4 : delete_partial_solve_wit_4.
Axiom proof_of_delete_partial_solve_wit_5 : delete_partial_solve_wit_5.
Axiom proof_of_delete_low_level_spec_entail_high_level_spec : delete_low_level_spec_entail_high_level_spec.

End VC_Correct.
