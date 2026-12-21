From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.QCP_demos_LLM Require Import bst_delete_rec2_c_program.
From SimpleC.EE.QCP_demos_LLM Require Import bst_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import bst_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import bst_delete_rec2_c_program_spec.
Import bst_delete_rec2_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_LLM.bst_lib.
Import get_right_most.
Local Open Scope sac_scope.

(*----- Function get_pre -----*)

Definition get_pre_safety_wit_1 :=
forall (t_left: tree) (t_key: Z) (t_value: Z) (t_right: tree) (t: Z) (t_v: Z) (t_v_left: Z) (t_v_right: Z)  (PreH1 : (t_v <> 0)) (PreH2 : (INT_MIN <= t_key)) (PreH3 : (t_key <= INT_MAX)),
  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((t) # Ptr  |-> t_v)
  **  ((&(((RE_const (t_v) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> t_key)
  **  ((&(((RE_const (t_v) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> t_value)
  **  ((&(((RE_const (t_v) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> t_v_left)
  **  (store_tree t_v_left t_left )
  **  ((&(((RE_const (t_v) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> t_v_right)
  **  (store_tree t_v_right t_right )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition get_pre_entail_wit_1 :=
(
forall (t_left: tree) (t_key: Z) (t_value: Z) (t_right: tree) (t: Z) (t_v: Z) (t_v_left: Z) (t_v_right: Z)  (PreH1 : (t_v_right <> 0)) (PreH2 : (t_v <> 0)) (PreH3 : (INT_MIN <= t_key)) (PreH4 : (t_key <= INT_MAX)),
  ((t) # Ptr  |-> t_v)
  **  ((&(((RE_const (t_v) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> t_key)
  **  ((&(((RE_const (t_v) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> t_value)
  **  ((&(((RE_const (t_v) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> t_v_left)
  **  (store_tree t_v_left t_left )
  **  ((&(((RE_const (t_v) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> t_v_right)
  **  (store_tree t_v_right t_right )
|--
  EX (t_v_2: Z)  (t_v_right_2: Z)  (l0: tree)  (r0: tree)  (t_k: Z)  (t_v_3: Z)  (t_v_left_2: Z)  (t_v_right_left: Z)  (t_v_right_right: Z) ,
  “ (t_v_2 <> 0) ”
  &&  “ (t_v_right_2 <> 0) ”
  &&  “ (INT_MIN <= t_key) ”
  &&  “ (t_key <= INT_MAX) ”
  &&  “ (INT_MIN <= t_k) ”
  &&  “ (t_k <= INT_MAX) ”
  &&  “ (t_right = (make_tree (l0) (t_k) (t_v_3) (r0))) ”
  &&  ((t) # Ptr  |-> t_v_2)
  **  ((&(((RE_const (t_v_2) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> t_v_right_2)
  **  ((&(((RE_const (t_v_2) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> t_key)
  **  ((&(((RE_const (t_v_2) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> t_value)
  **  ((&(((RE_const (t_v_right_2) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> t_k)
  **  ((&(((RE_const (t_v_right_2) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> t_v_3)
  **  ((&(((RE_const (t_v_2) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> t_v_left_2)
  **  (store_tree t_v_left_2 t_left )
  **  ((&(((RE_const (t_v_right_2) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> t_v_right_left)
  **  (store_tree t_v_right_left l0 )
  **  ((&(((RE_const (t_v_right_2) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> t_v_right_right)
  **  (store_tree t_v_right_right r0 )
) \/
(
forall (t_left: tree) (t_key: Z) (t_right: tree) (t_v: Z) (t_v_right: Z)  (PreH1 : (t_v_right <> 0)) (PreH2 : (t_v <> 0)) (PreH3 : (INT_MIN <= t_key)) (PreH4 : (t_key <= INT_MAX)),
  (store_tree t_v_right t_right )
|--
  EX (l0: tree)  (r0: tree)  (t_k: Z)  (t_v_2: Z)  (t_v_right_left: Z)  (t_v_right_right: Z) ,
  “ (t_v <> 0) ”
  &&  “ (t_v_right <> 0) ”
  &&  “ (INT_MIN <= t_key) ”
  &&  “ (t_key <= INT_MAX) ”
  &&  “ (INT_MIN <= t_k) ”
  &&  “ (t_k <= INT_MAX) ”
  &&  “ (t_right = (make_tree (l0) (t_k) (t_v_2) (r0))) ”
  &&  ((&(((RE_const (t_v_right) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> t_k)
  **  ((&(((RE_const (t_v_right) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> t_v_2)
  **  ((&(((RE_const (t_v_right) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> t_v_right_left)
  **  (store_tree t_v_right_left l0 )
  **  ((&(((RE_const (t_v_right) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> t_v_right_right)
  **  (store_tree t_v_right_right r0 )
).

Definition get_pre_return_wit_1 :=
(
forall (t_left: tree) (t_key: Z) (t_value: Z) (t_right: tree) (t: Z) (t_v: Z) (t_v_right: Z) (l0: tree) (r0: tree) (t_k: Z) (t_v_2: Z) (t_v_left: Z) (retval: Z) (t_pt: partial_tree) (ret_left: tree) (retval_v: Z) (retval_v_key: Z) (retval_v_value: Z) (retval_v_right: Z) (retval_v_left: Z)  (PreH1 : (retval_v <> 0)) (PreH2 : (INT_MIN <= retval_v_key)) (PreH3 : (retval_v_key <= INT_MAX)) (PreH4 : (((find_pre (l0) (t_k) (t_v_2) (r0)).(k) ) = retval_v_key)) (PreH5 : (((find_pre (l0) (t_k) (t_v_2) (r0)).(v) ) = retval_v_value)) (PreH6 : (((find_pre (l0) (t_k) (t_v_2) (r0)).(pt) ) = t_pt)) (PreH7 : (((find_pre (l0) (t_k) (t_v_2) (r0)).(l_tree) ) = ret_left)) (PreH8 : (retval_v_right = 0)) (PreH9 : (t_v <> 0)) (PreH10 : (t_v_right <> 0)) (PreH11 : (INT_MIN <= t_key)) (PreH12 : (t_key <= INT_MAX)) (PreH13 : (INT_MIN <= t_k)) (PreH14 : (t_k <= INT_MAX)) (PreH15 : (t_right = (make_tree (l0) (t_k) (t_v_2) (r0)))),
  ((retval) # Ptr  |-> retval_v)
  **  ((&(((RE_const (retval_v) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> retval_v_key)
  **  ((&(((RE_const (retval_v) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> retval_v_value)
  **  ((&(((RE_const (retval_v) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> retval_v_right)
  **  (store_ptb retval &(((RE_const (t_v) (FET_struct "tree"))) ->ₛ "right") t_pt )
  **  ((&(((RE_const (retval_v) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> retval_v_left)
  **  (store_tree retval_v_left ret_left )
  **  ((t) # Ptr  |-> t_v)
  **  ((&(((RE_const (t_v) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> t_key)
  **  ((&(((RE_const (t_v) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> t_value)
  **  ((&(((RE_const (t_v) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> t_v_left)
  **  (store_tree t_v_left t_left )
|--
  EX (t_pt_2: partial_tree)  (ret_left_2: tree)  (retval_v_2: Z)  (retval_v_key_2: Z)  (retval_v_value_2: Z)  (retval_v_right_2: Z)  (retval_v_left_2: Z) ,
  “ (retval_v_2 <> 0) ”
  &&  “ (INT_MIN <= retval_v_key_2) ”
  &&  “ (retval_v_key_2 <= INT_MAX) ”
  &&  “ (((find_pre (t_left) (t_key) (t_value) (t_right)).(k) ) = retval_v_key_2) ”
  &&  “ (((find_pre (t_left) (t_key) (t_value) (t_right)).(v) ) = retval_v_value_2) ”
  &&  “ (((find_pre (t_left) (t_key) (t_value) (t_right)).(pt) ) = t_pt_2) ”
  &&  “ (((find_pre (t_left) (t_key) (t_value) (t_right)).(l_tree) ) = ret_left_2) ”
  &&  “ (retval_v_right_2 = 0) ”
  &&  ((retval) # Ptr  |-> retval_v_2)
  **  ((&(((RE_const (retval_v_2) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> retval_v_key_2)
  **  ((&(((RE_const (retval_v_2) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> retval_v_value_2)
  **  ((&(((RE_const (retval_v_2) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> retval_v_right_2)
  **  (store_ptb retval t t_pt_2 )
  **  ((&(((RE_const (retval_v_2) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> retval_v_left_2)
  **  (store_tree retval_v_left_2 ret_left_2 )
) \/
(
forall (t_left: tree) (t_key: Z) (t_value: Z) (t_right: tree) (t: Z) (t_v: Z) (t_v_right: Z) (l0: tree) (r0: tree) (t_k: Z) (t_v_2: Z) (t_v_left: Z) (retval: Z) (t_pt: partial_tree) (ret_left: tree) (retval_v: Z) (retval_v_key: Z) (retval_v_value: Z) (retval_v_right: Z)  (PreH1 : (t_value <= INT_MAX)) (PreH2 : (t_value >= INT_MIN)) (PreH3 : (t_key >= INT_MIN)) (PreH4 : (retval_v <> 0)) (PreH5 : (INT_MIN <= retval_v_key)) (PreH6 : (retval_v_key <= INT_MAX)) (PreH7 : (((find_pre (l0) (t_k) (t_v_2) (r0)).(k) ) = retval_v_key)) (PreH8 : (((find_pre (l0) (t_k) (t_v_2) (r0)).(v) ) = retval_v_value)) (PreH9 : (((find_pre (l0) (t_k) (t_v_2) (r0)).(pt) ) = t_pt)) (PreH10 : (((find_pre (l0) (t_k) (t_v_2) (r0)).(l_tree) ) = ret_left)) (PreH11 : (retval_v_right = 0)) (PreH12 : (t_v <> 0)) (PreH13 : (t_v_right <> 0)) (PreH14 : (INT_MIN <= t_key)) (PreH15 : (t_key <= INT_MAX)) (PreH16 : (INT_MIN <= t_k)) (PreH17 : (t_k <= INT_MAX)) (PreH18 : (t_right = (make_tree (l0) (t_k) (t_v_2) (r0)))),
  (store_ptb retval &(((RE_const (t_v) (FET_struct "tree"))) ->ₛ "right") t_pt )
  **  ((t) # Ptr  |-> t_v)
  **  ((&(((RE_const (t_v) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> t_key)
  **  ((&(((RE_const (t_v) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> t_value)
  **  ((&(((RE_const (t_v) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> t_v_left)
  **  (store_tree t_v_left t_left )
|--
  “ (((find_pre (t_left) (t_key) (t_value) (t_right)).(l_tree) ) = ret_left) ”
  &&  “ (((find_pre (t_left) (t_key) (t_value) (t_right)).(v) ) = retval_v_value) ”
  &&  “ (((find_pre (t_left) (t_key) (t_value) (t_right)).(k) ) = retval_v_key) ”
  &&  (store_ptb retval t ((find_pre (t_left) (t_key) (t_value) (t_right)).(pt) ) )
).

Definition get_pre_return_wit_1_split_goal_1 :=
forall (t_left: tree) (t_key: Z) (t_value: Z) (t_right: tree) (t: Z) (t_v: Z) (t_v_right: Z) (l0: tree) (r0: tree) (t_k: Z) (t_v_2: Z) (t_v_left: Z) (retval: Z) (t_pt: partial_tree) (ret_left: tree) (retval_v: Z) (retval_v_key: Z) (retval_v_value: Z) (retval_v_right: Z)  (PreH1 : (t_value <= INT_MAX)) (PreH2 : (t_value >= INT_MIN)) (PreH3 : (t_key >= INT_MIN)) (PreH4 : (retval_v <> 0)) (PreH5 : (INT_MIN <= retval_v_key)) (PreH6 : (retval_v_key <= INT_MAX)) (PreH7 : (((find_pre (l0) (t_k) (t_v_2) (r0)).(k) ) = retval_v_key)) (PreH8 : (((find_pre (l0) (t_k) (t_v_2) (r0)).(v) ) = retval_v_value)) (PreH9 : (((find_pre (l0) (t_k) (t_v_2) (r0)).(pt) ) = t_pt)) (PreH10 : (((find_pre (l0) (t_k) (t_v_2) (r0)).(l_tree) ) = ret_left)) (PreH11 : (retval_v_right = 0)) (PreH12 : (t_v <> 0)) (PreH13 : (t_v_right <> 0)) (PreH14 : (INT_MIN <= t_key)) (PreH15 : (t_key <= INT_MAX)) (PreH16 : (INT_MIN <= t_k)) (PreH17 : (t_k <= INT_MAX)) (PreH18 : (t_right = (make_tree (l0) (t_k) (t_v_2) (r0)))),
  (store_ptb retval &(((RE_const (t_v) (FET_struct "tree"))) ->ₛ "right") t_pt )
  **  ((t) # Ptr  |-> t_v)
  **  ((&(((RE_const (t_v) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> t_key)
  **  ((&(((RE_const (t_v) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> t_value)
  **  ((&(((RE_const (t_v) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> t_v_left)
  **  (store_tree t_v_left t_left )
|--
  “ (((find_pre (t_left) (t_key) (t_value) (t_right)).(l_tree) ) = ret_left) ”
.

Definition get_pre_return_wit_1_split_goal_2 :=
forall (t_left: tree) (t_key: Z) (t_value: Z) (t_right: tree) (t: Z) (t_v: Z) (t_v_right: Z) (l0: tree) (r0: tree) (t_k: Z) (t_v_2: Z) (t_v_left: Z) (retval: Z) (t_pt: partial_tree) (ret_left: tree) (retval_v: Z) (retval_v_key: Z) (retval_v_value: Z) (retval_v_right: Z)  (PreH1 : (t_value <= INT_MAX)) (PreH2 : (t_value >= INT_MIN)) (PreH3 : (t_key >= INT_MIN)) (PreH4 : (retval_v <> 0)) (PreH5 : (INT_MIN <= retval_v_key)) (PreH6 : (retval_v_key <= INT_MAX)) (PreH7 : (((find_pre (l0) (t_k) (t_v_2) (r0)).(k) ) = retval_v_key)) (PreH8 : (((find_pre (l0) (t_k) (t_v_2) (r0)).(v) ) = retval_v_value)) (PreH9 : (((find_pre (l0) (t_k) (t_v_2) (r0)).(pt) ) = t_pt)) (PreH10 : (((find_pre (l0) (t_k) (t_v_2) (r0)).(l_tree) ) = ret_left)) (PreH11 : (retval_v_right = 0)) (PreH12 : (t_v <> 0)) (PreH13 : (t_v_right <> 0)) (PreH14 : (INT_MIN <= t_key)) (PreH15 : (t_key <= INT_MAX)) (PreH16 : (INT_MIN <= t_k)) (PreH17 : (t_k <= INT_MAX)) (PreH18 : (t_right = (make_tree (l0) (t_k) (t_v_2) (r0)))),
  (store_ptb retval &(((RE_const (t_v) (FET_struct "tree"))) ->ₛ "right") t_pt )
  **  ((t) # Ptr  |-> t_v)
  **  ((&(((RE_const (t_v) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> t_key)
  **  ((&(((RE_const (t_v) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> t_value)
  **  ((&(((RE_const (t_v) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> t_v_left)
  **  (store_tree t_v_left t_left )
|--
  “ (((find_pre (t_left) (t_key) (t_value) (t_right)).(v) ) = retval_v_value) ”
.

Definition get_pre_return_wit_1_split_goal_3 :=
forall (t_left: tree) (t_key: Z) (t_value: Z) (t_right: tree) (t: Z) (t_v: Z) (t_v_right: Z) (l0: tree) (r0: tree) (t_k: Z) (t_v_2: Z) (t_v_left: Z) (retval: Z) (t_pt: partial_tree) (ret_left: tree) (retval_v: Z) (retval_v_key: Z) (retval_v_value: Z) (retval_v_right: Z)  (PreH1 : (t_value <= INT_MAX)) (PreH2 : (t_value >= INT_MIN)) (PreH3 : (t_key >= INT_MIN)) (PreH4 : (retval_v <> 0)) (PreH5 : (INT_MIN <= retval_v_key)) (PreH6 : (retval_v_key <= INT_MAX)) (PreH7 : (((find_pre (l0) (t_k) (t_v_2) (r0)).(k) ) = retval_v_key)) (PreH8 : (((find_pre (l0) (t_k) (t_v_2) (r0)).(v) ) = retval_v_value)) (PreH9 : (((find_pre (l0) (t_k) (t_v_2) (r0)).(pt) ) = t_pt)) (PreH10 : (((find_pre (l0) (t_k) (t_v_2) (r0)).(l_tree) ) = ret_left)) (PreH11 : (retval_v_right = 0)) (PreH12 : (t_v <> 0)) (PreH13 : (t_v_right <> 0)) (PreH14 : (INT_MIN <= t_key)) (PreH15 : (t_key <= INT_MAX)) (PreH16 : (INT_MIN <= t_k)) (PreH17 : (t_k <= INT_MAX)) (PreH18 : (t_right = (make_tree (l0) (t_k) (t_v_2) (r0)))),
  (store_ptb retval &(((RE_const (t_v) (FET_struct "tree"))) ->ₛ "right") t_pt )
  **  ((t) # Ptr  |-> t_v)
  **  ((&(((RE_const (t_v) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> t_key)
  **  ((&(((RE_const (t_v) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> t_value)
  **  ((&(((RE_const (t_v) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> t_v_left)
  **  (store_tree t_v_left t_left )
|--
  “ (((find_pre (t_left) (t_key) (t_value) (t_right)).(k) ) = retval_v_key) ”
.

Definition get_pre_return_wit_1_split_goal_spatial :=
forall (t_left: tree) (t_key: Z) (t_value: Z) (t_right: tree) (t: Z) (t_v: Z) (t_v_right: Z) (l0: tree) (r0: tree) (t_k: Z) (t_v_2: Z) (t_v_left: Z) (retval: Z) (t_pt: partial_tree) (ret_left: tree) (retval_v: Z) (retval_v_key: Z) (retval_v_value: Z) (retval_v_right: Z)  (PreH1 : (t_value <= INT_MAX)) (PreH2 : (t_value >= INT_MIN)) (PreH3 : (t_key >= INT_MIN)) (PreH4 : (retval_v <> 0)) (PreH5 : (INT_MIN <= retval_v_key)) (PreH6 : (retval_v_key <= INT_MAX)) (PreH7 : (((find_pre (l0) (t_k) (t_v_2) (r0)).(k) ) = retval_v_key)) (PreH8 : (((find_pre (l0) (t_k) (t_v_2) (r0)).(v) ) = retval_v_value)) (PreH9 : (((find_pre (l0) (t_k) (t_v_2) (r0)).(pt) ) = t_pt)) (PreH10 : (((find_pre (l0) (t_k) (t_v_2) (r0)).(l_tree) ) = ret_left)) (PreH11 : (retval_v_right = 0)) (PreH12 : (t_v <> 0)) (PreH13 : (t_v_right <> 0)) (PreH14 : (INT_MIN <= t_key)) (PreH15 : (t_key <= INT_MAX)) (PreH16 : (INT_MIN <= t_k)) (PreH17 : (t_k <= INT_MAX)) (PreH18 : (t_right = (make_tree (l0) (t_k) (t_v_2) (r0)))),
  (store_ptb retval &(((RE_const (t_v) (FET_struct "tree"))) ->ₛ "right") t_pt )
  **  ((t) # Ptr  |-> t_v)
  **  ((&(((RE_const (t_v) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> t_key)
  **  ((&(((RE_const (t_v) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> t_value)
  **  ((&(((RE_const (t_v) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> t_v_left)
  **  (store_tree t_v_left t_left )
|--
  (store_ptb retval t ((find_pre (t_left) (t_key) (t_value) (t_right)).(pt) ) )
.

Definition get_pre_return_wit_2 :=
(
forall (t_left: tree) (t_key: Z) (t_value: Z) (t_right: tree) (t: Z) (t_v: Z) (t_v_left: Z) (t_v_right: Z)  (PreH1 : (t_v_right = 0)) (PreH2 : (t_v <> 0)) (PreH3 : (INT_MIN <= t_key)) (PreH4 : (t_key <= INT_MAX)),
  ((t) # Ptr  |-> t_v)
  **  ((&(((RE_const (t_v) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> t_key)
  **  ((&(((RE_const (t_v) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> t_value)
  **  ((&(((RE_const (t_v) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> t_v_left)
  **  (store_tree t_v_left t_left )
  **  ((&(((RE_const (t_v) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> t_v_right)
  **  (store_tree t_v_right t_right )
|--
  EX (t_pt: partial_tree)  (ret_left: tree)  (retval_v: Z)  (retval_v_key: Z)  (retval_v_value: Z)  (retval_v_right: Z)  (retval_v_left: Z) ,
  “ (retval_v <> 0) ”
  &&  “ (INT_MIN <= retval_v_key) ”
  &&  “ (retval_v_key <= INT_MAX) ”
  &&  “ (((find_pre (t_left) (t_key) (t_value) (t_right)).(k) ) = retval_v_key) ”
  &&  “ (((find_pre (t_left) (t_key) (t_value) (t_right)).(v) ) = retval_v_value) ”
  &&  “ (((find_pre (t_left) (t_key) (t_value) (t_right)).(pt) ) = t_pt) ”
  &&  “ (((find_pre (t_left) (t_key) (t_value) (t_right)).(l_tree) ) = ret_left) ”
  &&  “ (retval_v_right = 0) ”
  &&  ((t) # Ptr  |-> retval_v)
  **  ((&(((RE_const (retval_v) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> retval_v_key)
  **  ((&(((RE_const (retval_v) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> retval_v_value)
  **  ((&(((RE_const (retval_v) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> retval_v_right)
  **  (store_ptb t t t_pt )
  **  ((&(((RE_const (retval_v) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> retval_v_left)
  **  (store_tree retval_v_left ret_left )
) \/
(
forall (t_left: tree) (t_key: Z) (t_value: Z) (t_right: tree) (t_v: Z) (t_v_right: Z)  (PreH1 : (t_v_right = 0)) (PreH2 : (t_v <> 0)) (PreH3 : (INT_MIN <= t_key)) (PreH4 : (t_key <= INT_MAX)),
  (store_tree t_v_right t_right )
|--
  “ (((find_pre (t_left) (t_key) (t_value) (t_right)).(l_tree) ) = t_left) ”
  &&  “ (((find_pre (t_left) (t_key) (t_value) (t_right)).(pt) ) = empty_partial_tree) ”
  &&  “ (((find_pre (t_left) (t_key) (t_value) (t_right)).(v) ) = t_value) ”
  &&  “ (((find_pre (t_left) (t_key) (t_value) (t_right)).(k) ) = t_key) ”
  &&  emp
).

Definition get_pre_return_wit_2_split_goal_1 :=
forall (t_left: tree) (t_key: Z) (t_value: Z) (t_right: tree) (t_v: Z) (t_v_right: Z)  (PreH1 : (t_v_right = 0)) (PreH2 : (t_v <> 0)) (PreH3 : (INT_MIN <= t_key)) (PreH4 : (t_key <= INT_MAX)),
  (store_tree t_v_right t_right )
|--
  “ (((find_pre (t_left) (t_key) (t_value) (t_right)).(l_tree) ) = t_left) ”
.

Definition get_pre_return_wit_2_split_goal_2 :=
forall (t_left: tree) (t_key: Z) (t_value: Z) (t_right: tree) (t_v: Z) (t_v_right: Z)  (PreH1 : (t_v_right = 0)) (PreH2 : (t_v <> 0)) (PreH3 : (INT_MIN <= t_key)) (PreH4 : (t_key <= INT_MAX)),
  (store_tree t_v_right t_right )
|--
  “ (((find_pre (t_left) (t_key) (t_value) (t_right)).(pt) ) = empty_partial_tree) ”
.

Definition get_pre_return_wit_2_split_goal_3 :=
forall (t_left: tree) (t_key: Z) (t_value: Z) (t_right: tree) (t_v: Z) (t_v_right: Z)  (PreH1 : (t_v_right = 0)) (PreH2 : (t_v <> 0)) (PreH3 : (INT_MIN <= t_key)) (PreH4 : (t_key <= INT_MAX)),
  (store_tree t_v_right t_right )
|--
  “ (((find_pre (t_left) (t_key) (t_value) (t_right)).(v) ) = t_value) ”
.

Definition get_pre_return_wit_2_split_goal_4 :=
forall (t_left: tree) (t_key: Z) (t_value: Z) (t_right: tree) (t_v: Z) (t_v_right: Z)  (PreH1 : (t_v_right = 0)) (PreH2 : (t_v <> 0)) (PreH3 : (INT_MIN <= t_key)) (PreH4 : (t_key <= INT_MAX)),
  (store_tree t_v_right t_right )
|--
  “ (((find_pre (t_left) (t_key) (t_value) (t_right)).(k) ) = t_key) ”
.

Definition get_pre_return_wit_2_split_goal_spatial :=
forall (t_left: tree) (t_key: Z) (t_right: tree) (t_v: Z) (t_v_right: Z)  (PreH1 : (t_v_right = 0)) (PreH2 : (t_v <> 0)) (PreH3 : (INT_MIN <= t_key)) (PreH4 : (t_key <= INT_MAX)),
  (store_tree t_v_right t_right )
|--
  TT && emp 
.

Definition get_pre_partial_solve_wit_1 :=
forall (t_left: tree) (t_key: Z) (t_value: Z) (t_right: tree) (t: Z) (t_v: Z) (t_v_right: Z) (l0: tree) (r0: tree) (t_k: Z) (t_v_2: Z) (t_v_left: Z) (t_v_right_left: Z) (t_v_right_right: Z)  (PreH1 : (t_v <> 0)) (PreH2 : (t_v_right <> 0)) (PreH3 : (INT_MIN <= t_key)) (PreH4 : (t_key <= INT_MAX)) (PreH5 : (INT_MIN <= t_k)) (PreH6 : (t_k <= INT_MAX)) (PreH7 : (t_right = (make_tree (l0) (t_k) (t_v_2) (r0)))),
  ((t) # Ptr  |-> t_v)
  **  ((&(((RE_const (t_v) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> t_v_right)
  **  ((&(((RE_const (t_v) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> t_key)
  **  ((&(((RE_const (t_v) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> t_value)
  **  ((&(((RE_const (t_v_right) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> t_k)
  **  ((&(((RE_const (t_v_right) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> t_v_2)
  **  ((&(((RE_const (t_v) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> t_v_left)
  **  (store_tree t_v_left t_left )
  **  ((&(((RE_const (t_v_right) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> t_v_right_left)
  **  (store_tree t_v_right_left l0 )
  **  ((&(((RE_const (t_v_right) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> t_v_right_right)
  **  (store_tree t_v_right_right r0 )
|--
  “ (t_v_right <> 0) ”
  &&  “ (INT_MIN <= t_k) ”
  &&  “ (t_k <= INT_MAX) ”
  &&  “ (t_v <> 0) ”
  &&  “ (t_v_right <> 0) ”
  &&  “ (INT_MIN <= t_key) ”
  &&  “ (t_key <= INT_MAX) ”
  &&  “ (INT_MIN <= t_k) ”
  &&  “ (t_k <= INT_MAX) ”
  &&  “ (t_right = (make_tree (l0) (t_k) (t_v_2) (r0))) ”
  &&  ((&(((RE_const (t_v) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> t_v_right)
  **  ((&(((RE_const (t_v_right) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> t_k)
  **  ((&(((RE_const (t_v_right) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> t_v_2)
  **  ((&(((RE_const (t_v_right) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> t_v_right_left)
  **  (store_tree t_v_right_left l0 )
  **  ((&(((RE_const (t_v_right) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> t_v_right_right)
  **  (store_tree t_v_right_right r0 )
  **  ((t) # Ptr  |-> t_v)
  **  ((&(((RE_const (t_v) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> t_key)
  **  ((&(((RE_const (t_v) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> t_value)
  **  ((&(((RE_const (t_v) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> t_v_left)
  **  (store_tree t_v_left t_left )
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

Definition delete_entail_wit_2 :=
(
forall (tr: tree) (b: Z) (x: Z) (p: Z) (b_v: Z) (l0: tree) (r0: tree) (p_key: Z) (p_value: Z) (p_left: Z) (p_right: Z)  (PreH1 : (p_left <> 0)) (PreH2 : (x <= p_key)) (PreH3 : (x >= p_key)) (PreH4 : (p = b_v)) (PreH5 : (p <> 0)) (PreH6 : (INT_MIN <= p_key)) (PreH7 : (p_key <= INT_MAX)) (PreH8 : (tr = (make_tree (l0) (p_key) (p_value) (r0)))),
  ((b) # Ptr  |-> b_v)
  **  ((&(((RE_const (p) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> p_key)
  **  ((&(((RE_const (p) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> p_value)
  **  ((&(((RE_const (p) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> p_left)
  **  (store_tree p_left l0 )
  **  ((&(((RE_const (p) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> p_right)
  **  (store_tree p_right r0 )
|--
  EX (b_v_2: Z)  (p_key_2: Z)  (l0_2: tree)  (r0_2: tree)  (l0_left: tree)  (r0_left: tree)  (p_l_k: Z)  (p_l_v: Z)  (p_value_2: Z)  (p_right_2: Z)  (p_left_2: Z)  (p_left_left: Z)  (p_left_right: Z) ,
  “ (p = b_v_2) ”
  &&  “ (p <> 0) ”
  &&  “ (x = p_key) ”
  &&  “ (p_key = p_key_2) ”
  &&  “ (INT_MIN <= p_key_2) ”
  &&  “ (p_key_2 <= INT_MAX) ”
  &&  “ (tr = (make_tree (l0_2) (p_key_2) (p_value_2) (r0_2))) ”
  &&  “ (p_left_2 <> 0) ”
  &&  “ (INT_MIN <= p_l_k) ”
  &&  “ (p_l_k <= INT_MAX) ”
  &&  “ (l0_2 = (make_tree (l0_left) (p_l_k) (p_l_v) (r0_left))) ”
  &&  ((b) # Ptr  |-> b_v_2)
  **  ((&(((RE_const (p) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> p_key_2)
  **  ((&(((RE_const (p) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> p_value_2)
  **  ((&(((RE_const (p) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> p_right_2)
  **  (store_tree p_right_2 r0_2 )
  **  ((&(((RE_const (p) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> p_left_2)
  **  ((&(((RE_const (p_left_2) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> p_l_k)
  **  ((&(((RE_const (p_left_2) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> p_l_v)
  **  ((&(((RE_const (p_left_2) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> p_left_left)
  **  (store_tree p_left_left l0_left )
  **  ((&(((RE_const (p_left_2) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> p_left_right)
  **  (store_tree p_left_right r0_left )
) \/
(
forall (tr: tree) (x: Z) (p: Z) (b_v: Z) (l0: tree) (r0: tree) (p_key: Z) (p_value: Z) (p_left: Z)  (PreH1 : (p_left <> 0)) (PreH2 : (x <= p_key)) (PreH3 : (x >= p_key)) (PreH4 : (p = b_v)) (PreH5 : (p <> 0)) (PreH6 : (INT_MIN <= p_key)) (PreH7 : (p_key <= INT_MAX)) (PreH8 : (tr = (make_tree (l0) (p_key) (p_value) (r0)))),
  (store_tree p_left l0 )
|--
  EX (l0_left: tree)  (r0_left: tree)  (p_l_k: Z)  (p_l_v: Z)  (p_left_left: Z)  (p_left_right: Z) ,
  “ (p = b_v) ”
  &&  “ (p <> 0) ”
  &&  “ (x = p_key) ”
  &&  “ (INT_MIN <= p_key) ”
  &&  “ (p_key <= INT_MAX) ”
  &&  “ (tr = (make_tree ((make_tree (l0_left) (p_l_k) (p_l_v) (r0_left))) (p_key) (p_value) (r0))) ”
  &&  “ (p_left <> 0) ”
  &&  “ (INT_MIN <= p_l_k) ”
  &&  “ (p_l_k <= INT_MAX) ”
  &&  ((&(((RE_const (p_left) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> p_l_k)
  **  ((&(((RE_const (p_left) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> p_l_v)
  **  ((&(((RE_const (p_left) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> p_left_left)
  **  (store_tree p_left_left l0_left )
  **  ((&(((RE_const (p_left) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> p_left_right)
  **  (store_tree p_left_right r0_left )
).

Definition delete_return_wit_1 :=
(
forall (tr: tree) (b: Z) (x: Z) (b_v: Z)  (PreH1 : (b_v = 0)) (PreH2 : (INT_MIN <= x)) (PreH3 : (x <= INT_MAX)),
  ((b) # Ptr  |-> b_v)
  **  (store_tree b_v tr )
|--
  EX (b_v_2: Z) ,
  ((b) # Ptr  |-> b_v_2)
  **  (store_tree b_v_2 (tree_delete' (x) (tr)) )
) \/
(
forall (tr: tree) (x: Z) (b_v: Z)  (PreH1 : (b_v = 0)) (PreH2 : (INT_MIN <= x)) (PreH3 : (x <= INT_MAX)),
  TT && emp 
|--
  “ (tr = (tree_delete' (x) (tr))) ”
  &&  emp
).

Definition delete_return_wit_1_split_goal_1 :=
forall (tr: tree) (x: Z) (b_v: Z)  (PreH1 : (b_v = 0)) (PreH2 : (INT_MIN <= x)) (PreH3 : (x <= INT_MAX)),
  (tr = (tree_delete' (x) (tr)))
.

Definition delete_return_wit_2 :=
(
forall (tr: tree) (b: Z) (x: Z) (p: Z) (b_v: Z) (l0: tree) (r0: tree) (p_key: Z) (p_value: Z) (p_right: Z) (b_v_2: Z)  (PreH1 : (x < p_key)) (PreH2 : (p = b_v)) (PreH3 : (p <> 0)) (PreH4 : (INT_MIN <= p_key)) (PreH5 : (p_key <= INT_MAX)) (PreH6 : (tr = (make_tree (l0) (p_key) (p_value) (r0)))),
  ((&(((RE_const (p) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> b_v_2)
  **  (store_tree b_v_2 (tree_delete' (x) (l0)) )
  **  ((b) # Ptr  |-> b_v)
  **  ((&(((RE_const (p) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> p_key)
  **  ((&(((RE_const (p) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> p_value)
  **  ((&(((RE_const (p) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> p_right)
  **  (store_tree p_right r0 )
|--
  EX (b_v_3: Z) ,
  ((b) # Ptr  |-> b_v_3)
  **  (store_tree b_v_3 (tree_delete' (x) (tr)) )
) \/
(
forall (tr: tree) (x: Z) (p: Z) (b_v: Z) (l0: tree) (r0: tree) (p_key: Z) (p_value: Z) (p_right: Z) (b_v_2: Z)  (PreH1 : (p_value <= INT_MAX)) (PreH2 : (p_value >= INT_MIN)) (PreH3 : (p_key >= INT_MIN)) (PreH4 : (x < p_key)) (PreH5 : (p = b_v)) (PreH6 : (p <> 0)) (PreH7 : (INT_MIN <= p_key)) (PreH8 : (p_key <= INT_MAX)) (PreH9 : (tr = (make_tree (l0) (p_key) (p_value) (r0)))),
  ((&(((RE_const (p) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> b_v_2)
  **  (store_tree b_v_2 (tree_delete' (x) (l0)) )
  **  ((&(((RE_const (p) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> p_key)
  **  ((&(((RE_const (p) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> p_value)
  **  ((&(((RE_const (p) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> p_right)
  **  (store_tree p_right r0 )
|--
  (store_tree b_v (tree_delete' (x) (tr)) )
).

Definition delete_return_wit_2_split_goal_spatial :=
forall (tr: tree) (x: Z) (p: Z) (b_v: Z) (l0: tree) (r0: tree) (p_key: Z) (p_value: Z) (p_right: Z) (b_v_2: Z)  (PreH1 : (p_value <= INT_MAX)) (PreH2 : (p_value >= INT_MIN)) (PreH3 : (p_key >= INT_MIN)) (PreH4 : (x < p_key)) (PreH5 : (p = b_v)) (PreH6 : (p <> 0)) (PreH7 : (INT_MIN <= p_key)) (PreH8 : (p_key <= INT_MAX)) (PreH9 : (tr = (make_tree (l0) (p_key) (p_value) (r0)))),
  ((&(((RE_const (p) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> b_v_2)
  **  (store_tree b_v_2 (tree_delete' (x) (l0)) )
  **  ((&(((RE_const (p) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> p_key)
  **  ((&(((RE_const (p) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> p_value)
  **  ((&(((RE_const (p) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> p_right)
  **  (store_tree p_right r0 )
|--
  (store_tree b_v (tree_delete' (x) (tr)) )
.

Definition delete_return_wit_3 :=
(
forall (tr: tree) (b: Z) (x: Z) (p: Z) (b_v: Z) (l0: tree) (r0: tree) (p_key: Z) (p_value: Z) (p_left: Z) (b_v_2: Z)  (PreH1 : (x > p_key)) (PreH2 : (x >= p_key)) (PreH3 : (p = b_v)) (PreH4 : (p <> 0)) (PreH5 : (INT_MIN <= p_key)) (PreH6 : (p_key <= INT_MAX)) (PreH7 : (tr = (make_tree (l0) (p_key) (p_value) (r0)))),
  ((&(((RE_const (p) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_v_2)
  **  (store_tree b_v_2 (tree_delete' (x) (r0)) )
  **  ((b) # Ptr  |-> b_v)
  **  ((&(((RE_const (p) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> p_key)
  **  ((&(((RE_const (p) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> p_value)
  **  ((&(((RE_const (p) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> p_left)
  **  (store_tree p_left l0 )
|--
  EX (b_v_3: Z) ,
  ((b) # Ptr  |-> b_v_3)
  **  (store_tree b_v_3 (tree_delete' (x) (tr)) )
) \/
(
forall (tr: tree) (x: Z) (p: Z) (b_v: Z) (l0: tree) (r0: tree) (p_key: Z) (p_value: Z) (p_left: Z) (b_v_2: Z)  (PreH1 : (p_value <= INT_MAX)) (PreH2 : (p_value >= INT_MIN)) (PreH3 : (p_key >= INT_MIN)) (PreH4 : (x > p_key)) (PreH5 : (x >= p_key)) (PreH6 : (p = b_v)) (PreH7 : (p <> 0)) (PreH8 : (INT_MIN <= p_key)) (PreH9 : (p_key <= INT_MAX)) (PreH10 : (tr = (make_tree (l0) (p_key) (p_value) (r0)))),
  ((&(((RE_const (p) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_v_2)
  **  (store_tree b_v_2 (tree_delete' (x) (r0)) )
  **  ((&(((RE_const (p) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> p_key)
  **  ((&(((RE_const (p) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> p_value)
  **  ((&(((RE_const (p) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> p_left)
  **  (store_tree p_left l0 )
|--
  (store_tree b_v (tree_delete' (x) (tr)) )
).

Definition delete_return_wit_3_split_goal_spatial :=
forall (tr: tree) (x: Z) (p: Z) (b_v: Z) (l0: tree) (r0: tree) (p_key: Z) (p_value: Z) (p_left: Z) (b_v_2: Z)  (PreH1 : (p_value <= INT_MAX)) (PreH2 : (p_value >= INT_MIN)) (PreH3 : (p_key >= INT_MIN)) (PreH4 : (x > p_key)) (PreH5 : (x >= p_key)) (PreH6 : (p = b_v)) (PreH7 : (p <> 0)) (PreH8 : (INT_MIN <= p_key)) (PreH9 : (p_key <= INT_MAX)) (PreH10 : (tr = (make_tree (l0) (p_key) (p_value) (r0)))),
  ((&(((RE_const (p) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_v_2)
  **  (store_tree b_v_2 (tree_delete' (x) (r0)) )
  **  ((&(((RE_const (p) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> p_key)
  **  ((&(((RE_const (p) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> p_value)
  **  ((&(((RE_const (p) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> p_left)
  **  (store_tree p_left l0 )
|--
  (store_tree b_v (tree_delete' (x) (tr)) )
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
  **  (store_tree b_v_2 (tree_delete' (x) (tr)) )
) \/
(
forall (tr: tree) (x: Z) (p: Z) (b_v: Z) (l0: tree) (r0: tree) (p_key: Z) (p_value: Z) (p_left: Z)  (PreH1 : (p_left = 0)) (PreH2 : (x <= p_key)) (PreH3 : (x >= p_key)) (PreH4 : (p = b_v)) (PreH5 : (p <> 0)) (PreH6 : (INT_MIN <= p_key)) (PreH7 : (p_key <= INT_MAX)) (PreH8 : (tr = (make_tree (l0) (p_key) (p_value) (r0)))),
  (store_tree p_left l0 )
|--
  “ (r0 = (tree_delete' (x) (tr))) ”
  &&  emp
).

Definition delete_return_wit_4_split_goal_1 :=
forall (tr: tree) (x: Z) (p: Z) (b_v: Z) (l0: tree) (r0: tree) (p_key: Z) (p_value: Z) (p_left: Z)  (PreH1 : (p_left = 0)) (PreH2 : (x <= p_key)) (PreH3 : (x >= p_key)) (PreH4 : (p = b_v)) (PreH5 : (p <> 0)) (PreH6 : (INT_MIN <= p_key)) (PreH7 : (p_key <= INT_MAX)) (PreH8 : (tr = (make_tree (l0) (p_key) (p_value) (r0)))),
  (store_tree p_left l0 )
|--
  “ (r0 = (tree_delete' (x) (tr))) ”
.

Definition delete_return_wit_4_split_goal_spatial :=
forall (tr: tree) (x: Z) (p: Z) (b_v: Z) (l0: tree) (r0: tree) (p_key: Z) (p_value: Z) (p_left: Z)  (PreH1 : (p_left = 0)) (PreH2 : (x <= p_key)) (PreH3 : (x >= p_key)) (PreH4 : (p = b_v)) (PreH5 : (p <> 0)) (PreH6 : (INT_MIN <= p_key)) (PreH7 : (p_key <= INT_MAX)) (PreH8 : (tr = (make_tree (l0) (p_key) (p_value) (r0)))),
  (store_tree p_left l0 )
|--
  TT && emp 
.

Definition delete_return_wit_5 :=
(
forall (tr: tree) (b: Z) (x: Z) (p: Z) (b_v: Z) (y: Z) (p_key: Z) (l0: tree) (r0: tree) (l0_left: tree) (r0_left: tree) (p_l_k: Z) (p_l_v: Z) (p_value: Z) (p_right: Z) (p_left: Z) (retval: Z) (t_pt: partial_tree) (ret_left: tree) (retval_v: Z) (retval_v_key: Z) (retval_v_value: Z) (retval_v_right: Z) (retval_v_left: Z)  (PreH1 : (retval_v <> 0)) (PreH2 : (INT_MIN <= retval_v_key)) (PreH3 : (retval_v_key <= INT_MAX)) (PreH4 : (((find_pre (l0_left) (p_l_k) (p_l_v) (r0_left)).(k) ) = retval_v_key)) (PreH5 : (((find_pre (l0_left) (p_l_k) (p_l_v) (r0_left)).(v) ) = retval_v_value)) (PreH6 : (((find_pre (l0_left) (p_l_k) (p_l_v) (r0_left)).(pt) ) = t_pt)) (PreH7 : (((find_pre (l0_left) (p_l_k) (p_l_v) (r0_left)).(l_tree) ) = ret_left)) (PreH8 : (retval_v_right = 0)) (PreH9 : (p = b_v)) (PreH10 : (p <> 0)) (PreH11 : (x = y)) (PreH12 : (y = p_key)) (PreH13 : (INT_MIN <= p_key)) (PreH14 : (p_key <= INT_MAX)) (PreH15 : (tr = (make_tree (l0) (p_key) (p_value) (r0)))) (PreH16 : (p_left <> 0)) (PreH17 : (INT_MIN <= p_l_k)) (PreH18 : (p_l_k <= INT_MAX)) (PreH19 : (l0 = (make_tree (l0_left) (p_l_k) (p_l_v) (r0_left)))),
  ((retval) # Ptr  |-> retval_v_left)
  **  (store_ptb retval &(((RE_const (p) (FET_struct "tree"))) ->ₛ "left") t_pt )
  **  (store_tree retval_v_left ret_left )
  **  ((b) # Ptr  |-> b_v)
  **  ((&(((RE_const (p) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> retval_v_key)
  **  ((&(((RE_const (p) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> retval_v_value)
  **  ((&(((RE_const (p) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> p_right)
  **  (store_tree p_right r0 )
|--
  EX (b_v_2: Z) ,
  ((b) # Ptr  |-> b_v_2)
  **  (store_tree b_v_2 (tree_delete' (x) (tr)) )
) \/
(
forall (tr: tree) (x: Z) (p: Z) (b_v: Z) (y: Z) (p_key: Z) (l0: tree) (r0: tree) (l0_left: tree) (r0_left: tree) (p_l_k: Z) (p_l_v: Z) (p_value: Z) (p_right: Z) (p_left: Z) (retval: Z) (t_pt: partial_tree) (ret_left: tree) (retval_v: Z) (retval_v_key: Z) (retval_v_value: Z) (retval_v_right: Z) (retval_v_left: Z)  (PreH1 : (retval_v_value <= INT_MAX)) (PreH2 : (retval_v_value >= INT_MIN)) (PreH3 : (retval_v_key >= INT_MIN)) (PreH4 : (retval_v <> 0)) (PreH5 : (INT_MIN <= retval_v_key)) (PreH6 : (retval_v_key <= INT_MAX)) (PreH7 : (((find_pre (l0_left) (p_l_k) (p_l_v) (r0_left)).(k) ) = retval_v_key)) (PreH8 : (((find_pre (l0_left) (p_l_k) (p_l_v) (r0_left)).(v) ) = retval_v_value)) (PreH9 : (((find_pre (l0_left) (p_l_k) (p_l_v) (r0_left)).(pt) ) = t_pt)) (PreH10 : (((find_pre (l0_left) (p_l_k) (p_l_v) (r0_left)).(l_tree) ) = ret_left)) (PreH11 : (retval_v_right = 0)) (PreH12 : (p = b_v)) (PreH13 : (p <> 0)) (PreH14 : (x = y)) (PreH15 : (y = p_key)) (PreH16 : (INT_MIN <= p_key)) (PreH17 : (p_key <= INT_MAX)) (PreH18 : (tr = (make_tree (l0) (p_key) (p_value) (r0)))) (PreH19 : (p_left <> 0)) (PreH20 : (INT_MIN <= p_l_k)) (PreH21 : (p_l_k <= INT_MAX)) (PreH22 : (l0 = (make_tree (l0_left) (p_l_k) (p_l_v) (r0_left)))),
  ((retval) # Ptr  |-> retval_v_left)
  **  (store_ptb retval &(((RE_const (p) (FET_struct "tree"))) ->ₛ "left") t_pt )
  **  (store_tree retval_v_left ret_left )
  **  ((&(((RE_const (p) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> retval_v_key)
  **  ((&(((RE_const (p) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> retval_v_value)
  **  ((&(((RE_const (p) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> p_right)
  **  (store_tree p_right r0 )
|--
  (store_tree b_v (tree_delete' (x) (tr)) )
).

Definition delete_return_wit_5_split_goal_spatial :=
forall (tr: tree) (x: Z) (p: Z) (b_v: Z) (y: Z) (p_key: Z) (l0: tree) (r0: tree) (l0_left: tree) (r0_left: tree) (p_l_k: Z) (p_l_v: Z) (p_value: Z) (p_right: Z) (p_left: Z) (retval: Z) (t_pt: partial_tree) (ret_left: tree) (retval_v: Z) (retval_v_key: Z) (retval_v_value: Z) (retval_v_right: Z) (retval_v_left: Z)  (PreH1 : (retval_v_value <= INT_MAX)) (PreH2 : (retval_v_value >= INT_MIN)) (PreH3 : (retval_v_key >= INT_MIN)) (PreH4 : (retval_v <> 0)) (PreH5 : (INT_MIN <= retval_v_key)) (PreH6 : (retval_v_key <= INT_MAX)) (PreH7 : (((find_pre (l0_left) (p_l_k) (p_l_v) (r0_left)).(k) ) = retval_v_key)) (PreH8 : (((find_pre (l0_left) (p_l_k) (p_l_v) (r0_left)).(v) ) = retval_v_value)) (PreH9 : (((find_pre (l0_left) (p_l_k) (p_l_v) (r0_left)).(pt) ) = t_pt)) (PreH10 : (((find_pre (l0_left) (p_l_k) (p_l_v) (r0_left)).(l_tree) ) = ret_left)) (PreH11 : (retval_v_right = 0)) (PreH12 : (p = b_v)) (PreH13 : (p <> 0)) (PreH14 : (x = y)) (PreH15 : (y = p_key)) (PreH16 : (INT_MIN <= p_key)) (PreH17 : (p_key <= INT_MAX)) (PreH18 : (tr = (make_tree (l0) (p_key) (p_value) (r0)))) (PreH19 : (p_left <> 0)) (PreH20 : (INT_MIN <= p_l_k)) (PreH21 : (p_l_k <= INT_MAX)) (PreH22 : (l0 = (make_tree (l0_left) (p_l_k) (p_l_v) (r0_left)))),
  ((retval) # Ptr  |-> retval_v_left)
  **  (store_ptb retval &(((RE_const (p) (FET_struct "tree"))) ->ₛ "left") t_pt )
  **  (store_tree retval_v_left ret_left )
  **  ((&(((RE_const (p) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> retval_v_key)
  **  ((&(((RE_const (p) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> retval_v_value)
  **  ((&(((RE_const (p) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> p_right)
  **  (store_tree p_right r0 )
|--
  (store_tree b_v (tree_delete' (x) (tr)) )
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
forall (tr: tree) (b: Z) (x: Z) (p: Z) (b_v: Z) (y: Z) (p_key: Z) (l0: tree) (r0: tree) (l0_left: tree) (r0_left: tree) (p_l_k: Z) (p_l_v: Z) (p_value: Z) (p_right: Z) (p_left: Z) (p_left_left: Z) (p_left_right: Z)  (PreH1 : (p = b_v)) (PreH2 : (p <> 0)) (PreH3 : (x = y)) (PreH4 : (y = p_key)) (PreH5 : (INT_MIN <= p_key)) (PreH6 : (p_key <= INT_MAX)) (PreH7 : (tr = (make_tree (l0) (p_key) (p_value) (r0)))) (PreH8 : (p_left <> 0)) (PreH9 : (INT_MIN <= p_l_k)) (PreH10 : (p_l_k <= INT_MAX)) (PreH11 : (l0 = (make_tree (l0_left) (p_l_k) (p_l_v) (r0_left)))),
  ((b) # Ptr  |-> b_v)
  **  ((&(((RE_const (p) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> p_key)
  **  ((&(((RE_const (p) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> p_value)
  **  ((&(((RE_const (p) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> p_right)
  **  (store_tree p_right r0 )
  **  ((&(((RE_const (p) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> p_left)
  **  ((&(((RE_const (p_left) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> p_l_k)
  **  ((&(((RE_const (p_left) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> p_l_v)
  **  ((&(((RE_const (p_left) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> p_left_left)
  **  (store_tree p_left_left l0_left )
  **  ((&(((RE_const (p_left) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> p_left_right)
  **  (store_tree p_left_right r0_left )
|--
  “ (p_left <> 0) ”
  &&  “ (INT_MIN <= p_l_k) ”
  &&  “ (p_l_k <= INT_MAX) ”
  &&  “ (p = b_v) ”
  &&  “ (p <> 0) ”
  &&  “ (x = y) ”
  &&  “ (y = p_key) ”
  &&  “ (INT_MIN <= p_key) ”
  &&  “ (p_key <= INT_MAX) ”
  &&  “ (tr = (make_tree (l0) (p_key) (p_value) (r0))) ”
  &&  “ (p_left <> 0) ”
  &&  “ (INT_MIN <= p_l_k) ”
  &&  “ (p_l_k <= INT_MAX) ”
  &&  “ (l0 = (make_tree (l0_left) (p_l_k) (p_l_v) (r0_left))) ”
  &&  ((&(((RE_const (p) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> p_left)
  **  ((&(((RE_const (p_left) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> p_l_k)
  **  ((&(((RE_const (p_left) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> p_l_v)
  **  ((&(((RE_const (p_left) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> p_left_left)
  **  (store_tree p_left_left l0_left )
  **  ((&(((RE_const (p_left) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> p_left_right)
  **  (store_tree p_left_right r0_left )
  **  ((b) # Ptr  |-> b_v)
  **  ((&(((RE_const (p) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> p_key)
  **  ((&(((RE_const (p) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> p_value)
  **  ((&(((RE_const (p) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> p_right)
  **  (store_tree p_right r0 )
.

Definition delete_partial_solve_wit_5 :=
forall (tr: tree) (b: Z) (x: Z) (p: Z) (b_v: Z) (y: Z) (p_key: Z) (l0: tree) (r0: tree) (l0_left: tree) (r0_left: tree) (p_l_k: Z) (p_l_v: Z) (p_value: Z) (p_right: Z) (p_left: Z) (retval: Z) (t_pt: partial_tree) (ret_left: tree) (retval_v: Z) (retval_v_key: Z) (retval_v_value: Z) (retval_v_right: Z) (retval_v_left: Z)  (PreH1 : (retval_v <> 0)) (PreH2 : (INT_MIN <= retval_v_key)) (PreH3 : (retval_v_key <= INT_MAX)) (PreH4 : (((find_pre (l0_left) (p_l_k) (p_l_v) (r0_left)).(k) ) = retval_v_key)) (PreH5 : (((find_pre (l0_left) (p_l_k) (p_l_v) (r0_left)).(v) ) = retval_v_value)) (PreH6 : (((find_pre (l0_left) (p_l_k) (p_l_v) (r0_left)).(pt) ) = t_pt)) (PreH7 : (((find_pre (l0_left) (p_l_k) (p_l_v) (r0_left)).(l_tree) ) = ret_left)) (PreH8 : (retval_v_right = 0)) (PreH9 : (p = b_v)) (PreH10 : (p <> 0)) (PreH11 : (x = y)) (PreH12 : (y = p_key)) (PreH13 : (INT_MIN <= p_key)) (PreH14 : (p_key <= INT_MAX)) (PreH15 : (tr = (make_tree (l0) (p_key) (p_value) (r0)))) (PreH16 : (p_left <> 0)) (PreH17 : (INT_MIN <= p_l_k)) (PreH18 : (p_l_k <= INT_MAX)) (PreH19 : (l0 = (make_tree (l0_left) (p_l_k) (p_l_v) (r0_left)))),
  ((retval) # Ptr  |-> retval_v_left)
  **  ((&(((RE_const (retval_v) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> retval_v_key)
  **  ((&(((RE_const (retval_v) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> retval_v_value)
  **  ((&(((RE_const (retval_v) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> retval_v_right)
  **  (store_ptb retval &(((RE_const (p) (FET_struct "tree"))) ->ₛ "left") t_pt )
  **  ((&(((RE_const (retval_v) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> retval_v_left)
  **  (store_tree retval_v_left ret_left )
  **  ((b) # Ptr  |-> b_v)
  **  ((&(((RE_const (p) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> retval_v_key)
  **  ((&(((RE_const (p) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> retval_v_value)
  **  ((&(((RE_const (p) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> p_right)
  **  (store_tree p_right r0 )
|--
  “ (retval_v <> 0) ”
  &&  “ (INT_MIN <= retval_v_key) ”
  &&  “ (retval_v_key <= INT_MAX) ”
  &&  “ (((find_pre (l0_left) (p_l_k) (p_l_v) (r0_left)).(k) ) = retval_v_key) ”
  &&  “ (((find_pre (l0_left) (p_l_k) (p_l_v) (r0_left)).(v) ) = retval_v_value) ”
  &&  “ (((find_pre (l0_left) (p_l_k) (p_l_v) (r0_left)).(pt) ) = t_pt) ”
  &&  “ (((find_pre (l0_left) (p_l_k) (p_l_v) (r0_left)).(l_tree) ) = ret_left) ”
  &&  “ (retval_v_right = 0) ”
  &&  “ (p = b_v) ”
  &&  “ (p <> 0) ”
  &&  “ (x = y) ”
  &&  “ (y = p_key) ”
  &&  “ (INT_MIN <= p_key) ”
  &&  “ (p_key <= INT_MAX) ”
  &&  “ (tr = (make_tree (l0) (p_key) (p_value) (r0))) ”
  &&  “ (p_left <> 0) ”
  &&  “ (INT_MIN <= p_l_k) ”
  &&  “ (p_l_k <= INT_MAX) ”
  &&  “ (l0 = (make_tree (l0_left) (p_l_k) (p_l_v) (r0_left))) ”
  &&  ((&(((RE_const (retval_v) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> retval_v_key)
  **  ((&(((RE_const (retval_v) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> retval_v_value)
  **  ((&(((RE_const (retval_v) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> retval_v_left)
  **  ((&(((RE_const (retval_v) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> retval_v_right)
  **  ((retval) # Ptr  |-> retval_v_left)
  **  (store_ptb retval &(((RE_const (p) (FET_struct "tree"))) ->ₛ "left") t_pt )
  **  (store_tree retval_v_left ret_left )
  **  ((b) # Ptr  |-> b_v)
  **  ((&(((RE_const (p) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> retval_v_key)
  **  ((&(((RE_const (p) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> retval_v_value)
  **  ((&(((RE_const (p) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> p_right)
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
  **  (store_tree b_v_4 (tree_delete' (x) (tr)) ))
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
Axiom proof_of_delete_entail_wit_1 : delete_entail_wit_1.
Axiom proof_of_delete_entail_wit_2 : delete_entail_wit_2.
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
